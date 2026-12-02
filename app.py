"""Sheet Printer - put PDFs / images on any paper size and print them.

Everything lives in this ONE file (plus version.py, which GitHub fills in).
"""
import io
import json
import math
import os
import queue
import subprocess
import sys
import tempfile
import threading
import tkinter as tk
import urllib.request
import webbrowser
from tkinter import filedialog, messagebox, ttk

try:
    import pymupdf as fitz
except ImportError:  # older PyMuPDF
    import fitz
from PIL import Image, ImageDraw, ImageOps

from version import __version__

# ===========================================================================
# Layout maths (millimetres)
# ===========================================================================
EPS = 1e-6
MM = 72.0 / 25.4  # points per millimetre
UNITS = {"mm": 1.0, "cm": 10.0, "inch": 25.4}
DECIMALS = {"mm": 2, "cm": 3, "inch": 3}
PAPER_SIZES = {
    "A3": (297.0, 420.0), "A4": (210.0, 297.0), "A5": (148.0, 210.0),
    "A6": (105.0, 148.0), "Letter": (215.9, 279.4), "Legal": (215.9, 355.6),
    "Tabloid": (279.4, 431.8), "Custom": None,
}
IMAGE_EXT = (".png", ".jpg", ".jpeg", ".bmp", ".tif", ".tiff", ".gif", ".webp")
ARRANGE_MODES = {"Best fit (saves paper)": "best",
                 "In order: across rows": "rows",
                 "In order: down columns": "cols"}
FITZ_LOCK = threading.RLock()  # PyMuPDF is used from several threads: one at a time


def pt(mm):
    return mm * MM


def grid_capacity(usable_w, usable_h, cell_w, cell_h, gap_x, gap_y):
    if cell_w <= 0 or cell_h <= 0:
        return 0, 0
    cols = int(math.floor((usable_w + gap_x + EPS) / (cell_w + gap_x)))
    rows = int(math.floor((usable_h + gap_y + EPS) / (cell_h + gap_y)))
    return max(cols, 0), max(rows, 0)


def effective_cell(design_w, design_h, rotation):
    if rotation % 180 == 90:
        return design_h, design_w
    return design_w, design_h


def plan_sheet(paper_w, paper_h, margin, design_w, design_h, rotation,
               gap_x, gap_y, cols_rows=None, center=True):
    cw, ch = effective_cell(design_w, design_h, rotation)
    uw = paper_w - 2 * margin
    uh = paper_h - 2 * margin
    max_c, max_r = grid_capacity(uw, uh, cw, ch, gap_x, gap_y)
    cols, rows = max_c, max_r
    if cols_rows:
        cols = min(max(cols_rows[0], 1), max_c)
        rows = min(max(cols_rows[1], 1), max_r)
    if cols <= 0 or rows <= 0:
        return {"cols": 0, "rows": 0, "cell_w": cw, "cell_h": ch,
                "x0": margin, "y0": margin, "per_sheet": 0,
                "gap_x": gap_x, "gap_y": gap_y}
    grid_w = cols * cw + (cols - 1) * gap_x
    grid_h = rows * ch + (rows - 1) * gap_y
    if center:
        x0 = (paper_w - grid_w) / 2.0
        y0 = (paper_h - grid_h) / 2.0
    else:
        x0, y0 = margin, margin
    return {"cols": cols, "rows": rows, "cell_w": cw, "cell_h": ch,
            "x0": x0, "y0": y0, "gap_x": gap_x, "gap_y": gap_y,
            "per_sheet": cols * rows}


def best_rotation(paper_w, paper_h, margin, design_w, design_h, gap_x, gap_y,
                  options=(0, 90)):
    best, best_n = options[0], -1
    for r in options:
        p = plan_sheet(paper_w, paper_h, margin, design_w, design_h, r, gap_x, gap_y)
        if p["per_sheet"] > best_n:
            best, best_n = r, p["per_sheet"]
    return best


def cell_positions(plan, count):
    out = []
    for i in range(count):
        r, c = divmod(i, plan["cols"])
        out.append((plan["x0"] + c * (plan["cell_w"] + plan["gap_x"]),
                    plan["y0"] + r * (plan["cell_h"] + plan["gap_y"])))
    return out


def parse_pages(text, total):
    """'all' or '1,3-5' -> list of 0-based page numbers."""
    text = (text or "").strip().lower()
    if text in ("", "all"):
        return list(range(total))
    pages = []
    for part in text.replace(" ", "").split(","):
        if not part:
            continue
        if "-" in part:
            a, b = part.split("-", 1)
            a, b = int(a), int(b)
            if a > b:
                a, b = b, a
            rng = range(a, b + 1)
        else:
            rng = [int(part)]
        for n in rng:
            if n < 1 or n > total:
                raise ValueError("Page %d is outside 1-%d" % (n, total))
            pages.append(n - 1)
    if not pages:
        raise ValueError("No pages selected")
    return pages


def _orient(w, h, rot):
    return (h, w) if rot in (90, 270) else (w, h)


def _shelf_pack(sizes, uw, uh, gap_x, gap_y):
    order = sorted(sizes, key=lambda t: -t[2])  # tallest first
    sheets = []
    for (idx, w, h, rot) in order:
        placed = False
        for sh in sheets:
            for shelf in sh["shelves"]:
                if h <= shelf["h"] + EPS and shelf["x"] + gap_x + w <= uw + EPS:
                    x = shelf["x"] + gap_x
                    shelf["items"].append((idx, x, w, h, rot))
                    shelf["x"] = x + w
                    placed = True
                    break
            if placed:
                break
            y = sh["used"] + gap_y
            if y + h <= uh + EPS:
                sh["shelves"].append({"y": y, "h": h, "x": w,
                                      "items": [(idx, 0.0, w, h, rot)]})
                sh["used"] = y + h
                placed = True
                break
        if not placed:
            sheets.append({"used": h, "shelves": [
                {"y": 0.0, "h": h, "x": w, "items": [(idx, 0.0, w, h, rot)]}]})
    return sheets


def _flatten_shelves(sheets):
    flat = []
    for sh in sheets:
        items = []
        for shelf in sh["shelves"]:
            for (idx, x, w, h, rot) in shelf["items"]:
                items.append((idx, x, shelf["y"], w, h, rot))
        flat.append({"cw": max(shelf["x"] for shelf in sh["shelves"]),
                     "ch": sh["used"], "items": items})
    return flat


def _ordered_pack(sizes, uw, uh, gap_x, gap_y, by_rows, limit=0):
    """Keeps the order of the list. sizes: [(idx, w, h, rot)].
    by_rows=True: 1 2 3 / 4 5 6.   by_rows=False: 1 4 / 2 5 / 3 6 (down columns)."""
    if not by_rows:
        tr = [(i, h, w, r) for (i, w, h, r) in sizes]
        flat = _ordered_pack(tr, uh, uw, gap_y, gap_x, True, limit)
        return [{"cw": sh["ch"], "ch": sh["cw"],
                 "items": [(i, y, x, h, w, r) for (i, x, y, w, h, r) in sh["items"]]}
                for sh in flat]
    sheets, cur = [], None
    for (idx, w, h, rot) in sizes:
        line = cur["lines"][-1] if cur else None
        if line is not None:
            nx = line["x"] + gap_x + w
            nth = max(line["th"], h)
            if nx <= uw + EPS and line["y"] + nth <= uh + EPS and (not limit or len(line["items"]) < limit):
                line["items"].append((idx, line["x"] + gap_x, w, h, rot))
                line["x"], line["th"] = nx, nth
                continue
            y = line["y"] + line["th"] + gap_y
            if y + h <= uh + EPS:
                cur["lines"].append({"y": y, "th": h, "x": w,
                                     "items": [(idx, 0.0, w, h, rot)]})
                continue
        cur = {"lines": [{"y": 0.0, "th": h, "x": w, "items": [(idx, 0.0, w, h, rot)]}]}
        sheets.append(cur)
    flat = []
    for sh in sheets:
        items = []
        for ln in sh["lines"]:
            for (idx, x, w, h, rot) in ln["items"]:
                items.append((idx, x, ln["y"], w, h, rot))
        last = sh["lines"][-1]
        flat.append({"cw": max(ln["x"] for ln in sh["lines"]),
                     "ch": last["y"] + last["th"], "items": items})
    return flat


def pack_mixed(items, paper_w, paper_h, margin, gap_x, gap_y, rotation="auto",
               center=True, arrange="best", limit=0):
    uw = paper_w - 2 * margin
    uh = paper_h - 2 * margin
    n = len(items)
    best = None
    if arrange in ("rows", "cols"):
        sizes = []
        for i, (w, h) in enumerate(items):
            if rotation == "auto":
                rot = 0 if (w <= uw + EPS and h <= uh + EPS) else 90
            else:
                rot = int(rotation)
            ow, oh = _orient(w, h, rot)
            if ow > uw + EPS or oh > uh + EPS:
                raise ValueError("A design does not fit on the paper with these margins.")
            sizes.append((i, ow, oh, rot))
        best = _ordered_pack(sizes, uw, uh, gap_x, gap_y, arrange == "rows", limit)
    else:
        if rotation == "auto":
            variants = [[0] * n, [90] * n,
                        [0 if w >= h else 90 for (w, h) in items],
                        [0 if h >= w else 90 for (w, h) in items],
                        [0 if (w <= uw + EPS and h <= uh + EPS) else 90 for (w, h) in items]]
        else:
            variants = [[int(rotation)] * n]
        best_score = None
        for rv in variants:
            sizes, ok = [], True
            for i, (w, h) in enumerate(items):
                ow, oh = _orient(w, h, rv[i])
                if ow > uw + EPS or oh > uh + EPS:
                    ok = False
                    break
                sizes.append((i, ow, oh, rv[i]))
            if not ok:
                continue
            flat = _flatten_shelves(_shelf_pack(sizes, uw, uh, gap_x, gap_y))
            score = (len(flat), sum(sh["ch"] for sh in flat))
            if best_score is None or score < best_score:
                best_score, best = score, flat
        if best is None:
            raise ValueError("A design does not fit on the paper with these margins.")
    placements = []
    for si, sh in enumerate(best):
        ox = margin + ((uw - sh["cw"]) / 2.0 if center else 0.0)
        oy = margin + ((uh - sh["ch"]) / 2.0 if center else 0.0)
        for (idx, x, y, w, h, rot) in sh["items"]:
            placements.append({"idx": idx, "sheet": si, "x": ox + x, "y": oy + y,
                               "w": w, "h": h, "rot": rot})
    return placements, len(best)


# ===========================================================================
# Building the print PDF
# ===========================================================================
_DOC_CACHE = {}


def is_image(path):
    return path.lower().endswith(IMAGE_EXT)


def _image_pixels(path):
    try:
        with Image.open(path) as im:
            return im.size
    except Exception:
        pix = fitz.Pixmap(path)
        return pix.width, pix.height


def get_doc(path, dpi):
    """Opens a PDF or turns an image into a one-page PDF (cached)."""
    try:
        stamp = os.path.getmtime(path)
    except OSError:
        stamp = 0
    key = (path, int(dpi) if is_image(path) else 0, stamp)
    doc = _DOC_CACHE.get(key)
    if doc is not None:
        return doc
    if is_image(path):
        pw, ph = _image_pixels(path)
        doc = fitz.open()
        page = doc.new_page(width=pw / float(dpi) * 72.0, height=ph / float(dpi) * 72.0)
        page.insert_image(page.rect, filename=path)
    else:
        doc = fitz.open(path)
    if len(_DOC_CACHE) > 8:
        _DOC_CACHE.clear()
    _DOC_CACHE[key] = doc
    return doc


_INV_CACHE = {}
_CROP_CACHE = {}
_ROT_SIGN = [None]


def _remember(cache, key, doc, new):
    if len(cache) > 12:
        cache.clear()
    cache[key] = (doc, new)  # keeps the source alive so id(doc) stays valid
    return new


def _reg_key(regions):
    return tuple(tuple((round(float(x), 5), round(float(y), 5)) for (x, y) in r)
                 for r in (regions or ()))


def _page_image(doc, pno, full, regions, dpi):
    """Page as a PIL picture (optionally inverted). Returns (image, zoom)."""
    page = doc[pno]
    rect = page.rect
    zoom = max(dpi, 72.0) / 72.0
    zoom = min(zoom, 8000.0 / max(rect.width, rect.height))
    pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), alpha=False)
    img = Image.frombytes("RGB", (pix.width, pix.height), pix.samples)
    if full or regions:
        inv = ImageOps.invert(img)
        if regions:
            mask = Image.new("L", img.size, 0)
            draw = ImageDraw.Draw(mask)
            for poly in regions:
                if len(poly) >= 3:
                    draw.polygon([(x * (img.width - 1), y * (img.height - 1)) for (x, y) in poly],
                                 fill=255)
            base, other = (inv, img) if full else (img, inv)
            img = Image.composite(other, base, mask)
        else:
            img = inv
    return img, zoom


def inverted_doc(doc, pno, full, regions, dpi):
    """One-page PDF holding the page as a picture with colours inverted.
    full: invert everything.  regions: polygons (points 0..1 of the page);
    inside a polygon the colours are flipped again (full + area = area stays normal)."""
    regions = _reg_key(regions)
    key = (id(doc), pno, bool(full), regions, int(round(dpi)))
    hit = _INV_CACHE.get(key)
    if hit is not None:
        return hit[1]
    rect = doc[pno].rect
    img, _ = _page_image(doc, pno, full, regions, dpi)
    buf = io.BytesIO()
    img.save(buf, "PNG", compress_level=1)
    new = fitz.open()
    p = new.new_page(width=rect.width, height=rect.height)
    p.insert_image(p.rect, stream=buf.getvalue())
    return _remember(_INV_CACHE, key, doc, new)


def rotated_doc(doc, pno, full, regions, angle, dpi):
    """Page turned by any angle (clockwise, degrees) as a picture, corners transparent."""
    regions = _reg_key(regions)
    key = ("rot", id(doc), pno, bool(full), regions, round(float(angle), 3), int(round(dpi)))
    hit = _INV_CACHE.get(key)
    if hit is not None:
        return hit[1]
    img, zoom = _page_image(doc, pno, full, regions, dpi)
    turned = img.convert("RGBA").rotate(-float(angle), resample=Image.BICUBIC, expand=True)
    buf = io.BytesIO()
    turned.save(buf, "PNG", compress_level=1)
    new = fitz.open()
    p = new.new_page(width=turned.width / zoom, height=turned.height / zoom)
    p.insert_image(p.rect, stream=buf.getvalue())
    return _remember(_INV_CACHE, key, doc, new)


def cropped_doc(doc, pno, crop):
    """One-page PDF with only the cropped part (stays sharp / vector).
    crop = (x0, y0, x1, y1) as fractions of the page."""
    key = (id(doc), pno, tuple(round(float(v), 6) for v in crop))
    hit = _CROP_CACHE.get(key)
    if hit is not None:
        return hit[1]
    r = doc[pno].rect
    clip = fitz.Rect(r.x0 + crop[0] * r.width, r.y0 + crop[1] * r.height,
                     r.x0 + crop[2] * r.width, r.y0 + crop[3] * r.height)
    new = fitz.open()
    p = new.new_page(width=clip.width, height=clip.height)
    p.show_pdf_page(p.rect, doc, pno, clip=clip)
    return _remember(_CROP_CACHE, key, doc, new)


def rot_sign():
    """+1 if show_pdf_page(rotate=+90) turns clockwise in this PyMuPDF, else -1."""
    if _ROT_SIGN[0] is None:
        sign = 1
        try:
            a = fitz.open()
            p = a.new_page(width=100, height=50)
            p.draw_rect(fitz.Rect(0, 0, 20, 20), color=(0, 0, 0), fill=(0, 0, 0))
            b = fitz.open()
            q = b.new_page(width=50, height=100)
            q.show_pdf_page(q.rect, a, 0, rotate=90)
            pix = q.get_pixmap(alpha=False)
            if sum(pix.pixel(45, 5)[:3]) > 380:  # top-right is white: it turned the other way
                sign = -1
        except Exception:
            sign = 1
        _ROT_SIGN[0] = sign
    return _ROT_SIGN[0]


def _dims(w, h, crop, angle):
    """Size (mm) of a design after crop and rotation."""
    if crop:
        w, h = w * (crop[2] - crop[0]), h * (crop[3] - crop[1])
    a = math.radians(float(angle or 0) % 360)
    ca, sa = round(abs(math.cos(a)), 9), round(abs(math.sin(a)), 9)
    return w * ca + h * sa, w * sa + h * ca


def eff_size(it):
    w, h = design_size_mm(it["doc"], it["page"])
    return _dims(w, h, it.get("crop"), it.get("angle", 0))


def prep_item(it, s, keep):
    """Returns (doc, page_no, quarter_turns_in_degrees) ready to be placed."""
    doc, pno = it["doc"], it["page"]
    if it.get("crop"):
        doc, pno = cropped_doc(doc, pno, it["crop"]), 0
        keep.append(doc)
    full, regions = it.get("inv_full"), it.get("regions") or ()
    angle = float(it.get("angle", 0) or 0) % 360
    odd = abs(angle / 90.0 - round(angle / 90.0)) > 1e-6
    if full or regions or odd:
        d = max(s.get("invert_dpi", 300) * it["scale"],
                s.get("image_dpi", 300) if is_image(it["path"]) else 0, 72)
        if odd:
            doc = rotated_doc(doc, pno, full, regions, angle, d)
        else:
            doc = inverted_doc(doc, pno, full, regions, d)
        pno = 0
        keep.append(doc)
    quarter = 0 if odd else (int(round(angle / 90.0)) % 4) * 90
    return doc, pno, quarter


def design_size_mm(doc, page_index):
    r = doc[page_index].rect
    return r.width / MM, r.height / MM


_REUSE_OK = [True]


def _show(page, rect, doc, pno, rot, cache, keep=True):
    """Place a page. Newer PyMuPDF versions store the same source page once by
    themselves; older ones accept reuse_xref (used here when available)."""
    key = (id(doc), pno)
    xr = 0
    if _REUSE_OK[0]:
        try:
            xr = page.show_pdf_page(rect, doc, pno, rotate=int(rot), keep_proportion=keep,
                                    reuse_xref=cache.get(key, 0))
        except TypeError:  # this PyMuPDF has no reuse_xref option
            _REUSE_OK[0] = False
            xr = page.show_pdf_page(rect, doc, pno, rotate=int(rot), keep_proportion=keep)
    else:
        xr = page.show_pdf_page(rect, doc, pno, rotate=int(rot), keep_proportion=keep)
    if isinstance(xr, int) and xr > 0:
        cache[key] = xr


def _crop_marks(page, rects, s):
    """Small cut marks at the corners of every design (skipped where another design is in the way)."""
    length, off = s["mark_len"], s["mark_off"]
    if length <= 0:
        return
    pw, ph = s["paper_w"], s["paper_h"]
    shape = page.new_shape()
    drawn = False

    def free(x0, y0, x1, y1, skip):
        if x0 < 0 or y0 < 0 or x1 > pw or y1 > ph:
            return False
        for j, (a, b, c, d) in enumerate(rects):
            if j != skip and x0 < c - 0.05 and x1 > a + 0.05 and y0 < d - 0.05 and y1 > b + 0.05:
                return False
        return True

    for i, (a, b, c, d) in enumerate(rects):
        for cx, sx in ((a, -1), (c, 1)):
            for cy, sy in ((b, -1), (d, 1)):
                x0, x1 = sorted((cx + sx * off, cx + sx * (off + length)))
                if free(x0, cy - 0.05, x1, cy + 0.05, i):
                    shape.draw_line((pt(cx + sx * off), pt(cy)), (pt(cx + sx * (off + length)), pt(cy)))
                    drawn = True
                y0, y1 = sorted((cy + sy * off, cy + sy * (off + length)))
                if free(cx - 0.05, y0, cx + 0.05, y1, i):
                    shape.draw_line((pt(cx), pt(cy + sy * off)), (pt(cx), pt(cy + sy * (off + length))))
                    drawn = True
    if drawn:
        shape.finish(color=(0, 0, 0), width=0.25)
        shape.commit()


NUP_GRIDS = {1: [(1, 1)], 2: [(2, 1), (1, 2)], 4: [(2, 2)], 6: [(2, 3), (3, 2)],
             9: [(3, 3)], 16: [(4, 4)]}


def _nup_pack(sizes, s, n, grid=None, enlarge=True):
    """Every sheet is cut into equal cells. Pages per sheet: designs are scaled to fit their cell.
    Manual grid: grid=(cols, rows); enlarge=False keeps real size (only shrinks if too big)."""
    uw = s["paper_w"] - 2 * s["margin"]
    uh = s["paper_h"] - 2 * s["margin"]
    rotation = s["rotation"]

    def fit(w, h, cw, ch):
        if rotation == "auto":
            sc = max(min(cw / w, ch / h), min(cw / h, ch / w))
        else:
            ow, oh = _orient(w, h, int(rotation))
            sc = min(cw / ow, ch / oh)
        return sc if enlarge else min(sc, 1.0)

    if grid:
        grids = [(int(grid[0]), int(grid[1]))]
    else:
        grids = [(c, -(-n // c)) for c in range(1, n + 1)]
        grids = [(c, r) for (c, r) in grids if (r - 1) * c < n]  # no completely empty row
    best = None
    for (cols, rows) in grids:
        cw = (uw - (cols - 1) * s["gap_x"]) / cols
        ch = (uh - (rows - 1) * s["gap_y"]) / rows
        if cw <= 0 or ch <= 0:
            continue
        score = sum(fit(w, h, cw, ch) for (w, h) in sizes)
        if best is None or score > best[0]:
            best = (score, cols, rows, cw, ch)
    if best is None:
        raise ValueError("Margins and gaps leave no room for that many designs on a sheet")
    _, cols, rows, cw, ch = best
    per = max(min(n, cols * rows), 1)
    placements = []
    for i, (w, h) in enumerate(sizes):
        if rotation == "auto":
            rot = 90 if min(cw / h, ch / w) > min(cw / w, ch / h) else 0
        else:
            rot = int(rotation)
        ow, oh = _orient(w, h, rot)
        sc = min(cw / ow, ch / oh)
        if not enlarge:
            sc = min(sc, 1.0)
        pw, ph = ow * sc, oh * sc
        r, c = divmod(i % per, cols)
        placements.append({"idx": i, "sheet": i // per,
                           "x": s["margin"] + c * (cw + s["gap_x"]) + (cw - pw) / 2.0,
                           "y": s["margin"] + r * (ch + s["gap_y"]) + (ch - ph) / 2.0,
                           "w": pw, "h": ph, "rot": rot})
    return placements, -(-len(sizes) // per)


def _pack_buckets(sizes, owner, items, args):
    """Designs with a fixed sheet number or a group name: build the sheets one by one."""
    def fits(cis):
        try:
            _, n = pack_mixed([sizes[c] for c in sorted(cis)], *args)
        except ValueError:
            return False
        return n == 1

    buckets = {}

    def put(si, cis):
        buckets.setdefault(si, []).extend(cis)

    def top():
        return max(buckets) + 1 if buckets else 0

    group_sheet, members, auto = {}, {}, []
    for ci, oi in enumerate(owner):
        it = items[oi]
        g = (it.get("group") or "").strip()
        sh = it.get("sheet")
        if sh:
            put(int(sh) - 1, [ci])
            if g and g not in group_sheet:
                group_sheet[g] = int(sh) - 1
        elif g:
            members.setdefault(g, []).append(ci)
        else:
            auto.append(ci)
    for g, cis in members.items():
        if g in group_sheet:
            put(group_sheet[g], cis)
            continue
        if not fits(cis):
            raise ValueError("Group '%s' is too big to fit on one sheet." % g)
        for si in range(top()):
            if fits(buckets.get(si, []) + cis):
                break
        else:
            si = top()
        put(si, cis)
        group_sheet[g] = si
    for ci in auto:
        for si in range(top()):
            if fits(buckets.get(si, []) + [ci]):
                break
        else:
            si = top()
        put(si, [ci])
    placements = []
    order = [si for si in sorted(buckets) if buckets[si]]
    for fi, si in enumerate(order):
        cis = sorted(buckets[si])
        if not fits(cis):
            raise ValueError("Too many designs for sheet %d (or its group). Move some to another sheet." % (si + 1))
        pls, _ = pack_mixed([sizes[c] for c in cis], *args)
        for pl in pls:
            pl["idx"] = cis[pl["idx"]]
            pl["sheet"] = fi
            placements.append(pl)
    return placements, len(order)


def fit_dims(it, dw, dh, uw, uh, rotation):
    """Size (mm) of a design on the sheet, after the chosen size mode.
    Returns (width, height, stretch). stretch is True only for a custom size with the lock off."""
    mode = it.get("fit") or "original"
    if mode == "page":
        if rotation == "auto":
            sc = max(min(uw / dw, uh / dh), min(uw / dh, uh / dw))
        else:
            ow, oh = _orient(dw, dh, int(rotation))
            sc = min(uw / ow, uh / oh)
        return dw * sc, dh * sc, False
    if mode == "width":
        ow = dw if rotation == "auto" else _orient(dw, dh, int(rotation))[0]
        sc = uw / ow if ow > 0 else 1.0
        return dw * sc, dh * sc, False
    if mode == "custom" and it.get("cw") and it.get("ch"):
        if it.get("lock", True):
            return it["cw"], it["cw"] * dh / dw, False
        return it["cw"], it["ch"], True
    k = it.get("scale", 1.0)
    return dw * k, dh * k, False


def fill_count(it, s):
    """How many copies of this design fit on one sheet."""
    try:
        if s.get("nup"):
            return int(s["nup"])
        if s.get("grid"):
            return int(s["grid"][2])
        uw = s["paper_w"] - 2 * s["margin"]
        uh = s["paper_h"] - 2 * s["margin"]
        w, h = eff_size(it)
        dw, dh, _ = fit_dims(it, w, h, uw, uh, s["rotation"])
        rot = s["rotation"]
        if rot == "auto":
            rot = best_rotation(s["paper_w"], s["paper_h"], s["margin"], dw, dh, s["gap_x"], s["gap_y"])
        plan = plan_sheet(s["paper_w"], s["paper_h"], s["margin"], dw, dh, rot, s["gap_x"], s["gap_y"])
        return max(plan["per_sheet"], 1)
    except Exception:
        return 1


def compose_mix(items, s):
    """Many different designs on the same sheet(s)."""
    uw = s["paper_w"] - 2 * s["margin"]
    uh = s["paper_h"] - 2 * s["margin"]
    if uw <= 0 or uh <= 0:
        raise ValueError("Margins are bigger than the paper")
    rotation = s["rotation"]
    cell_fit = bool(s.get("nup")) or (bool(s.get("grid")) and bool(s.get("grid_fit")))
    sizes, owner, keys, stretch = [], [], [], {}
    shrunk = False
    for i, it in enumerate(items):
        dw, dh = eff_size(it)
        stretch[i] = False
        if not cell_fit:
            dw, dh, stretch[i] = fit_dims(it, dw, dh, uw, uh, rotation)
        if rotation == "auto":
            fit = max(min(uw / dw, uh / dh), min(uw / dh, uh / dw))
        else:
            ow, oh = _orient(dw, dh, int(rotation))
            fit = min(uw / ow, uh / oh)
        if fit < 1.0:
            dw, dh = dw * fit * 0.9995, dh * fit * 0.9995
            shrunk = True
        for c in range(max(int(it["copies"]), 0)):
            sizes.append((dw, dh))
            owner.append(i)
            keys.append((it.get("id", i), c))
    if not sizes:
        raise ValueError("Set at least 1 copy for a design")
    args = (s["paper_w"], s["paper_h"], s["margin"], s["gap_x"], s["gap_y"], rotation,
            s["center"], s.get("arrange", "best"), s.get("limit", 0))
    use_buckets = (not s.get("nup")) and (not s.get("grid")) and any(
        it.get("sheet") or (it.get("group") or "").strip() for it in items if int(it["copies"]) > 0)
    if s.get("nup"):
        placements, n_sheets = _nup_pack(sizes, s, int(s["nup"]))
    elif s.get("grid"):
        cols, rows, n = s["grid"]
        placements, n_sheets = _nup_pack(sizes, s, n, (cols, rows), bool(s.get("grid_fit")))
    elif use_buckets:
        placements, n_sheets = _pack_buckets(sizes, owner, items, args)
    else:
        placements, n_sheets = pack_mixed(sizes, *args)
    manual = s.get("manual") or {}
    for pl in placements:  # positions the user dragged by hand
        pl["key"] = keys[pl["idx"]]
        m = manual.get(pl["key"])
        if m:
            pl["sheet"], pl["x"], pl["y"] = m[0], m[1], m[2]
    # draw order = layer order (higher layer is drawn later, so it is on top)
    placements.sort(key=lambda pl: items[owner[pl["idx"]]].get("layer", 0))
    n_sheets = max(max(pl["sheet"] for pl in placements) + 1, int(s.get("min_sheets", 0)))
    out = fitz.open()
    for _ in range(n_sheets):
        out.new_page(width=pt(s["paper_w"]), height=pt(s["paper_h"]))
    cache, keep, prepped = {}, [], {}
    sheet_rot = s.get("sheet_rot") or {}
    for si in range(n_sheets):  # PyMuPDF: fetch each page fresh after all are created
        page = out[si]
        border = page.new_shape() if s.get("border") else None
        rects = []
        for pl in placements:
            if pl["sheet"] != si:
                continue
            rects.append((pl["x"], pl["y"], pl["x"] + pl["w"], pl["y"] + pl["h"]))
            oi = owner[pl["idx"]]
            if oi not in prepped:
                prepped[oi] = prep_item(items[oi], s, keep)
            d_doc, d_no, quarter = prepped[oi]
            rect = fitz.Rect(pt(pl["x"]), pt(pl["y"]), pt(pl["x"] + pl["w"]), pt(pl["y"] + pl["h"]))
            _show(page, rect, d_doc, d_no, (int(pl["rot"]) + quarter * rot_sign()) % 360, cache,
                  not stretch.get(oi, False))
            if border is not None:
                border.draw_rect(rect)
        if border is not None:
            border.finish(color=(0, 0, 0), width=max(pt(s.get("border_w", 0.3)), 0.1))
            border.commit()
        if s.get("crop_marks") and rects:
            _crop_marks(page, rects, s)
        if sheet_rot.get(si):
            page.set_rotation(int(sheet_rot[si]) % 360)  # turns the whole sheet (not the designs)
    return out, {"sheets": n_sheets, "placed": len(placements), "shrunk": shrunk,
                 "placements": placements}


def render_preview(doc, index, max_side=1600):
    """Sheet picture for the screen (one render, then just resized)."""
    page = doc[index]
    zoom = max_side / max(page.rect.width, page.rect.height)
    pix = page.get_pixmap(matrix=fitz.Matrix(zoom, zoom), alpha=False)
    return Image.frombytes("RGB", (pix.width, pix.height), pix.samples)


# ===========================================================================
# Windows printing
# ===========================================================================
def list_printers():
    import win32print
    flags = win32print.PRINTER_ENUM_LOCAL | win32print.PRINTER_ENUM_CONNECTIONS
    names = [p[2] for p in win32print.EnumPrinters(flags)]
    try:
        default = win32print.GetDefaultPrinter()
    except Exception:
        default = names[0] if names else ""
    return names, default


def print_document(doc, printer_name, copies=1, title="Sheet Printer", max_dpi=600, pages=None):
    import win32con
    import win32ui
    from PIL import ImageWin

    hdc = win32ui.CreateDC()
    hdc.CreatePrinterDC(printer_name)
    dpi = min(max(hdc.GetDeviceCaps(win32con.LOGPIXELSX),
                  hdc.GetDeviceCaps(win32con.LOGPIXELSY)), max_dpi)
    phys_w = hdc.GetDeviceCaps(win32con.PHYSICALWIDTH)
    phys_h = hdc.GetDeviceCaps(win32con.PHYSICALHEIGHT)
    off_x = hdc.GetDeviceCaps(win32con.PHYSICALOFFSETX)
    off_y = hdc.GetDeviceCaps(win32con.PHYSICALOFFSETY)
    order = list(pages) if pages else list(range(len(doc)))
    hdc.StartDoc(title)
    try:
        for _ in range(max(int(copies), 1)):
            for i in order:
                with FITZ_LOCK:
                    pix = doc[i].get_pixmap(dpi=dpi, alpha=False)
                    img = Image.frombytes("RGB", (pix.width, pix.height), pix.samples)
                if (img.width > img.height) != (phys_w > phys_h):  # sheet turned: keep it undistorted
                    img = img.rotate(90, expand=True)
                hdc.StartPage()
                ImageWin.Dib(img).draw(hdc.GetHandleOutput(),
                                       (-off_x, -off_y, -off_x + phys_w, -off_y + phys_h))
                hdc.EndPage()
        hdc.EndDoc()
    except Exception:
        hdc.AbortDoc()
        raise
    finally:
        hdc.DeleteDC()


def open_printer_preferences(printer_name):
    subprocess.Popen(["rundll32", "printui.dll,PrintUIEntry", "/e", "/n", printer_name])


# ===========================================================================
# Updater (GitHub releases)
# ===========================================================================
GITHUB_USER = "adibuddin905-web"
GITHUB_REPO = "sheet-printer"
ASSET_NAME = "SheetPrinter.exe"
API = "https://api.github.com/repos/%s/%s/releases/latest" % (GITHUB_USER, GITHUB_REPO)
RELEASES_PAGE = "https://github.com/%s/%s/releases" % (GITHUB_USER, GITHUB_REPO)


def _ver(text):
    nums = []
    for p in text.strip().lstrip("vV").split("."):
        digits = "".join(ch for ch in p if ch.isdigit())
        nums.append(int(digits) if digits else 0)
    return tuple(nums)


def check_latest():
    req = urllib.request.Request(API, headers={"User-Agent": "SheetPrinter"})
    with urllib.request.urlopen(req, timeout=15) as r:
        data = json.loads(r.read().decode("utf-8"))
    tag = data.get("tag_name", "")
    url = None
    for a in data.get("assets", []):
        if a.get("name") == ASSET_NAME:
            url = a.get("browser_download_url")
    return tag, url, _ver(tag) > _ver(__version__)


def download_and_replace(url, progress=None):
    if not getattr(sys, "frozen", False):
        raise RuntimeError("Auto-update only works in the installed .exe version.")
    exe = sys.executable
    tmp_dir = tempfile.mkdtemp(prefix="sheetprinter_")
    new_exe = os.path.join(tmp_dir, "SheetPrinter_new.exe")
    req = urllib.request.Request(url, headers={"User-Agent": "SheetPrinter"})
    with urllib.request.urlopen(req, timeout=120) as r, open(new_exe, "wb") as f:
        total = int(r.headers.get("Content-Length") or 0)
        done = 0
        while True:
            chunk = r.read(1024 * 256)
            if not chunk:
                break
            f.write(chunk)
            done += len(chunk)
            if progress:
                progress(done, total)
    bat = os.path.join(tmp_dir, "update.bat")
    with open(bat, "w") as f:
        f.write("@echo off\r\n"
                "ping 127.0.0.1 -n 3 >nul\r\n"
                ":retry\r\n"
                'move /Y "%s" "%s" >nul 2>&1\r\n'
                "if errorlevel 1 (ping 127.0.0.1 -n 2 >nul & goto retry)\r\n"
                'start "" "%s"\r\n' % (new_exe, exe, exe))
    subprocess.Popen(["cmd", "/c", bat], creationflags=0x08000000)


def clean_number(text):
    try:
        v = float(str(text).replace(",", "."))
    except ValueError:
        return text
    return ("%.4f" % v).rstrip("0").rstrip(".")


class AreaSelector(tk.Toplevel):
    """Pick the areas to invert. Rectangle: click two corners (or drag). Shape: click points,
    then 'Close shape'. Freehand: hold the button and draw."""

    def __init__(self, master, img, regions, base_inverted, on_done):
        super().__init__(master)
        self.title("Select the area to invert")
        self.transient(master)
        self.on_done = on_done
        scale = min(900.0 / img.width, 600.0 / img.height)
        self.w, self.h = max(int(img.width * scale), 50), max(int(img.height * scale), 50)
        shown = img.resize((self.w, self.h), Image.LANCZOS)
        flipped = ImageOps.invert(shown)
        self.base, self.other = (flipped, shown) if base_inverted else (shown, flipped)
        self.regions = [[(x * self.w, y * self.h) for (x, y) in r] for r in regions]
        self.tool = tk.StringVar(value="rect")
        self.pend = None
        self.down = None
        self.moved = False
        self.cur = None
        bar = ttk.Frame(self, padding=6)
        bar.pack(fill="x")
        for val, text in (("rect", "Rectangle"), ("poly", "Shape (click points)"), ("free", "Freehand")):
            ttk.Radiobutton(bar, text=text, variable=self.tool, value=val,
                            command=self.reset_pending).pack(side="left", padx=4)
        ttk.Button(bar, text="Close shape", command=self.close_poly).pack(side="left", padx=8)
        ttk.Button(bar, text="Undo last", command=self.undo).pack(side="left")
        ttk.Button(bar, text="Clear all", command=self.clear).pack(side="left", padx=4)
        ttk.Button(bar, text="Cancel", command=self.destroy).pack(side="right")
        ttk.Button(bar, text="Done", style="Big.TButton", command=self.finish).pack(side="right", padx=6)
        self.hint = ttk.Label(self, foreground="#555",
                              text="Rectangle: click one corner, then the opposite corner. "
                                   "Selected areas are shown inverted.")
        self.hint.pack(anchor="w", padx=8)
        self.canvas = tk.Canvas(self, width=self.w, height=self.h, highlightthickness=0, cursor="crosshair")
        self.canvas.pack(padx=8, pady=8)
        self.canvas.bind("<ButtonPress-1>", self.press)
        self.canvas.bind("<B1-Motion>", self.drag)
        self.canvas.bind("<ButtonRelease-1>", self.release)
        self.canvas.bind("<Motion>", self.hover)
        self.bind("<Return>", lambda e: self.close_poly())
        self.bind("<Escape>", lambda e: self.reset_pending())
        self.redraw()
        self.grab_set()

    def redraw(self):
        from PIL import ImageTk
        mask = Image.new("L", (self.w, self.h), 0)
        d = ImageDraw.Draw(mask)
        for poly in self.regions:
            if len(poly) >= 3:
                d.polygon(poly, fill=255)
        self._photo = ImageTk.PhotoImage(Image.composite(self.other, self.base, mask))
        self.canvas.delete("all")
        self.canvas.create_image(0, 0, anchor="nw", image=self._photo)
        for poly in self.regions:
            if len(poly) >= 3:
                self.canvas.create_polygon(poly, outline="#e00000", fill="", width=2)

    def _clip(self, e):
        return (min(max(e.x, 0), self.w), min(max(e.y, 0), self.h))

    def reset_pending(self):
        self.pend = None
        self.cur = None
        self.canvas.delete("tmp")
        t = self.tool.get()
        self.hint.config(text={"rect": "Rectangle: click one corner, then the opposite corner.",
                               "poly": "Shape: click each corner point, then press 'Close shape' (or Enter).",
                               "free": "Freehand: hold the button, draw around the area, then let go."}[t])

    def _add_rect(self, a, b):
        if abs(a[0] - b[0]) > 2 and abs(a[1] - b[1]) > 2:
            self.regions.append([(a[0], a[1]), (b[0], a[1]), (b[0], b[1]), (a[0], b[1])])
        self.pend = None
        self.redraw()

    def press(self, e):
        self.down = self._clip(e)
        self.moved = False
        if self.tool.get() == "free":
            self.cur = [self.down]

    def drag(self, e):
        if self.down is None:
            return
        p = self._clip(e)
        if abs(p[0] - self.down[0]) > 5 or abs(p[1] - self.down[1]) > 5:
            self.moved = True
        t = self.tool.get()
        self.canvas.delete("tmp")
        if t == "free" and self.cur is not None:
            self.cur.append(p)
            if len(self.cur) > 1:
                self.canvas.create_line(self.cur, fill="#e00000", width=2, tags="tmp")
        elif t == "rect" and self.moved:
            self.canvas.create_rectangle(self.down[0], self.down[1], p[0], p[1],
                                         outline="#e00000", width=2, tags="tmp")

    def release(self, e):
        if self.down is None:
            return
        p = self._clip(e)
        t = self.tool.get()
        if t == "free":
            poly = (self.cur or []) + [p]
            if len(poly) >= 3:
                self.regions.append(poly)
            self.cur = None
            self.redraw()
        elif t == "rect":
            if self.moved:
                self._add_rect(self.down, p)
            elif self.pend is None:
                self.pend = p
                self.canvas.create_oval(p[0] - 4, p[1] - 4, p[0] + 4, p[1] + 4, fill="#e00000", outline="", tags="tmp")
                self.hint.config(text="Now click the opposite corner.")
            else:
                self._add_rect(self.pend, p)
                self.hint.config(text="Done. Click again for another area, or press Done.")
        else:  # polygon
            if not self.moved:
                self.pend = (self.pend or []) + [p]
                self.hover(e)
        self.down = None

    def hover(self, e):
        if self.down is not None:
            return
        p = self._clip(e)
        t = self.tool.get()
        self.canvas.delete("tmp")
        if t == "rect" and self.pend:
            self.canvas.create_rectangle(self.pend[0], self.pend[1], p[0], p[1],
                                         outline="#e00000", width=2, dash=(4, 3), tags="tmp")
        elif t == "poly" and self.pend:
            pts = list(self.pend) + [p]
            self.canvas.create_line(pts, fill="#e00000", width=2, tags="tmp")
            for q in self.pend:
                self.canvas.create_oval(q[0] - 3, q[1] - 3, q[0] + 3, q[1] + 3, fill="#e00000", outline="", tags="tmp")

    def close_poly(self):
        if self.tool.get() == "poly" and self.pend and len(self.pend) >= 3:
            self.regions.append(list(self.pend))
            self.pend = None
            self.redraw()

    def undo(self):
        if self.regions:
            self.regions.pop()
            self.redraw()

    def clear(self):
        self.regions = []
        self.redraw()

    def finish(self):
        self.close_poly()
        out = [[(x / self.w, y / self.h) for (x, y) in r] for r in self.regions if len(r) >= 3]
        self.destroy()
        self.on_done(out)


class CropDialog(tk.Toplevel):
    """Crop: click two corners (or drag a box), or type Left / Top / Width / Height in mm."""

    def __init__(self, master, img, page_w, page_h, on_done):
        super().__init__(master)
        from PIL import ImageTk
        self.title("Crop the design")
        self.transient(master)
        self.on_done = on_done
        self.pw, self.ph = page_w, page_h
        scale = min(900.0 / img.width, 600.0 / img.height)
        self.w, self.h = max(int(img.width * scale), 50), max(int(img.height * scale), 50)
        self._photo = ImageTk.PhotoImage(img.resize((self.w, self.h), Image.LANCZOS))
        self.rect = None
        self.pend = None
        self.down = None
        self.moved = False
        self.vars = {k: tk.StringVar() for k in ("left", "top", "width", "height")}
        bar = ttk.Frame(self, padding=6)
        bar.pack(fill="x")
        for k, text in (("left", "Left"), ("top", "Top"), ("width", "Width"), ("height", "Height")):
            ttk.Label(bar, text=text).pack(side="left", padx=(6, 2))
            e = ttk.Entry(bar, textvariable=self.vars[k], width=8)
            e.pack(side="left")
            e.bind("<Return>", lambda ev: self.from_numbers())
            e.bind("<FocusOut>", lambda ev: self.from_numbers())
        ttk.Label(bar, text="mm").pack(side="left", padx=4)
        ttk.Button(bar, text="Cancel", command=self.destroy).pack(side="right")
        ttk.Button(bar, text="Done - add crop", style="Big.TButton", command=self.finish).pack(side="right", padx=6)
        self.hint = ttk.Label(self, foreground="#555",
                              text="Page size %.1f x %.1f mm.  Click one corner of the part you want, "
                                   "then the opposite corner." % (page_w, page_h))
        self.hint.pack(anchor="w", padx=8)
        self.canvas = tk.Canvas(self, width=self.w, height=self.h, highlightthickness=0, cursor="crosshair")
        self.canvas.pack(padx=8, pady=8)
        self.canvas.create_image(0, 0, anchor="nw", image=self._photo)
        self.canvas.bind("<ButtonPress-1>", self.press)
        self.canvas.bind("<B1-Motion>", self.drag)
        self.canvas.bind("<ButtonRelease-1>", self.release)
        self.canvas.bind("<Motion>", self.hover)
        self.grab_set()

    def set_rect(self, x0, y0, x1, y1):
        x0, x1 = sorted((min(max(x0, 0.0), 1.0), min(max(x1, 0.0), 1.0)))
        y0, y1 = sorted((min(max(y0, 0.0), 1.0), min(max(y1, 0.0), 1.0)))
        self.rect = (x0, y0, x1, y1)
        self.vars["left"].set("%.2f" % (x0 * self.pw))
        self.vars["top"].set("%.2f" % (y0 * self.ph))
        self.vars["width"].set("%.2f" % ((x1 - x0) * self.pw))
        self.vars["height"].set("%.2f" % ((y1 - y0) * self.ph))
        self.canvas.delete("box")
        self.canvas.delete("tmp")
        self.canvas.create_rectangle(x0 * self.w, y0 * self.h, x1 * self.w, y1 * self.h,
                                     outline="#e00000", width=2, tags="box")

    def _clip(self, e):
        return (min(max(e.x, 0), self.w), min(max(e.y, 0), self.h))

    def press(self, e):
        self.down = self._clip(e)
        self.moved = False

    def drag(self, e):
        if self.down is None:
            return
        p = self._clip(e)
        if abs(p[0] - self.down[0]) > 5 or abs(p[1] - self.down[1]) > 5:
            self.moved = True
        if self.moved:
            self.set_rect(self.down[0] / self.w, self.down[1] / self.h, p[0] / self.w, p[1] / self.h)

    def release(self, e):
        if self.down is None:
            return
        p = self._clip(e)
        if not self.moved:
            if self.pend is None:
                self.pend = p
                self.canvas.create_oval(p[0] - 4, p[1] - 4, p[0] + 4, p[1] + 4, fill="#e00000", outline="", tags="tmp")
                self.hint.config(text="Now click the opposite corner.")
            else:
                self.set_rect(self.pend[0] / self.w, self.pend[1] / self.h, p[0] / self.w, p[1] / self.h)
                self.pend = None
                self.hint.config(text="You can fine-tune with the numbers, or click again to start over. Then press Done.")
        else:
            self.pend = None
        self.down = None

    def hover(self, e):
        if self.down is not None or self.pend is None:
            return
        p = self._clip(e)
        self.canvas.delete("tmp")
        self.canvas.create_rectangle(self.pend[0], self.pend[1], p[0], p[1],
                                     outline="#e00000", width=2, dash=(4, 3), tags="tmp")

    def from_numbers(self):
        try:
            l, t, w, h = (float(self.vars[k].get().replace(",", ".")) for k in ("left", "top", "width", "height"))
        except ValueError:
            return
        if w > 0 and h > 0:
            self.set_rect(l / self.pw, t / self.ph, (l + w) / self.pw, (t + h) / self.ph)

    def finish(self):
        self.from_numbers()
        if not self.rect or (self.rect[2] - self.rect[0]) * self.pw < 0.5 or (self.rect[3] - self.rect[1]) * self.ph < 0.5:
            messagebox.showinfo("Crop", "Pick the part to keep first: click two corners on the design.", parent=self)
            return
        r = self.rect
        self.destroy()
        self.on_done(r)


class ScrollFrame(ttk.Frame):
    """A frame that scrolls (scrollbar, or two-finger touchpad scroll)."""

    def __init__(self, parent, width=310):
        super().__init__(parent)
        self.cv = tk.Canvas(self, highlightthickness=0, width=width)
        sb = ttk.Scrollbar(self, orient="vertical", command=self.cv.yview)
        self.inner = ttk.Frame(self.cv, padding=10)
        self.win = self.cv.create_window((0, 0), window=self.inner, anchor="nw")
        self.cv.configure(yscrollcommand=sb.set)
        self.cv.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.inner.bind("<Configure>", lambda e: self.cv.configure(scrollregion=self.cv.bbox("all")))
        self.cv.bind("<Configure>", lambda e: self.cv.itemconfigure(self.win, width=e.width))

    def scroll(self, delta):
        self.cv.yview_scroll(int(-delta / 120) or (-1 if delta > 0 else 1), "units")


SAVE_KEYS = ("preset", "orient", "paper_w", "paper_h", "margin", "gap_x", "gap_y", "rotation", "center",
             "crop", "border", "border_w", "image_dpi", "mark_len", "mark_off", "unit", "arrange",
             "invert_dpi", "pages", "limit", "nup", "layout", "grid_rows", "grid_cols", "grid_n",
             "grid_fit", "printer", "quality")
NO_TRACE = ("unit", "printer", "sheet_copies", "quality")
FIT_MODES = {"Original size (use Size %)": "original", "Fit to page": "page",
             "Fit to page width": "width", "Custom size": "custom"}
FIT_NAMES = {v: k for k, v in FIT_MODES.items()}
LAYOUTS = ("Automatic (real size)", "Pages per sheet", "Manual grid")
QUALITY = {"Draft (150 dpi)": 150, "Normal (300 dpi)": 300, "High (600 dpi)": 600}


def settings_file():
    base = os.environ.get("APPDATA") or os.path.expanduser("~")
    return os.path.join(base, "SheetPrinter", "settings.json")


def load_saved():
    try:
        with open(settings_file(), "r", encoding="utf-8") as f:
            data = json.load(f)
        return data if isinstance(data, dict) else {}
    except Exception:
        return {}


class UpdateDialog(tk.Toplevel):
    """Shows installed / latest version, then downloads with a progress bar."""

    def __init__(self, app, tag, url):
        super().__init__(app)
        self.app, self.url = app, url
        self.title("Update")
        self.transient(app)
        self.resizable(False, False)
        pad = ttk.Frame(self, padding=18)
        pad.pack()
        ttk.Label(pad, text="Installed version:  v%s" % __version__).grid(row=0, column=0, sticky="w", pady=2)
        ttk.Label(pad, text="Latest version:       %s" % tag, style="Head.TLabel").grid(row=1, column=0, sticky="w", pady=2)
        ttk.Label(pad, foreground="#555", wraplength=340,
                  text="The app will close, update itself and open again. Your settings are kept. "
                       "Your files are never touched.").grid(row=2, column=0, sticky="w", pady=8)
        self.bar = ttk.Progressbar(pad, length=340, mode="determinate", maximum=100)
        self.bar.grid(row=3, column=0, pady=4)
        self.msg = ttk.Label(pad, text="", foreground="#555")
        self.msg.grid(row=4, column=0, sticky="w")
        bf = ttk.Frame(pad)
        bf.grid(row=5, column=0, sticky="e", pady=(10, 0))
        self.close_btn = ttk.Button(bf, text="Not now", command=self.destroy)
        self.close_btn.pack(side="right")
        self.go_btn = ttk.Button(bf, text="Update now", style="Big.TButton", command=self.start)
        self.go_btn.pack(side="right", padx=8)
        if not url:
            self.go_btn.state(["disabled"])
            self.msg.config(text="No SheetPrinter.exe is attached to this release yet.", foreground="#b00020")
        self.grab_set()

    def progress(self, done, total):
        def upd():
            if total:
                self.bar["value"] = done * 100.0 / total
                self.msg.config(text="Downloading...  %.1f of %.1f MB" % (done / 1048576.0, total / 1048576.0))
            else:
                self.msg.config(text="Downloading...  %.1f MB" % (done / 1048576.0))
        self.app.q.put(upd)

    def start(self):
        self.go_btn.state(["disabled"])
        self.close_btn.state(["disabled"])
        self.msg.config(text="Starting download...", foreground="#555")

        def work():
            try:
                download_and_replace(self.url, self.progress)
                self.app.q.put(self.finish)
            except Exception as e:
                err = str(e)
                self.app.q.put(lambda: self.failed(err))
        threading.Thread(target=work, daemon=True).start()

    def finish(self):
        self.msg.config(text="Done. Restarting...")
        self.app.save_settings()
        self.app.destroy()
        sys.exit(0)

    def failed(self, err):
        self.msg.config(text="Update failed: %s" % err, foreground="#b00020")
        self.close_btn.state(["!disabled"])


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("Sheet Printer  v%s" % __version__)
        self.geometry("1280x800")
        self.minsize(1000, 620)
        try:
            self.state("zoomed")
        except tk.TclError:
            pass
        saved = load_saved()
        self.q = queue.Queue()
        self.busy = False
        self.pending = False
        self.out = None
        self.preview_index = 0
        self.preview_side = 1600
        self.preview_pil = None
        self._photo = None
        self._photo_src = None
        self._photo_size = None
        self._after = None
        self._draw_after = None
        self._muting = False
        self._loading = False
        self.unit = "mm"
        self.items = []
        self._next_id = 1
        self.manual = {}            # hand-placed copies: (design id, copy no.) -> (sheet, x, y) in mm
        self.min_sheets = 0         # blank sheets added by the user
        self.sheet_rot = {}         # whole-sheet rotation: sheet index -> degrees
        self.last_placements = []
        self.last_paper = (210.0, 297.0)
        self.last_margin = 10.0
        self.zoom = 1.0
        self._view = None
        self._drag = None
        self._tpress = None
        self.sel_id = None          # main selected design
        self.sel_ids = set()        # all selected designs
        self.sel_key = None         # main selected copy
        self.sel_keys = set()       # all selected copies
        self.mm_spins = []
        self.vis = []
        self.printers, self.default_printer = [], ""

        self.v = {}
        for name, default in [
            ("preset", "A4"), ("orient", "Portrait"), ("paper_w", "210"), ("paper_h", "297"),
            ("margin", "10"), ("gap_x", "5"), ("gap_y", "5"), ("rotation", "0"),
            ("center", "1"), ("crop", "1"), ("border", "0"), ("border_w", "0.3"),
            ("image_dpi", "300"), ("mark_len", "4"), ("mark_off", "1"), ("unit", "mm"),
            ("arrange", "Best fit (saves paper)"), ("invert_dpi", "300"), ("pages", "all"),
            ("limit", "0"), ("printer", ""), ("sheet_copies", "1"), ("nup", "4"),
            ("layout", LAYOUTS[0]), ("grid_rows", "2"), ("grid_cols", "2"), ("grid_n", "0"),
            ("grid_fit", "1"), ("quality", "Normal (300 dpi)"),
            ("d_copies", "1"), ("d_scale", "100"), ("d_angle", "0"), ("d_inv", "0"),
            ("d_sheet", "Auto"), ("d_group", ""), ("d_step", "1"), ("d_fit", FIT_NAMES["original"]),
            ("d_cw", "0"), ("d_ch", "0"), ("d_lock", "1"), ("d_fill", "0"), ("d_x", "0"), ("d_y", "0"),
        ]:
            self.v[name] = tk.StringVar(value=default)
        for k in SAVE_KEYS:
            if k in saved and k in self.v:
                self.v[k].set(str(saved[k]))
        if self.v["unit"].get() in UNITS:
            self.unit = self.v["unit"].get()
        else:
            self.v["unit"].set("mm")
        for name, var in self.v.items():
            if name not in NO_TRACE and not name.startswith("d_"):
                var.trace_add("write", lambda *a: self.schedule())
        self.adv = tk.BooleanVar(value=bool(saved.get("adv", False)))
        self.mode = tk.StringVar(value=saved.get("mode") if saved.get("mode") in ("mix", "repeat") else "mix")
        self.show_sizes = tk.BooleanVar(value=True)

        self._style()
        self._build_ui()
        self._load_printers()
        self.bind_all("<MouseWheel>", self._wheel)
        for cls in ("TCombobox", "TSpinbox"):  # do not change values by accident while scrolling
            self.bind_class(cls, "<MouseWheel>", lambda e: (self._wheel(e), "break")[1])
        self.bind("<Control-o>", lambda e: self.add_files())
        self.bind("<Control-p>", lambda e: self.do_print())
        self.bind("<Control-s>", lambda e: self.save_pdf())
        self.bind("<Control-d>", lambda e: self.duplicate_item())
        self.bind("<Control-0>", lambda e: self.zoom_to(1.0))
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.after(40, self._poll)
        self.after(1500, lambda: self.check_update(silent=True))

    # ---------- settings kept between runs ----------
    def save_settings(self):
        try:
            data = {k: self.v[k].get() for k in SAVE_KEYS}
            data["adv"] = bool(self.adv.get())
            data["mode"] = self.mode.get()
            os.makedirs(os.path.dirname(settings_file()), exist_ok=True)
            with open(settings_file(), "w", encoding="utf-8") as f:
                json.dump(data, f)
        except Exception:
            pass

    def on_close(self):
        self.save_settings()
        self.destroy()

    # ---------- look ----------
    def _style(self):
        st = ttk.Style(self)
        st.configure("TButton", padding=(10, 6))
        st.configure("Big.TButton", padding=(18, 8), font=("Segoe UI", 11, "bold"))
        st.configure("Treeview", rowheight=58)
        st.configure("TNotebook.Tab", padding=(16, 8))
        st.configure("Head.TLabel", font=("Segoe UI", 10, "bold"))

    def _wheel(self, e):
        w = self.winfo_containing(e.x_root, e.y_root)
        while w is not None:
            if isinstance(w, ScrollFrame):
                w.scroll(e.delta)
                return
            if w is self.canvas:
                if e.state & 0x0004:  # Ctrl + scroll = zoom
                    self.zoom_to(self.zoom * (1.15 if e.delta > 0 else 1 / 1.15))
                elif e.state & 0x0001:
                    self.canvas.xview_scroll(-1 if e.delta > 0 else 1, "units")
                else:
                    self.canvas.yview_scroll(-1 if e.delta > 0 else 1, "units")
                return
            w = getattr(w, "master", None)

    def _poll(self):
        while True:
            try:
                fn = self.q.get_nowait()
            except queue.Empty:
                break
            try:
                fn()
            except Exception as e:
                self.status.config(text="Problem: %s" % e, foreground="#b00020")
        self.after(40, self._poll)

    def spin(self, parent, key, step, kind="int", lo=0, hi=100000, width=9, cmd=None):
        """Number box with up/down arrows (also the keyboard Up / Down keys)."""
        fmt = "%.3f" if kind == "mm" else "%.1f" if kind == "float" else "%.0f"

        def on_arrow():
            self.v[key].set(clean_number(self.v[key].get()))
            if cmd:
                cmd()
        inc = step / UNITS[self.unit] if kind == "mm" else step
        sp = ttk.Spinbox(parent, textvariable=self.v[key], from_=lo, to=hi, increment=inc,
                         width=width, format=fmt, command=on_arrow)
        if cmd:
            sp.bind("<Return>", lambda e: cmd())
            sp.bind("<FocusOut>", lambda e: cmd())
        if kind == "mm":
            self.mm_spins.append((sp, step))
        return sp

    def _vis(self, widget, pred):
        """Show the widget only while pred() is true."""
        self.vis.append((widget, pred))
        return widget

    def update_visibility(self):
        for w, pred in self.vis:
            try:
                if pred():
                    w.grid()
                else:
                    w.grid_remove()
            except tk.TclError:
                pass

    # ---------- screen ----------
    def _build_ui(self):
        adv = lambda: self.adv.get()
        mix = lambda: self.mode.get() == "mix"
        top = ttk.Frame(self, padding=(8, 6))
        top.pack(side="top", fill="x")
        ttk.Button(top, text="+  Add designs", command=self.add_files).pack(side="left")
        mf = ttk.Frame(top)
        mf.pack(side="left", padx=14)
        ttk.Radiobutton(mf, text="One design repeated", variable=self.mode, value="repeat",
                        command=self.apply_mode).pack(side="left", padx=4)
        ttk.Radiobutton(mf, text="Many designs", variable=self.mode, value="mix",
                        command=self.apply_mode).pack(side="left", padx=4)
        ttk.Label(top, text="Paper").pack(side="left", padx=(8, 4))
        pc = ttk.Combobox(top, textvariable=self.v["preset"], values=list(PAPER_SIZES),
                          width=9, state="readonly")
        pc.pack(side="left")
        pc.bind("<<ComboboxSelected>>", lambda e: self.apply_preset())
        oc = ttk.Combobox(top, textvariable=self.v["orient"], values=["Portrait", "Landscape"],
                          width=10, state="readonly")
        oc.pack(side="left", padx=6)
        oc.bind("<<ComboboxSelected>>", lambda e: self.apply_orientation())
        ttk.Button(top, text="PRINT", style="Big.TButton", command=self.do_print).pack(side="right")
        ttk.Button(top, text="Save PDF", command=self.save_pdf).pack(side="right", padx=6)
        ttk.Button(top, text="Update", command=lambda: self.check_update(False)).pack(side="right")
        ttk.Checkbutton(top, text="Advanced", variable=self.adv,
                        command=self.update_visibility).pack(side="right", padx=14)

        self.status = ttk.Label(self, text="Click '+ Add designs' to start", anchor="w",
                                padding=(10, 5), foreground="#555")
        self.status.pack(side="bottom", fill="x")

        body = ttk.Frame(self)
        body.pack(fill="both", expand=True)

        # --- left: the designs
        self.left = ttk.LabelFrame(body, text="Designs", padding=6)
        self.left.pack(side="left", fill="y", padx=(8, 4), pady=(0, 6))
        tf = ttk.Frame(self.left)
        tf.pack(fill="both", expand=True)
        self.tree = ttk.Treeview(tf, columns=("n", "place"), show="tree headings",
                                 height=10, selectmode="extended")
        self.tree.heading("#0", text="Design")
        self.tree.heading("n", text="Copies")
        self.tree.heading("place", text="Sheet")
        self.tree.column("#0", width=170, anchor="w")
        self.tree.column("n", width=52, anchor="center")
        self.tree.column("place", width=70, anchor="center")
        sb = ttk.Scrollbar(tf, orient="vertical", command=self.tree.yview)
        self.tree.configure(yscrollcommand=sb.set)
        self.tree.pack(side="left", fill="both", expand=True)
        sb.pack(side="right", fill="y")
        self.tree.bind("<<TreeviewSelect>>", self.on_select)
        self.tree.bind("<Delete>", lambda e: self.remove_item())
        self.tree.bind("<Control-a>", lambda e: (self.select_all(), "break")[1])
        self.tree.bind("<ButtonPress-1>", self._tree_press, add="+")
        self.tree.bind("<ButtonRelease-1>", self._tree_release, add="+")
        bf = ttk.Frame(self.left)
        bf.pack(fill="x", pady=(6, 0))
        for i, (text, cmd) in enumerate((("Order up", self.move_up), ("Order down", self.move_down),
                                         ("Duplicate", self.duplicate_item), ("Remove", self.remove_item),
                                         ("Select all", self.select_all), ("Remove all", self.clear_items))):
            ttk.Button(bf, text=text, command=cmd).grid(row=i // 2, column=i % 2, sticky="we", padx=2, pady=2)
        bf.columnconfigure(0, weight=1)
        bf.columnconfigure(1, weight=1)
        ttk.Label(self.left, foreground="#555", wraplength=250,
                  text="Ctrl+click or Shift+click selects several. Drag a row to reorder.").pack(anchor="w", pady=(4, 0))

        # --- right: settings in two tabs
        self.nb = ttk.Notebook(body)
        self.nb.pack(side="right", fill="y", padx=(4, 8), pady=(0, 6))
        self.sf_design = ScrollFrame(self.nb)
        self.sf_page = ScrollFrame(self.nb)
        self.nb.add(self.sf_design, text="Selected design")
        self.nb.add(self.sf_page, text="Page")
        self._design_tab(self.sf_design.inner, adv, mix)
        self._page_tab(self.sf_page.inner, adv, mix)

        # --- middle: the sheet
        self.mid = ttk.Frame(body)
        self.mid.pack(side="left", fill="both", expand=True, pady=(0, 6))
        mid = self.mid
        nav = ttk.Frame(mid)
        nav.pack(fill="x")
        ttk.Button(nav, text="◀  Previous sheet", command=lambda: self.nav(-1)).pack(side="left")
        self.page_lbl = ttk.Label(nav, text="Sheet - / -", style="Head.TLabel")
        self.page_lbl.pack(side="left", padx=14)
        ttk.Button(nav, text="Next sheet  ▶", command=lambda: self.nav(1)).pack(side="left")
        ttk.Button(nav, text="Fit", width=5, command=lambda: self.zoom_to(1.0)).pack(side="right")
        ttk.Button(nav, text="Zoom +", command=lambda: self.zoom_to(self.zoom * 1.25)).pack(side="right", padx=4)
        ttk.Button(nav, text="Zoom −", command=lambda: self.zoom_to(self.zoom / 1.25)).pack(side="right")
        ttk.Checkbutton(nav, text="Show sizes", variable=self.show_sizes,
                        command=self.draw_preview).pack(side="right", padx=10)
        sh = ttk.Frame(mid)
        sh.pack(fill="x", pady=(4, 0))
        ttk.Label(sh, text="This sheet:", foreground="#555").pack(side="left")
        for text, cmd in (("Add blank sheet", self.sheet_add), ("Duplicate", self.sheet_duplicate),
                          ("Delete", self.sheet_delete), ("◀ Move earlier", lambda: self.sheet_move(-1)),
                          ("Move later ▶", lambda: self.sheet_move(1)), ("Rotate sheet", self.sheet_rotate)):
            ttk.Button(sh, text=text, command=cmd).pack(side="left", padx=2)
        cf = ttk.Frame(mid)
        cf.pack(fill="both", expand=True, pady=(6, 0))
        self.canvas = tk.Canvas(cf, bg="#d9d9d9", highlightthickness=0, takefocus=1)
        vb = ttk.Scrollbar(cf, orient="vertical", command=self.canvas.yview)
        hb = ttk.Scrollbar(cf, orient="horizontal", command=self.canvas.xview)
        self.canvas.configure(yscrollcommand=vb.set, xscrollcommand=hb.set)
        vb.pack(side="right", fill="y")
        hb.pack(side="bottom", fill="x")
        self.canvas.pack(side="left", fill="both", expand=True)
        bar = ttk.LabelFrame(mid, text="Selected design", padding=6)
        bar.pack(fill="x", pady=(6, 0))
        self.bar_lbl = ttk.Label(bar, text="Tap a design on the sheet first", foreground="#555", width=26)
        self.bar_lbl.pack(side="left")
        mv = ttk.Frame(bar)
        mv.pack(side="left", padx=10)
        for text, dx, dy in (("▲ Up", 0, -1), ("▼ Down", 0, 1), ("◀ Left", -1, 0), ("▶ Right", 1, 0)):
            ttk.Button(mv, text=text, width=8, command=lambda a=dx, b=dy: self.nudge(a, b)).pack(side="left", padx=2)
        ttk.Label(bar, text="Step").pack(side="left", padx=(8, 2))
        self.spin(bar, "d_step", 0.5, "float", 0.1, 100, width=5).pack(side="left")
        ttk.Label(bar, text="mm").pack(side="left", padx=(2, 12))
        for text, d in (("◀ To previous sheet", -1), ("To next sheet ▶", 1), ("To a new sheet", "new")):
            ttk.Button(bar, text=text, command=lambda d=d: self.send_sheet(d)).pack(side="left", padx=2)
        ttk.Label(mid, foreground="#555",
                  text="Tap a design to select it (Ctrl+click adds more). Arrow keys move it (Shift = bigger steps). "
                       "Ctrl + scroll zooms.").pack(anchor="w", pady=(4, 0))
        self.canvas.bind("<Configure>", lambda e: self.draw_soon())
        self.canvas.bind("<ButtonPress-1>", self.drag_press)
        self.canvas.bind("<B1-Motion>", self.drag_move)
        self.canvas.bind("<ButtonRelease-1>", self.drag_release)
        for key, dx, dy in (("Left", -1, 0), ("Right", 1, 0), ("Up", 0, -1), ("Down", 0, 1)):
            self.canvas.bind("<%s>" % key, lambda e, a=dx, b=dy: self.nudge(a, b))
            self.canvas.bind("<Shift-%s>" % key, lambda e, a=dx, b=dy: self.nudge(a * 5, b * 5))
        self.apply_mode()
        self.draw_preview()

    def _design_tab(self, p, adv, mix):
        p.columnconfigure(1, weight=1)
        V = self._vis
        self.d_title = ttk.Label(p, text="Select a design (tap it on the sheet or in the list)",
                                 style="Head.TLabel", wraplength=270)
        self.d_title.grid(row=0, column=0, columnspan=3, sticky="w")
        self.d_size_lbl = ttk.Label(p, text="", foreground="#555")
        self.d_size_lbl.grid(row=1, column=0, columnspan=3, sticky="w", pady=(0, 8))
        r = 2
        l1 = ttk.Label(p, text="Put on sheet", style="Head.TLabel")
        l1.grid(row=r, column=0, sticky="w", pady=3)
        self.d_sheet_cb = ttk.Combobox(p, textvariable=self.v["d_sheet"], width=8,
                                       values=["Auto"] + [str(i) for i in range(1, 21)])
        self.d_sheet_cb.grid(row=r, column=1, sticky="w")
        l2 = ttk.Label(p, text="(Auto = app decides)", foreground="#555")
        l2.grid(row=r, column=2, sticky="w", padx=4)
        for w in (l1, self.d_sheet_cb, l2):
            V(w, mix)
        self.d_sheet_cb.bind("<<ComboboxSelected>>", lambda e: self.apply_design())
        self.d_sheet_cb.bind("<Return>", lambda e: self.apply_design())
        self.d_sheet_cb.bind("<FocusOut>", lambda e: self.apply_design())
        r += 1
        ttk.Label(p, text="Copies").grid(row=r, column=0, sticky="w", pady=3)
        cf = ttk.Frame(p)
        cf.grid(row=r, column=1, columnspan=2, sticky="w")
        ttk.Button(cf, text="−", width=3, command=lambda: self.bump("d_copies", -1)).pack(side="left")
        self.spin(cf, "d_copies", 1, "int", 0, 100000, width=6, cmd=self.apply_design).pack(side="left", padx=3)
        ttk.Button(cf, text="+", width=3, command=lambda: self.bump("d_copies", 1)).pack(side="left")
        r += 1
        ttk.Checkbutton(p, text="Auto Fill (as many copies as fit on a sheet)", variable=self.v["d_fill"],
                        onvalue="1", offvalue="0", command=self.apply_design).grid(
            row=r, column=0, columnspan=3, sticky="w")
        r += 1
        ttk.Label(p, text="Size").grid(row=r, column=0, sticky="w", pady=(8, 3))
        fc = ttk.Combobox(p, textvariable=self.v["d_fit"], values=list(FIT_MODES), width=24, state="readonly")
        fc.grid(row=r, column=1, columnspan=2, sticky="w", pady=(8, 3))
        fc.bind("<<ComboboxSelected>>", lambda e: (self.apply_design(), self.update_visibility()))
        r += 1
        fo = ttk.Label(p, text="Size %")
        fo.grid(row=r, column=0, sticky="w", pady=3)
        sf = ttk.Frame(p)
        sf.grid(row=r, column=1, columnspan=2, sticky="w")
        self.spin(sf, "d_scale", 5, "int", 1, 5000, width=6, cmd=self.apply_design).pack(side="left")
        ttk.Label(sf, text="(100 = real size)", foreground="#555").pack(side="left", padx=6)
        isorig = lambda: self.v["d_fit"].get() == FIT_NAMES["original"]
        V(fo, isorig)
        V(sf, isorig)
        r += 1
        iscust = lambda: self.v["d_fit"].get() == FIT_NAMES["custom"]
        cw_l = ttk.Label(p, text="Width")
        cw_l.grid(row=r, column=0, sticky="w", pady=3)
        cw = ttk.Frame(p)
        cw.grid(row=r, column=1, columnspan=2, sticky="w")
        self.spin(cw, "d_cw", 1, "mm", 0.1, width=8, cmd=self.apply_design).pack(side="left")
        self.d_unit1 = ttk.Label(cw, text=self.unit)
        self.d_unit1.pack(side="left", padx=4)
        V(cw_l, iscust)
        V(cw, iscust)
        r += 1
        ch_l = ttk.Label(p, text="Height")
        ch_l.grid(row=r, column=0, sticky="w", pady=3)
        chf = ttk.Frame(p)
        chf.grid(row=r, column=1, columnspan=2, sticky="w")
        self.spin(chf, "d_ch", 1, "mm", 0.1, width=8, cmd=self.apply_design).pack(side="left")
        self.d_unit2 = ttk.Label(chf, text=self.unit)
        self.d_unit2.pack(side="left", padx=4)
        V(ch_l, iscust)
        V(chf, iscust)
        r += 1
        lk = ttk.Checkbutton(p, text="Lock aspect ratio (never stretch)", variable=self.v["d_lock"],
                             onvalue="1", offvalue="0", command=self.apply_design)
        lk.grid(row=r, column=0, columnspan=3, sticky="w")
        V(lk, iscust)
        r += 1
        ttk.Label(p, text="Turn").grid(row=r, column=0, sticky="w", pady=(8, 3))
        tf = ttk.Frame(p)
        tf.grid(row=r, column=1, columnspan=2, sticky="w", pady=(8, 3))
        for text, d in (("↺ 90°", -90), ("↻ 90°", 90), ("180°", 180)):
            ttk.Button(tf, text=text, width=7, command=lambda d=d: self.turn(d)).pack(side="left", padx=2)
        r += 1
        lab = ttk.Label(p, text="Any angle")
        lab.grid(row=r, column=0, sticky="w", pady=3)
        sp = self.spin(p, "d_angle", 1, "float", -360, 360, width=7, cmd=self.apply_design)
        sp.grid(row=r, column=1, sticky="w")
        V(lab, adv)
        V(sp, adv)
        r += 1
        ttk.Button(p, text="Crop this design...", command=self.crop_item).grid(
            row=r, column=0, columnspan=3, sticky="we", pady=(8, 2))
        r += 1
        ttk.Checkbutton(p, text="Invert colours", variable=self.v["d_inv"], onvalue="1", offvalue="0",
                        command=self.apply_design).grid(row=r, column=0, columnspan=3, sticky="w", pady=(6, 0))
        r += 1
        af = ttk.Frame(p)
        af.grid(row=r, column=0, columnspan=3, sticky="w")
        ttk.Button(af, text="Invert only an area...", command=self.pick_area).pack(side="left")
        ttk.Button(af, text="Clear area", command=self.clear_area).pack(side="left", padx=6)
        r += 1
        self.d_areas = ttk.Label(p, text="", foreground="#555")
        self.d_areas.grid(row=r, column=0, columnspan=3, sticky="w")
        r += 1
        sep = ttk.Separator(p)
        sep.grid(row=r, column=0, columnspan=3, sticky="we", pady=8)
        r += 1
        gl = ttk.Label(p, text="Keep together\n(group name)")
        gl.grid(row=r, column=0, sticky="w", pady=3)
        ge = ttk.Entry(p, textvariable=self.v["d_group"], width=10)
        ge.grid(row=r, column=1, sticky="w")
        ge.bind("<Return>", lambda e: self.apply_design())
        ge.bind("<FocusOut>", lambda e: self.apply_design())
        V(gl, mix)
        V(ge, mix)
        r += 1
        gh = ttk.Label(p, foreground="#555", wraplength=270,
                       text="Designs with the same group name always go on the same sheet.")
        gh.grid(row=r, column=0, columnspan=3, sticky="w")
        V(gh, mix)
        r += 1
        ttk.Separator(p).grid(row=r, column=0, columnspan=3, sticky="we", pady=8)
        r += 1
        self.d_copy_lbl = ttk.Label(p, text="Position on the sheet", style="Head.TLabel")
        self.d_copy_lbl.grid(row=r, column=0, columnspan=3, sticky="w")
        r += 1
        xl = ttk.Frame(p)
        xl.grid(row=r, column=0, columnspan=3, sticky="w", pady=3)
        ttk.Label(xl, text="X").pack(side="left")
        self.spin(xl, "d_x", 1, "float", 0, 5000, width=7, cmd=self.apply_position).pack(side="left", padx=(2, 10))
        ttk.Label(xl, text="Y").pack(side="left")
        self.spin(xl, "d_y", 1, "float", 0, 5000, width=7, cmd=self.apply_position).pack(side="left", padx=2)
        ttk.Label(xl, text="mm").pack(side="left", padx=4)
        r += 1
        ttk.Label(p, foreground="#555", wraplength=270,
                  text="Use the Up / Down / Left / Right and sheet buttons under the sheet picture.").grid(
            row=r, column=0, columnspan=3, sticky="w")
        r += 1
        ttk.Button(p, text="Back to automatic position", command=self.reset_position).grid(
            row=r, column=0, columnspan=3, sticky="we", pady=(6, 2))
        r += 1
        lf = ttk.Frame(p)
        lf.grid(row=r, column=0, columnspan=3, sticky="we", pady=2)
        ttk.Button(lf, text="Bring to front", command=lambda: self.layer(1)).pack(side="left", padx=2)
        ttk.Button(lf, text="Send to back", command=lambda: self.layer(-1)).pack(side="left", padx=2)
        r += 1
        sep2 = ttk.Separator(p)
        sep2.grid(row=r, column=0, columnspan=3, sticky="we", pady=8)
        r += 1
        h = ttk.Label(p, text="All designs", style="Head.TLabel")
        h.grid(row=r, column=0, columnspan=3, sticky="w")
        r += 1
        al = ttk.Frame(p)
        al.grid(row=r, column=0, columnspan=3, sticky="w")
        ttk.Button(al, text="Invert all", command=lambda: self.all_invert(True)).pack(side="left", padx=2)
        ttk.Button(al, text="Normal colours", command=lambda: self.all_invert(False)).pack(side="left", padx=2)
        r += 1
        al2 = ttk.Frame(p)
        al2.grid(row=r, column=0, columnspan=3, sticky="w", pady=(4, 0))
        ttk.Button(al2, text="Same size % for all", command=self.all_scale).pack(side="left", padx=2)
        ttk.Button(al2, text="Reset all positions", command=self.reset_arrangement).pack(side="left", padx=2)
        for w in (sep2, h, al, al2):
            V(w, mix)

    def _page_tab(self, p, adv, mix):
        p.columnconfigure(1, weight=1)
        V = self._vis
        r = 0
        self.unit_lbls = []

        def head(text, pred=None):
            nonlocal r
            h = ttk.Label(p, text=text, style="Head.TLabel")
            h.grid(row=r, column=0, columnspan=3, sticky="w", pady=(8, 2))
            if pred:
                V(h, pred)
            r += 1

        def num(text, key, step, kind="int", lo=0, hi=100000, pred=None, unit=False):
            nonlocal r
            lab = ttk.Label(p, text=text)
            lab.grid(row=r, column=0, sticky="w", pady=3)
            sp = self.spin(p, key, step, kind, lo, hi)
            sp.grid(row=r, column=1, sticky="w")
            ws = [lab, sp]
            if unit:
                ul = ttk.Label(p, text=self.unit)
                ul.grid(row=r, column=2, sticky="w", padx=4)
                self.unit_lbls.append(ul)
                ws.append(ul)
            if pred:
                for w in ws:
                    V(w, pred)
            r += 1

        head("Paper")
        num("Width", "paper_w", 1, "mm", 1, unit=True)
        num("Height", "paper_h", 1, "mm", 1, unit=True)
        head("Spacing")
        num("Page margin", "margin", 1, "mm", unit=True)
        num("Gap sideways", "gap_x", 1, "mm", unit=True)
        num("Gap up / down", "gap_y", 1, "mm", unit=True)
        head("Arrangement", mix)
        isauto = lambda: self.mode.get() == "mix" and self.v["layout"].get() == LAYOUTS[0]
        ispps = lambda: self.mode.get() == "mix" and self.v["layout"].get() == LAYOUTS[1]
        isgrid = lambda: self.mode.get() == "mix" and self.v["layout"].get() == LAYOUTS[2]
        l = ttk.Label(p, text="Layout")
        l.grid(row=r, column=0, sticky="w", pady=3)
        lc = ttk.Combobox(p, textvariable=self.v["layout"], values=list(LAYOUTS), width=22, state="readonly")
        lc.grid(row=r, column=1, columnspan=2, sticky="w")
        lc.bind("<<ComboboxSelected>>", lambda e: (self.update_visibility(), self.schedule()))
        V(l, mix)
        V(lc, mix)
        r += 1
        l = ttk.Label(p, text="Pages per sheet")
        l.grid(row=r, column=0, sticky="w", pady=3)
        nc = ttk.Combobox(p, textvariable=self.v["nup"], values=["1", "2", "4", "6", "9", "16"], width=8)
        nc.grid(row=r, column=1, sticky="w")
        hh = ttk.Label(p, foreground="#555", wraplength=270,
                       text="Pick a number or type any number (like 8 or 12). Every design is scaled to "
                            "fit its part of the sheet. Size % and Put on sheet are ignored.")
        hh.grid(row=r + 1, column=0, columnspan=3, sticky="w")
        for w in (l, nc, hh):
            V(w, ispps)
        r += 2
        for text, key in (("Rows", "grid_rows"), ("Columns", "grid_cols"), ("Designs per sheet (0 = all cells)", "grid_n")):
            l = ttk.Label(p, text=text)
            l.grid(row=r, column=0, sticky="w", pady=3)
            sp = self.spin(p, key, 1, "int", 0 if key == "grid_n" else 1, 100, width=6)
            sp.grid(row=r, column=1, sticky="w")
            V(l, isgrid)
            V(sp, isgrid)
            r += 1
        gc = ttk.Checkbutton(p, text="Scale designs to fit their cells", variable=self.v["grid_fit"],
                             onvalue="1", offvalue="0")
        gc.grid(row=r, column=0, columnspan=3, sticky="w")
        V(gc, isgrid)
        r += 1
        l = ttk.Label(p, text="Order")
        l.grid(row=r, column=0, sticky="w", pady=3)
        oc = ttk.Combobox(p, textvariable=self.v["arrange"], values=list(ARRANGE_MODES), width=22, state="readonly")
        oc.grid(row=r, column=1, columnspan=2, sticky="w")
        V(l, isauto)
        V(oc, isauto)
        r += 1
        ttk.Label(p, text="Turn to fit").grid(row=r, column=0, sticky="w", pady=3)
        rf = ttk.Frame(p)
        rf.grid(row=r, column=1, columnspan=2, sticky="w")
        ttk.Combobox(rf, textvariable=self.v["rotation"], values=["0", "90", "180", "270", "auto"],
                     width=6, state="readonly").pack(side="left")
        ttk.Label(rf, text="auto = best fit", foreground="#555").pack(side="left", padx=6)
        r += 1
        ttk.Checkbutton(p, text="Centre on paper", variable=self.v["center"], onvalue="1",
                        offvalue="0").grid(row=r, column=0, columnspan=3, sticky="w", pady=2)
        r += 1
        head("Marks")
        ttk.Checkbutton(p, text="Crop marks", variable=self.v["crop"], onvalue="1",
                        offvalue="0").grid(row=r, column=0, columnspan=3, sticky="w", pady=2)
        r += 1
        ttk.Checkbutton(p, text="Border around each design", variable=self.v["border"], onvalue="1",
                        offvalue="0").grid(row=r, column=0, columnspan=3, sticky="w", pady=2)
        r += 1
        head("More settings", adv)
        num("Border thickness", "border_w", 0.1, "mm", pred=adv, unit=True)
        num("Crop mark length", "mark_len", 1, "mm", pred=adv, unit=True)
        num("Crop mark distance", "mark_off", 0.5, "mm", pred=adv, unit=True)
        num("Image DPI", "image_dpi", 10, "int", 1, 2400, pred=adv)
        num("Invert / angle quality (DPI)", "invert_dpi", 50, "int", 72, 1200, pred=adv)
        num("Designs per row (0 = auto)", "limit", 1, "int", 0, 1000,
            pred=lambda: self.adv.get() and self.mode.get() == "mix")
        lab = ttk.Label(p, text="Units")
        lab.grid(row=r, column=0, sticky="w", pady=3)
        cb = ttk.Combobox(p, textvariable=self.v["unit"], values=list(UNITS), width=8, state="readonly")
        cb.grid(row=r, column=1, sticky="w")
        cb.bind("<<ComboboxSelected>>", lambda e: self.change_unit())
        V(lab, adv)
        V(cb, adv)
        r += 1
        lab = ttk.Label(p, text="Pages to add (all / 1,3-5)")
        lab.grid(row=r, column=0, sticky="w", pady=3)
        en = ttk.Entry(p, textvariable=self.v["pages"], width=10)
        en.grid(row=r, column=1, sticky="w")
        V(lab, adv)
        V(en, adv)

    # ---------- modes ----------
    def apply_mode(self):
        repeat = self.mode.get() == "repeat"
        if repeat:
            self.left.pack_forget()
            self.nb.tab(self.sf_design, text="Design")
            if len(self.items) > 1:
                self.status.config(text="One design repeated uses the first design in your list. "
                                        "Switch back to 'Many designs' to see them all.", foreground="#555")
        else:
            self.left.pack(side="left", fill="y", padx=(8, 4), pady=(0, 6), before=self.nb)
            self.nb.tab(self.sf_design, text="Selected design")
        if repeat and self.items and self.sel_id != self.items[0]["id"]:
            self.select_item(self.items[0]["id"])
        self.update_visibility()
        self.schedule()

    # ---------- units / paper ----------
    def f(self, name):
        return float(self.v[name].get().replace(",", "."))

    def mm(self, name):
        return self.f(name) * UNITS[self.unit]

    def fmt(self, mm_value):
        s = ("%." + str(DECIMALS[self.unit]) + "f") % (mm_value / UNITS[self.unit])
        return s.rstrip("0").rstrip(".") if "." in s else s

    def change_unit(self):
        new, old = self.v["unit"].get(), self.unit
        if new == old:
            return
        self._muting = True
        for name in ("paper_w", "paper_h", "margin", "gap_x", "gap_y", "mark_len", "mark_off", "border_w"):
            try:
                val_mm = float(self.v[name].get().replace(",", ".")) * UNITS[old]
            except ValueError:
                continue
            self.v[name].set(clean_number(val_mm / UNITS[new]))
        self.unit = new
        for ul in self.unit_lbls + [self.d_unit1, self.d_unit2]:
            ul.config(text=new)
        for sp, step_mm in self.mm_spins:
            sp.configure(increment=step_mm / UNITS[new])
        self._muting = False
        self.load_props(self.cur())
        self.schedule()

    def apply_preset(self):
        size = PAPER_SIZES.get(self.v["preset"].get())
        if not size:
            return
        w, h = size
        if self.v["orient"].get() == "Landscape":
            w, h = h, w
        self._muting = True
        self.v["paper_w"].set(self.fmt(w))
        self.v["paper_h"].set(self.fmt(h))
        self._muting = False
        self.schedule()

    def apply_orientation(self):
        try:
            w, h = self.f("paper_w"), self.f("paper_h")
        except ValueError:
            return
        lo, hi = min(w, h), max(w, h)
        self._muting = True
        if self.v["orient"].get() == "Landscape":
            self.v["paper_w"].set(clean_number(hi))
            self.v["paper_h"].set(clean_number(lo))
        else:
            self.v["paper_w"].set(clean_number(lo))
            self.v["paper_h"].set(clean_number(hi))
        self._muting = False
        self.schedule()

    def image_dpi(self):
        try:
            return max(float(self.v["image_dpi"].get().replace(",", ".")), 1.0)
        except ValueError:
            return 300.0

    def _invert_dpi(self):
        try:
            return min(max(float(self.v["invert_dpi"].get().replace(",", ".")), 72.0), 1200.0)
        except ValueError:
            return 300.0

    def _nup(self):
        txt = self.v["nup"].get().strip()
        try:
            n = int(float(txt))
        except ValueError:
            raise ValueError("Pages per sheet must be a number, for example 4, 8 or 12")
        if n < 1 or n > 100:
            raise ValueError("Pages per sheet must be between 1 and 100")
        return n

    def settings(self):
        s = {
            "paper_w": self.mm("paper_w"), "paper_h": self.mm("paper_h"),
            "margin": self.mm("margin"),
            "gap_x": self.mm("gap_x"), "gap_y": self.mm("gap_y"),
            "rotation": "auto" if self.v["rotation"].get() == "auto" else int(self.v["rotation"].get()),
            "center": self.v["center"].get() == "1",
            "crop_marks": self.v["crop"].get() == "1",
            "mark_len": self.mm("mark_len"), "mark_off": self.mm("mark_off"),
            "border": self.v["border"].get() == "1", "border_w": self.mm("border_w"),
            "arrange": ARRANGE_MODES.get(self.v["arrange"].get(), "best"),
            "limit": max(int(float(self.v["limit"].get() or 0)), 0),
            "invert_dpi": self._invert_dpi(), "image_dpi": self.image_dpi(),
            "nup": 0, "grid": None, "grid_fit": self.v["grid_fit"].get() == "1",
            "min_sheets": self.min_sheets, "sheet_rot": dict(self.sheet_rot),
        }
        if self.mode.get() == "mix":
            layout = self.v["layout"].get()
            if layout == LAYOUTS[1]:
                s["nup"] = self._nup()
            elif layout == LAYOUTS[2]:
                try:
                    rows = max(int(float(self.v["grid_rows"].get() or 1)), 1)
                    cols = max(int(float(self.v["grid_cols"].get() or 1)), 1)
                    n = int(float(self.v["grid_n"].get() or 0))
                except ValueError:
                    raise ValueError("Rows, columns and designs per sheet must be numbers")
                n = rows * cols if n <= 0 else min(n, rows * cols)
                s["grid"] = (cols, rows, n)
        else:
            s["arrange"] = "best"
            s["limit"] = 0
        if s["paper_w"] <= 0 or s["paper_h"] <= 0:
            raise ValueError("Paper size must be above zero")
        if min(s["margin"], s["gap_x"], s["gap_y"]) < 0:
            raise ValueError("Margin and gaps cannot be negative")
        return s

    # ---------- building the sheets (in the background) ----------
    def schedule(self):
        if self._muting:
            return
        if self._after:
            self.after_cancel(self._after)
        self._after = self.after(300, self.rebuild)

    def active_items(self):
        return self.items[:1] if self.mode.get() == "repeat" else self.items

    def rebuild(self):
        if self._after:
            self.after_cancel(self._after)
        self._after = None
        if self.busy:
            self.pending = True
            return
        try:
            s = self.settings()
        except Exception as e:
            self.status.config(text="Problem: %s" % e, foreground="#b00020")
            return
        s["manual"] = dict(self.manual)
        self.last_paper = (s["paper_w"], s["paper_h"])
        self.last_margin = s["margin"]
        items = [dict(it) for it in self.active_items()]
        if not items:
            self.out = None
            self.preview_pil = None
            self.last_placements = []
            self.status.config(text="Click '+ Add designs' to start", foreground="#555")
            self.draw_preview()
            return
        self.busy = True
        self.status.config(text="Working...", foreground="#555")
        side = int(min(1600 * max(self.zoom, 1.0), 4800))
        threading.Thread(target=self._job, args=(s, items, self.image_dpi(), self.preview_index, side),
                         daemon=True).start()

    def _job(self, s, items, dpi, idx, side):
        try:
            with FITZ_LOCK:
                for it in items:
                    it["doc"] = get_doc(it["path"], dpi)
                    it["w"], it["h"] = design_size_mm(it["doc"], it["page"])
                for it in items:
                    if it.get("fill"):
                        it["copies"] = fill_count(it, s)
                out, info = compose_mix(items, s)
                idx = max(0, min(idx, len(out) - 1))
                img = render_preview(out, idx, side)
            self.q.put(lambda: self._done(out, info, idx, img, items, side, None))
        except Exception as e:
            err = str(e)
            self.q.put(lambda: self._done(None, None, idx, None, None, side, err))

    def _done(self, out, info, idx, img, items, side, err):
        self.busy = False
        if err:
            self.out = None
            self.preview_pil = None
            self.last_placements = []
            self.status.config(text="Problem: %s" % err, foreground="#b00020")
        else:
            self.out, self.preview_index, self.preview_pil, self.preview_side = out, idx, img, side
            self.last_placements = info.get("placements", [])
            by_id = {it["id"]: it for it in items}
            for it in self.items:
                got = by_id.get(it["id"])
                if got:
                    it["doc"], it["w"], it["h"] = got["doc"], got["w"], got["h"]
                    if it.get("fill"):
                        it["copies"] = got["copies"]
            self.refresh_rows()
            txt = "%d sheet(s)  |  %d designs placed" % (info["sheets"], info["placed"])
            if info["shrunk"]:
                txt += "  |  some designs were too big and were shrunk to fit"
            self.status.config(text=txt, foreground="#555")
            cur = self.cur()
            if cur:
                self.load_props(cur)
                pl = self._pl_for(self.sel_key) if self.sel_key else None
                if pl:
                    self.status.config(text=txt + "  |  selected design is on sheet %d" % (self._eff(pl)[0] + 1))
        self.draw_preview()
        if self.pending:
            self.pending = False
            self.rebuild()

    # ---------- sheet picture ----------
    def nav(self, step):
        if self.out is not None:
            self.show_sheet((self.preview_index + step) % len(self.out))

    def show_sheet(self, idx):
        if self.out is None or self.busy:
            return
        idx = max(0, min(idx, len(self.out) - 1))
        self.preview_index = idx
        out = self.out
        side = int(min(1600 * max(self.zoom, 1.0), 4800))

        def work():
            with FITZ_LOCK:
                img = render_preview(out, idx, side)
            self.q.put(lambda: self._preview_done(out, idx, img, side))
        threading.Thread(target=work, daemon=True).start()
        self.draw_selection()

    def _preview_done(self, out, idx, img, side):
        if out is self.out and idx == self.preview_index:
            self.preview_pil, self.preview_side = img, side
            self.draw_preview()

    def zoom_to(self, z):
        self.zoom = min(max(z, 1.0), 4.0)
        want = int(min(1600 * max(self.zoom, 1.0), 4800))
        if self.out is not None and want > self.preview_side * 1.2:
            self.show_sheet(self.preview_index)  # sharper picture for the new zoom
        self.draw_preview()

    def draw_soon(self):
        if self._draw_after:
            self.after_cancel(self._draw_after)
        self._draw_after = self.after(80, self.draw_preview)

    def _sheet_turned(self):
        return bool(self.sheet_rot.get(self.preview_index, 0) % 360)

    def draw_preview(self):
        self._draw_after = None
        c = self.canvas
        c.delete("all")
        self._view = None
        cw, ch = max(c.winfo_width(), 60), max(c.winfo_height(), 60)
        if self.out is None or self.preview_pil is None:
            self.page_lbl.config(text="Sheet - / -")
            c.configure(scrollregion=(0, 0, cw, ch))
            c.create_text(cw // 2, ch // 2, text="Add designs to see the sheet here",
                          fill="#666", font=("Segoe UI", 14))
            return
        from PIL import ImageTk
        img = self.preview_pil
        scale = min((cw - 30) / img.width, (ch - 30) / img.height) * self.zoom
        nw, nh = max(int(img.width * scale), 10), max(int(img.height * scale), 10)
        if self._photo_src is not img or self._photo_size != (nw, nh):
            self._photo = ImageTk.PhotoImage(img.resize((nw, nh), Image.LANCZOS))
            self._photo_src, self._photo_size = img, (nw, nh)
        x, y = max((cw - nw) // 2, 15), max((ch - nh) // 2, 15)
        c.configure(scrollregion=(0, 0, max(cw, nw + 30), max(ch, nh + 30)))
        c.create_rectangle(x + 4, y + 4, x + nw + 4, y + nh + 4, fill="#b5b5b5", outline="")
        c.create_image(x, y, anchor="nw", image=self._photo)
        c.create_rectangle(x, y, x + nw, y + nh, outline="#888")
        self._view = (x, y, nw, nh)
        turned = self._sheet_turned()
        self.page_lbl.config(text="Sheet %d of %d%s" % (self.preview_index + 1, len(self.out),
                                                       "  (turned)" if turned else ""))
        if not turned:
            self.draw_overlay()
            self.draw_selection()

    def draw_overlay(self):
        """Margin guide and the size of every design."""
        c = self.canvas
        c.delete("ov")
        if not self._view:
            return
        vx, vy, vw, vh = self._view
        sx, sy = vw / self.last_paper[0], vh / self.last_paper[1]
        m = self.last_margin
        if m > 0:
            c.create_rectangle(vx + m * sx, vy + m * sy, vx + vw - m * sx, vy + vh - m * sy,
                               outline="#9aa0a6", dash=(3, 4), tags="ov")
        if not self.show_sizes.get():
            return
        for pl in self.last_placements:
            sheet, x, y = self._eff(pl)
            if sheet != self.preview_index or pl["w"] * sx < 70:
                continue
            c.create_text(vx + (x + pl["w"] / 2.0) * sx, vy + (y + pl["h"]) * sy - 8,
                          text="%s x %s %s" % (self.fmt(pl["w"]), self.fmt(pl["h"]), self.unit),
                          fill="#0b57d0", font=("Segoe UI", 8), tags="ov")

    def _eff(self, pl):
        m = self.manual.get(pl["key"])
        return m if m else (pl["sheet"], pl["x"], pl["y"])

    def _pl_for(self, key):
        for p in self.last_placements:
            if p["key"] == key:
                return p
        return None

    def draw_selection(self):
        c = self.canvas
        c.delete("sel")
        if not self._view or not self.sel_keys or self._sheet_turned():
            return
        vx, vy, vw, vh = self._view
        sx, sy = vw / self.last_paper[0], vh / self.last_paper[1]
        for pl in self.last_placements:
            if pl["key"] not in self.sel_keys:
                continue
            sheet, x, y = self._eff(pl)
            if sheet != self.preview_index:
                continue
            main = pl["key"] == self.sel_key
            c.create_rectangle(vx + x * sx, vy + y * sy, vx + (x + pl["w"]) * sx, vy + (y + pl["h"]) * sy,
                               outline="#1a73e8" if main else "#8ab4f8", width=3 if main else 2,
                               dash=() if main else (4, 3), tags="sel")

    # ---------- the list of designs ----------
    def item_by_id(self, i):
        for it in self.items:
            if it["id"] == i:
                return it
        return None

    def cur(self):
        return self.item_by_id(self.sel_id) if self.sel_id is not None else None

    def sel_items(self):
        return [it for it in self.items if it["id"] in self.sel_ids]

    def place_text(self, it):
        parts = []
        if it.get("sheet"):
            parts.append(str(it["sheet"]))
        if (it.get("group") or "").strip():
            parts.append("[%s]" % it["group"].strip())
        return " ".join(parts) or "Auto"

    def refresh_rows(self):
        self.tree.delete(*self.tree.get_children())
        for it in self.items:
            kw = {"image": it["photo"]} if it.get("photo") is not None else {}
            self.tree.insert("", "end", iid=str(it["id"]), text="  " + it["name"],
                             values=(it["copies"], self.place_text(it)), **kw)
        keep = [str(i) for i in self.sel_ids if self.tree.exists(str(i))]
        if keep:
            self.tree.selection_set(keep)

    def _make_photo(self, pil):
        from PIL import ImageTk
        t = pil.copy()
        t.thumbnail((52, 52))
        return ImageTk.PhotoImage(t)

    def _keys_of(self, ids):
        return {p["key"] for p in self.last_placements if p["key"][0] in ids}

    def select_item(self, item_id, key=None):
        """Select one design (or just one copy of it when key is given)."""
        self.sel_ids = {item_id} if item_id is not None else set()
        self.sel_id = item_id
        self.sel_key = key or ((item_id, 0) if item_id is not None else None)
        self.sel_keys = {key} if key else (self._keys_of(self.sel_ids) or ({self.sel_key} if self.sel_key else set()))
        if item_id is not None and self.tree.exists(str(item_id)):
            self.tree.selection_set(str(item_id))
            self.tree.see(str(item_id))
        self.load_props(self.cur())
        if item_id is not None:
            self.nb.select(self.sf_design)
        self.draw_selection()

    def on_select(self, _e=None):
        ids = {int(i) for i in self.tree.selection()}
        if ids == self.sel_ids:
            return
        self.sel_ids = ids
        focus = self.tree.focus()
        if focus and int(focus) in ids:
            self.sel_id = int(focus)
        else:
            self.sel_id = next((it["id"] for it in self.items if it["id"] in ids), None)
        self.sel_key = (self.sel_id, 0) if self.sel_id is not None else None
        self.sel_keys = self._keys_of(ids)
        self.load_props(self.cur())
        if self.sel_id is not None:
            self.nb.select(self.sf_design)
        pl = self._pl_for(self.sel_key) if self.sel_key else None
        if pl is not None:
            sheet = self._eff(pl)[0]
            if sheet != self.preview_index:
                self.show_sheet(sheet)
        self.draw_selection()

    def select_all(self):
        ids = [str(it["id"]) for it in self.items]
        if ids:
            self.tree.selection_set(ids)

    def load_props(self, it):
        self._loading = True
        try:
            if it is None:
                self.d_title.config(text="Select a design (tap it on the sheet or in the list)")
                self.d_size_lbl.config(text="")
                self.d_areas.config(text="")
                self.d_copy_lbl.config(text="Position on the sheet")
                self.bar_lbl.config(text="Tap a design on the sheet first", foreground="#555")
                return
            many = len(self.sel_ids) > 1
            self.d_title.config(text=("%d designs selected (changes apply to all)" % len(self.sel_ids)) if many else it["name"])
            self.v["d_copies"].set(str(it["copies"]))
            self.v["d_fill"].set("1" if it.get("fill") else "0")
            self.v["d_scale"].set("%g" % round(it["scale"] * 100, 3))
            self.v["d_angle"].set("%g" % round(float(it.get("angle", 0) or 0), 2))
            self.v["d_inv"].set("1" if it.get("inv_full") else "0")
            self.v["d_sheet"].set(str(it["sheet"]) if it.get("sheet") else "Auto")
            self.v["d_group"].set(it.get("group", "") or "")
            self.v["d_fit"].set(FIT_NAMES.get(it.get("fit") or "original", FIT_NAMES["original"]))
            self.v["d_lock"].set("1" if it.get("lock", True) else "0")
            bw, bh = _dims(it["w"], it["h"], it.get("crop"), it.get("angle", 0))
            cw = it.get("cw") or bw * it["scale"]
            ch = it.get("ch") or bh * it["scale"]
            self.v["d_cw"].set(self.fmt(cw))
            self.v["d_ch"].set(self.fmt(ch))
            n = len(it.get("regions") or [])
            self.d_areas.config(text="Inverted areas: %d" % n if n else "")
            self._update_size_lbl(it)
            self._update_copy_label()
        finally:
            self._loading = False
        self.update_visibility()

    def _update_size_lbl(self, it):
        try:
            s = self.settings()
            uw, uh = s["paper_w"] - 2 * s["margin"], s["paper_h"] - 2 * s["margin"]
            w, h = _dims(it["w"], it["h"], it.get("crop"), it.get("angle", 0))
            w, h, _ = fit_dims(it, w, h, uw, uh, s["rotation"])
            self.d_size_lbl.config(text="Size on sheet: %s x %s %s" % (self.fmt(w), self.fmt(h), self.unit))
        except Exception:
            pass

    def _update_copy_label(self):
        it = self.cur()
        if it and self.sel_key:
            self.d_copy_lbl.config(text="Position of copy %d of %d" % (self.sel_key[1] + 1, it["copies"]))
            pl = self._pl_for(self.sel_key)
            where = "  |  sheet %d" % (self._eff(pl)[0] + 1) if pl else ""
            more = "  (+%d more)" % (len(self.sel_keys) - 1) if len(self.sel_keys) > 1 else ""
            self.bar_lbl.config(text="Copy %d of %d%s%s" % (self.sel_key[1] + 1, it["copies"], where, more),
                                foreground="#1a73e8")
            if pl:
                _, x, y = self._eff(pl)
                was = self._loading
                self._loading = True
                self.v["d_x"].set("%.1f" % x)
                self.v["d_y"].set("%.1f" % y)
                self._loading = was
        else:
            self.bar_lbl.config(text="Tap a design on the sheet first", foreground="#555")

    # ---------- changing the selected design(s) ----------
    def bump(self, key, delta):
        try:
            v = int(float(self.v[key].get() or 0))
        except ValueError:
            v = 0
        self.v[key].set(str(max(v + delta, 0)))
        self.v["d_fill"].set("0")
        self.apply_design()

    def apply_design(self, *_):
        if self._loading:
            return
        it = self.cur()
        if it is None:
            return
        try:
            copies = max(int(float(self.v["d_copies"].get() or 0)), 0)
            scale = float(self.v["d_scale"].get().replace(",", ".") or 100) / 100.0
            angle = float(self.v["d_angle"].get().replace(",", ".") or 0) % 360
            if scale <= 0:
                raise ValueError
            cw = float(self.v["d_cw"].get().replace(",", ".") or 0) * UNITS[self.unit]
            ch = float(self.v["d_ch"].get().replace(",", ".") or 0) * UNITS[self.unit]
        except ValueError:
            self.status.config(text="Problem: Copies, Size, Angle, Width and Height must be numbers.",
                               foreground="#b00020")
            return
        sh = self.v["d_sheet"].get().strip()
        try:
            sheet = None if sh.lower() in ("", "auto") else max(int(float(sh)), 1)
        except ValueError:
            sheet = None
        lock = self.v["d_lock"].get() == "1"
        fit = FIT_MODES.get(self.v["d_fit"].get(), "original")
        if fit == "custom":
            bw, bh = _dims(it["w"], it["h"], it.get("crop"), it.get("angle", 0))
            old_cw, old_ch = it.get("cw") or bw * it["scale"], it.get("ch") or bh * it["scale"]
            if lock and bw > 0 and bh > 0:
                if abs(cw - old_cw) > 1e-6:
                    ch = cw * bh / bw
                elif abs(ch - old_ch) > 1e-6:
                    cw = ch * bw / bh
            if cw <= 0 or ch <= 0:
                cw, ch = old_cw, old_ch
        new = {"copies": copies, "scale": round(scale, 6), "angle": round(angle, 4), "sheet": sheet,
               "group": self.v["d_group"].get().strip(), "inv_full": self.v["d_inv"].get() == "1",
               "fit": fit, "cw": round(cw, 4) if fit == "custom" else it.get("cw"),
               "ch": round(ch, 4) if fit == "custom" else it.get("ch"),
               "lock": lock, "fill": self.v["d_fill"].get() == "1"}
        old = {"copies": it["copies"], "scale": round(it["scale"], 6),
               "angle": round(float(it.get("angle", 0) or 0) % 360, 4), "sheet": it.get("sheet"),
               "group": (it.get("group") or "").strip(), "inv_full": bool(it.get("inv_full")),
               "fit": it.get("fit") or "original", "cw": it.get("cw"), "ch": it.get("ch"),
               "lock": it.get("lock", True), "fill": bool(it.get("fill"))}
        changed = {k for k in new if new[k] != old[k]}
        if not changed:
            return
        targets = self.sel_items() or [it]
        for t in targets:
            for k in changed:
                t[k] = new[k]
            if {"sheet", "group"} & changed:
                for key in [k for k in self.manual if k[0] == t["id"]]:
                    del self.manual[key]
            if "copies" in changed and "fill" not in changed:
                t["fill"] = False
        self.refresh_rows()
        self.load_props(self.cur())
        self.schedule()

    def turn(self, delta):
        targets = self.sel_items()
        if not targets:
            messagebox.showinfo("Turn", "Select a design first.")
            return
        for it in targets:
            it["angle"] = (float(it.get("angle", 0) or 0) + delta) % 360
        self.load_props(self.cur())
        self.schedule()

    def layer(self, d):
        targets = self.sel_items()
        if not targets:
            return
        layers = [it.get("layer", 0) for it in self.items]
        for it in targets:
            it["layer"] = (max(layers) + 1) if d > 0 else (min(layers) - 1)
        self.status.config(text="Moved to the front" if d > 0 else "Moved to the back", foreground="#555")
        self.schedule()

    def all_invert(self, on):
        for it in self.items:
            it["inv_full"] = on
        self.load_props(self.cur())
        self.schedule()

    def all_scale(self):
        try:
            scale = float(self.v["d_scale"].get().replace(",", ".")) / 100.0
            if scale <= 0:
                raise ValueError
        except ValueError:
            messagebox.showerror("Size %", "Size % must be a number above 0.")
            return
        for it in self.items:
            it["scale"] = scale
            it["fit"] = "original"
        self.manual = {}
        self.load_props(self.cur())
        self.schedule()

    def move_up(self):
        self._move(-1)

    def move_down(self):
        self._move(1)

    def _move(self, d):
        it = self.cur()
        if it is None:
            return
        i = self.items.index(it)
        j = i + d
        if 0 <= j < len(self.items):
            self.items[i], self.items[j] = self.items[j], self.items[i]
            self.refresh_rows()
            self.schedule()

    def _tree_press(self, e):
        self._tpress = (e.y, self.tree.identify_row(e.y))

    def _tree_release(self, e):
        press, self._tpress = self._tpress, None
        if not press or not press[1] or abs(e.y - press[0]) < 8:
            return
        target = self.tree.identify_row(e.y)
        if not target or target == press[1]:
            return
        src, dst = self.item_by_id(int(press[1])), self.item_by_id(int(target))
        if src is None or dst is None:
            return
        self.items.remove(src)
        self.items.insert(self.items.index(dst) + (1 if e.y > press[0] else 0), src)
        self.refresh_rows()
        self.schedule()

    def duplicate_item(self):
        targets = self.sel_items()
        if not targets:
            return
        layers = [it.get("layer", 0) for it in self.items]
        new_ids = []
        for it in targets:
            new = dict(it)
            new.update(id=self._next_id, name=it["name"] + " (copy)", regions=list(it.get("regions") or []),
                       layer=max(layers) + 1)
            new_ids.append(new["id"])
            self._next_id += 1
            self.items.insert(self.items.index(it) + 1, new)
        self.sel_ids = set()
        self.refresh_rows()
        self.tree.selection_set([str(i) for i in new_ids])
        self.schedule()

    def _drop_caches(self):
        _DOC_CACHE.clear()
        _INV_CACHE.clear()
        _CROP_CACHE.clear()

    def remove_item(self):
        targets = self.sel_items()
        if not targets:
            return
        first = self.items.index(targets[0])
        ids = {t["id"] for t in targets}
        self.items = [it for it in self.items if it["id"] not in ids]
        for k in [k for k in self.manual if k[0] in ids]:
            del self.manual[k]
        self.sel_ids, self.sel_id, self.sel_key, self.sel_keys = set(), None, None, set()
        self._drop_caches()
        self.refresh_rows()
        if self.items:
            self.select_item(self.items[min(first, len(self.items) - 1)]["id"])
        else:
            self.load_props(None)
        self.schedule()

    def clear_items(self):
        if self.items and not messagebox.askyesno("Remove all", "Remove all designs from the list?"):
            return
        self.items = []
        self.manual = {}
        self.min_sheets = 0
        self.sheet_rot = {}
        self.sel_ids, self.sel_id, self.sel_key, self.sel_keys = set(), None, None, set()
        self._drop_caches()
        self.refresh_rows()
        self.load_props(None)
        self.schedule()

    # ---------- adding files ----------
    def add_files(self):
        paths = filedialog.askopenfilenames(
            title="Add PDFs or images",
            filetypes=[("PDF or image", "*.pdf *.png *.jpg *.jpeg *.bmp *.tif *.tiff *.gif *.webp"),
                       ("PDF files", "*.pdf"), ("Images", "*.png *.jpg *.jpeg *.bmp *.tif *.tiff *.gif *.webp")])
        if not paths:
            return
        self.status.config(text="Loading files...", foreground="#555")
        pages_text, dpi = self.v["pages"].get(), self.image_dpi()
        repeat = self.mode.get() == "repeat"

        def work():
            new, errors = [], []
            with FITZ_LOCK:
                for path in paths:
                    if repeat and new:
                        break
                    try:
                        doc = get_doc(path, dpi)
                        base = os.path.basename(path)
                        pages = [0] if is_image(path) else parse_pages(pages_text, len(doc))
                        if repeat:
                            pages = pages[:1]
                        for pi in pages:
                            name = base if len(doc) == 1 else "%s  (page %d)" % (base, pi + 1)
                            w, h = design_size_mm(doc, pi)
                            thumb = render_preview(doc, pi, 120)
                            new.append({"name": name, "path": path, "page": pi, "doc": doc,
                                        "copies": 1, "scale": 1.0, "w": w, "h": h,
                                        "inv_full": False, "regions": [], "angle": 0.0, "crop": None,
                                        "sheet": None, "group": "", "fit": "original", "cw": None,
                                        "ch": None, "lock": True, "fill": False, "layer": 0,
                                        "thumb": thumb})
                    except Exception as e:
                        errors.append("%s\n%s" % (path, e))
            self.q.put(lambda: self._added(new, errors, repeat))
        threading.Thread(target=work, daemon=True).start()

    def _added(self, new, errors, repeat):
        if repeat and new:  # one design repeated: the new file replaces the old one
            self.items = []
            self.manual = {}
            self.sel_ids, self.sel_id, self.sel_key, self.sel_keys = set(), None, None, set()
            self._drop_caches()
        was_empty = not self.items
        top = max([it.get("layer", 0) for it in self.items] + [0])
        for it in new:
            it["id"] = self._next_id
            self._next_id += 1
            it["layer"] = top
            it["photo"] = self._make_photo(it.pop("thumb"))
            self.items.append(it)
        if new and (repeat or (was_empty and len(new) == 1)):
            new[0]["fill"] = True  # one design: fill the sheet, like before
        if errors:
            messagebox.showerror("Cannot open file", "\n\n".join(errors))
        self.refresh_rows()
        if new:
            self.select_item(new[0]["id"])
        self.schedule()

    # ---------- crop / invert area ----------
    def _render_then(self, path, page_no, crop, fn):
        dpi = self.image_dpi()
        self.status.config(text="Preparing picture...", foreground="#555")

        def work():
            try:
                with FITZ_LOCK:
                    doc = get_doc(path, dpi)
                    pno = page_no
                    if crop:
                        doc, pno = cropped_doc(doc, pno, crop), 0
                    img = render_preview(doc, pno, 1100)
                self.q.put(lambda: (self.status.config(text="Ready", foreground="#555"), fn(img)))
            except Exception as e:
                err = str(e)
                self.q.put(lambda: self.status.config(text="Problem: %s" % err, foreground="#b00020"))
        threading.Thread(target=work, daemon=True).start()

    def pick_area(self):
        it = self.cur()
        if it is None:
            messagebox.showinfo("Invert area", "Select a design first.")
            return

        def done(regions):
            it["regions"] = regions
            self.load_props(self.cur())
            self.schedule()
        self._render_then(it["path"], it["page"], it.get("crop"),
                          lambda img: AreaSelector(self, img, it.get("regions") or [],
                                                   bool(it.get("inv_full")), done))

    def clear_area(self):
        it = self.cur()
        if it is not None:
            it["regions"] = []
            self.load_props(it)
            self.schedule()

    def crop_item(self):
        it = self.cur()
        if it is None:
            messagebox.showinfo("Crop", "Select a design first.")
            return
        c = it.get("crop") or (0.0, 0.0, 1.0, 1.0)
        bw, bh = it["w"] * (c[2] - c[0]), it["h"] * (c[3] - c[1])

        def show(img):
            CropDialog(self, img, bw, bh, lambda r: self._crop_done(it, r, img))
        self._render_then(it["path"], it["page"], it.get("crop"), show)

    def _crop_done(self, it, r, img):
        c = it.get("crop") or (0.0, 0.0, 1.0, 1.0)
        cw, ch = c[2] - c[0], c[3] - c[1]
        new = dict(it)
        box = (int(r[0] * img.width), int(r[1] * img.height),
               max(int(r[2] * img.width), int(r[0] * img.width) + 1),
               max(int(r[3] * img.height), int(r[1] * img.height) + 1))
        new.update(id=self._next_id, name=it["name"] + "  [crop]", copies=1, inv_full=False,
                   regions=[], angle=0.0, sheet=None, group="", fit="original", cw=None, ch=None,
                   fill=False, scale=1.0,
                   crop=(c[0] + r[0] * cw, c[1] + r[1] * ch, c[0] + r[2] * cw, c[1] + r[3] * ch),
                   photo=self._make_photo(img.crop(box)))
        self._next_id += 1
        self.items.insert(self.items.index(it) + 1, new)
        self.sel_ids = set()
        self.refresh_rows()
        self.select_item(new["id"])
        self.status.config(text="Crop added to the list as a new design", foreground="#2e7d32")
        self.schedule()

    # ---------- moving designs on the sheet ----------
    def _to_mm(self, ex, ey):
        vx, vy, vw, vh = self._view
        cx, cy = self.canvas.canvasx(ex), self.canvas.canvasy(ey)
        return ((cx - vx) / float(vw) * self.last_paper[0],
                (cy - vy) / float(vh) * self.last_paper[1])

    def _hit(self, ex, ey):
        if self.busy or self.out is None or not self._view or self._sheet_turned():
            return None
        mx, my = self._to_mm(ex, ey)
        for pl in reversed(self.last_placements):
            sheet, x, y = self._eff(pl)
            if sheet == self.preview_index and x <= mx <= x + pl["w"] and y <= my <= y + pl["h"]:
                return pl, mx - x, my - y
        return None

    def drag_press(self, e):
        self.canvas.focus_set()
        if self._sheet_turned():
            self.status.config(text="This sheet is turned. Press 'Rotate sheet' until it is upright to move designs.",
                               foreground="#555")
        hit = self._hit(e.x, e.y)
        if not hit:
            self._drag = None
            return
        pl, dx, dy = hit
        key = pl["key"]
        extend = bool(e.state & 0x0005)  # Shift or Ctrl held
        if extend:
            if key in self.sel_keys and len(self.sel_keys) > 1:
                self.sel_keys.discard(key)
            else:
                self.sel_keys.add(key)
            self.sel_key = key if key in self.sel_keys else next(iter(self.sel_keys), None)
            self.sel_ids = {k[0] for k in self.sel_keys}
            self.sel_id = self.sel_key[0] if self.sel_key else None
            self.tree.selection_set([str(i) for i in self.sel_ids if self.tree.exists(str(i))])
            self.load_props(self.cur())
            self.draw_selection()
            self._drag = None
            return
        if key in self.sel_keys and len(self.sel_keys) > 1:
            self.sel_key = key  # keep the group selected so it can be dragged together
            self._update_copy_label()
            self.draw_selection()
        else:
            self.select_item(key[0], key)
        self._drag = {"pl": pl, "dx": dx, "dy": dy}

    def drag_move(self, e):
        if not self._drag or not self._view:
            return
        pl = self._drag["pl"]
        mx, my = self._to_mm(e.x, e.y)
        vx, vy, vw, vh = self._view
        sx, sy = vw / self.last_paper[0], vh / self.last_paper[1]
        _, px, py = self._eff(pl)
        ddx, ddy = (mx - self._drag["dx"]) - px, (my - self._drag["dy"]) - py
        self.canvas.delete("drag")
        for p in self.last_placements:
            if p["key"] in self.sel_keys:
                sheet, x, y = self._eff(p)
                if sheet == self.preview_index:
                    self.canvas.create_rectangle(vx + (x + ddx) * sx, vy + (y + ddy) * sy,
                                                 vx + (x + ddx + p["w"]) * sx, vy + (y + ddy + p["h"]) * sy,
                                                 outline="#e00000", width=2, dash=(4, 3), tags="drag")

    def drag_release(self, e):
        d, self._drag = self._drag, None
        self.canvas.delete("drag")
        if not d or not self._view:
            return
        pl = d["pl"]
        mx, my = self._to_mm(e.x, e.y)
        _, px, py = self._eff(pl)
        ddx, ddy = (mx - d["dx"]) - px, (my - d["dy"]) - py
        if abs(ddx) < 0.05 and abs(ddy) < 0.05:
            return
        self._move_keys(self.sel_keys, ddx, ddy)

    def _freeze(self):
        if not self.manual:  # first move: keep every other design exactly where it is
            for p in self.last_placements:
                self.manual[p["key"]] = (p["sheet"], p["x"], p["y"])

    def _move_keys(self, keys, ddx, ddy):
        self._freeze()
        for k in keys:
            pl = self._pl_for(k)
            if pl is None:
                continue
            sheet, x, y = self._eff(pl)
            nx = min(max(x + ddx, 0.0), max(self.last_paper[0] - pl["w"], 0.0))
            ny = min(max(y + ddy, 0.0), max(self.last_paper[1] - pl["h"], 0.0))
            self.manual[k] = (sheet, nx, ny)
        self._update_copy_label()
        self.draw_overlay()
        self.draw_selection()
        self.schedule()

    def nudge(self, dx, dy):
        if not self.sel_keys:
            self.status.config(text="Select a design on the sheet first", foreground="#555")
            return "break"
        try:
            step = float(self.v["d_step"].get().replace(",", "."))
        except ValueError:
            step = 1.0
        self._move_keys(self.sel_keys, dx * step, dy * step)
        return "break"

    def apply_position(self):
        if self._loading or not self.sel_key:
            return
        pl = self._pl_for(self.sel_key)
        if pl is None:
            return
        try:
            nx, ny = float(self.v["d_x"].get().replace(",", ".")), float(self.v["d_y"].get().replace(",", "."))
        except ValueError:
            return
        _, x, y = self._eff(pl)
        if abs(nx - x) > 0.05 or abs(ny - y) > 0.05:
            self._move_keys({self.sel_key}, nx - x, ny - y)

    def send_sheet(self, d):
        keys = set(self.sel_keys)
        if not keys or self.out is None:
            self.status.config(text="Select a design on the sheet first", foreground="#555")
            return
        count = len(self.out)
        self._freeze()
        newsheet = None
        for k in keys:
            pl = self._pl_for(k)
            if pl is None:
                continue
            cur_sheet, x, y = self._eff(pl)
            new = count if d == "new" else cur_sheet + d
            if new < 0:
                continue
            new = min(new, count)
            x = min(max(x, 0.0), max(self.last_paper[0] - pl["w"], 0.0))
            y = min(max(y, 0.0), max(self.last_paper[1] - pl["h"], 0.0))
            self.manual[k] = (new, x, y)
            newsheet = new
        if newsheet is None:
            self.status.config(text="This is already the first sheet", foreground="#555")
            return
        self.preview_index = newsheet
        self.status.config(text="Moved to sheet %d. If it overlaps another design, move it with the buttons." % (newsheet + 1),
                           foreground="#555")
        self.schedule()

    def reset_position(self):
        changed = False
        for k in list(self.sel_keys):
            if k in self.manual:
                del self.manual[k]
                changed = True
        if changed:
            self.schedule()

    def reset_arrangement(self):
        self.manual = {}
        self.min_sheets = 0
        self.sheet_rot = {}
        self.schedule()

    # ---------- sheets (pages) ----------
    def sheet_add(self):
        count = len(self.out) if self.out else 0
        self.min_sheets = max(self.min_sheets, count) + 1
        self.preview_index = self.min_sheets - 1
        self.schedule()

    def sheet_duplicate(self):
        if self.out is None or self.busy:
            return
        idx, count = self.preview_index, len(self.out)
        on = [p for p in self.last_placements if self._eff(p)[0] == idx]
        if not on:
            self.status.config(text="This sheet is empty", foreground="#555")
            return
        self._freeze()
        for p in on:
            it = self.item_by_id(p["key"][0])
            if it is None:
                continue
            it["fill"] = False
            newkey = (it["id"], it["copies"])
            it["copies"] += 1
            _, x, y = self._eff(p)
            self.manual[newkey] = (count, x, y)
        if self.sheet_rot.get(idx):
            self.sheet_rot[count] = self.sheet_rot[idx]
        self.preview_index = count
        self.refresh_rows()
        self.status.config(text="Sheet duplicated at the end", foreground="#555")
        self.schedule()

    def sheet_delete(self):
        if self.out is None or self.busy:
            return
        idx, count = self.preview_index, len(self.out)
        on = [p for p in self.last_placements if self._eff(p)[0] == idx]
        if on and not messagebox.askyesno("Delete sheet", "Delete sheet %d and the %d design(s) on it?" % (idx + 1, len(on))):
            return
        self._freeze()
        gone = {p["key"] for p in on}
        by_item = {}
        for p in self.last_placements:
            by_item.setdefault(p["key"][0], []).append(p["key"][1])
        remap = {}
        for iid, copies in by_item.items():
            keep = sorted(c for c in copies if (iid, c) not in gone)
            for new_c, old_c in enumerate(keep):
                remap[(iid, old_c)] = (iid, new_c)
        newman = {}
        for k, (sheet, x, y) in self.manual.items():
            if k in gone or k not in remap:
                continue
            newman[remap[k]] = (sheet - 1 if sheet > idx else sheet, x, y)
        self.manual = newman
        remove_ids = []
        for iid, copies in by_item.items():
            it = self.item_by_id(iid)
            if it is None:
                continue
            left = len([c for c in copies if (iid, c) not in gone])
            it["fill"] = False
            it["copies"] = left
            if left == 0:
                remove_ids.append(iid)
        self.items = [it for it in self.items if it["id"] not in remove_ids]
        self.sheet_rot = {(s - 1 if s > idx else s): r for s, r in self.sheet_rot.items() if s != idx}
        self.min_sheets = max(min(self.min_sheets, count) - 1, 0)
        self.preview_index = max(idx - 1, 0)
        if self.sel_id in remove_ids:
            self.sel_ids, self.sel_id, self.sel_key, self.sel_keys = set(), None, None, set()
            self.load_props(None)
        self.refresh_rows()
        self.schedule()

    def sheet_move(self, d):
        if self.out is None or self.busy:
            return
        idx, count = self.preview_index, len(self.out)
        j = idx + d
        if j < 0 or j >= count:
            return
        self._freeze()
        swap = {idx: j, j: idx}
        self.manual = {k: (swap.get(v[0], v[0]), v[1], v[2]) for k, v in self.manual.items()}
        ra, rb = self.sheet_rot.get(idx, 0), self.sheet_rot.get(j, 0)
        self.sheet_rot[idx], self.sheet_rot[j] = rb, ra
        self.preview_index = j
        self.schedule()

    def sheet_rotate(self):
        if self.out is None:
            return
        idx = self.preview_index
        self.sheet_rot[idx] = (self.sheet_rot.get(idx, 0) + 90) % 360
        self.status.config(text="Sheet %d turned %d° (this turns the whole page; designs keep their own rotation)" % (
            idx + 1, self.sheet_rot[idx]), foreground="#555")
        self.schedule()

    # ---------- save / print ----------
    def save_pdf(self):
        if self.busy:
            messagebox.showinfo("Please wait", "The sheets are still being prepared. Try again in a moment.")
            return
        if self.out is None:
            messagebox.showinfo("Nothing to save", "Add a design first and fix any problems shown at the bottom.")
            return
        path = filedialog.asksaveasfilename(defaultextension=".pdf", initialfile="sheets.pdf",
                                            filetypes=[("PDF", "*.pdf")])
        if path:
            with FITZ_LOCK:
                self.out.save(path)
            self.status.config(text="Saved: " + path, foreground="#2e7d32")

    def _load_printers(self):
        try:
            self.printers, self.default_printer = list_printers()
        except Exception:
            self.printers, self.default_printer = [], ""
        if self.default_printer and not self.v["printer"].get():
            self.v["printer"].set(self.default_printer)

    def do_print(self):
        if self.busy:
            messagebox.showinfo("Please wait", "The sheets are still being prepared. Try again in a moment.")
            return
        if self.out is None:
            messagebox.showinfo("Nothing to print", "Add a design first and fix any problems shown at the bottom.")
            return
        if not self.printers:
            messagebox.showerror("No printer", "No printer was found on this PC.")
            return
        doc = self.out
        total = len(doc)
        win = tk.Toplevel(self)
        win.title("Print")
        win.transient(self)
        win.resizable(False, False)
        pad = ttk.Frame(win, padding=16)
        pad.pack()
        pv = tk.StringVar(value=self.v["printer"].get() if self.v["printer"].get() in self.printers else self.printers[0])
        scope = tk.StringVar(value="all")
        rng = tk.StringVar(value="1-%d" % total)
        ttk.Label(pad, text="Printer").grid(row=0, column=0, sticky="w", pady=5)
        ttk.Combobox(pad, textvariable=pv, values=self.printers, width=34,
                     state="readonly").grid(row=0, column=1, columnspan=2, sticky="w")
        ttk.Label(pad, text="Sheets").grid(row=1, column=0, sticky="nw", pady=5)
        sf = ttk.Frame(pad)
        sf.grid(row=1, column=1, columnspan=2, sticky="w")
        ttk.Radiobutton(sf, text="All %d sheet(s)" % total, variable=scope, value="all").pack(anchor="w")
        ttk.Radiobutton(sf, text="Only the sheet I am looking at (sheet %d)" % (self.preview_index + 1),
                        variable=scope, value="current").pack(anchor="w")
        rf = ttk.Frame(sf)
        rf.pack(anchor="w")
        ttk.Radiobutton(rf, text="These sheets:", variable=scope, value="range").pack(side="left")
        ttk.Entry(rf, textvariable=rng, width=12).pack(side="left", padx=6)
        ttk.Label(rf, text="e.g. 1,3-4", foreground="#555").pack(side="left")
        ttk.Label(pad, text="Quality").grid(row=2, column=0, sticky="w", pady=5)
        ttk.Combobox(pad, textvariable=self.v["quality"], values=list(QUALITY), width=18,
                     state="readonly").grid(row=2, column=1, sticky="w")
        ttk.Label(pad, text="Copies of everything").grid(row=3, column=0, sticky="w", pady=5)
        ttk.Spinbox(pad, textvariable=self.v["sheet_copies"], from_=1, to=1000, width=6).grid(
            row=3, column=1, sticky="w")
        ttk.Button(pad, text="Printer settings...",
                   command=lambda: open_printer_preferences(pv.get()) if pv.get() else None).grid(
            row=3, column=2, sticky="e")
        ttk.Label(pad, foreground="#555", wraplength=400,
                  text="What you see on the sheet picture is what prints. In the printer settings choose the "
                       "same paper size and turn OFF 'fit to page' / scaling, so designs print at real size.").grid(
            row=4, column=0, columnspan=3, sticky="w", pady=8)

        def go():
            try:
                n = max(int(float(self.v["sheet_copies"].get() or 1)), 1)
            except ValueError:
                n = 1
            if scope.get() == "current":
                pages = [self.preview_index]
            elif scope.get() == "range":
                try:
                    pages = parse_pages(rng.get(), total)
                except ValueError as e:
                    messagebox.showerror("Sheets", str(e), parent=win)
                    return
            else:
                pages = None
            printer = pv.get()
            dpi = QUALITY.get(self.v["quality"].get(), 300)
            self.v["printer"].set(printer)
            win.destroy()
            self.status.config(text="Printing...", foreground="#555")

            def work():
                try:
                    print_document(doc, printer, copies=n, title="Sheet Printer", max_dpi=dpi, pages=pages)
                    self.q.put(lambda: self.status.config(text="Sent to printer", foreground="#2e7d32"))
                except Exception as e:
                    err = str(e)
                    self.q.put(lambda: messagebox.showerror("Print failed", err))
            threading.Thread(target=work, daemon=True).start()
        bf = ttk.Frame(pad)
        bf.grid(row=5, column=0, columnspan=3, sticky="e")
        ttk.Button(bf, text="Cancel", command=win.destroy).pack(side="right")
        ttk.Button(bf, text="Print", style="Big.TButton", command=go).pack(side="right", padx=8)
        win.grab_set()

    # ---------- update ----------
    def check_update(self, silent):
        def work():
            try:
                tag, url, newer = check_latest()
            except Exception as e:
                err = str(e)
                if not silent:
                    self.q.put(lambda: messagebox.showerror(
                        "Update", "Could not check for updates.\n(The GitHub repository must be public.)\n\n%s" % err))
                return
            if not newer:
                if not silent:
                    self.q.put(lambda: messagebox.showinfo(
                        "Update", "You have the latest version.\n\nInstalled: v%s\nLatest: %s" % (__version__, tag)))
                return
            self.q.put(lambda: UpdateDialog(self, tag, url))
        threading.Thread(target=work, daemon=True).start()


if __name__ == "__main__":
    App().mainloop()
