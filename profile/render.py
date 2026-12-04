#!/usr/bin/env python3
"""Animated GitHub Profile README SVG Card Generator.

Generates 26 self-contained animated SVG cards into profile/cards/ for the
GitHub profile repository (praneet505/praneet505). Works without JavaScript
inside GitHub's image sandbox using inline CSS @keyframes, SMIL, subsetted
base64 WOFF fonts (via fontTools), hmtx-measured text layout, and Pillow
avatar mosaic sampling.

Environment variables:
    GITHUB_TOKEN : Optional GitHub token for live GraphQL API data.
    STATIC=1     : Render final static frames with animations disabled.
"""

from __future__ import annotations

import base64
import datetime as dt
import hashlib
import html
import io
import json
import logging
import math
import os
import random
import re
import sys
import urllib.error
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

from fontTools.subset import Options as SubsetOptions
from fontTools.subset import Subsetter
from fontTools.ttLib import TTFont
from PIL import Image, ImageDraw

logging.getLogger("fontTools").setLevel(logging.ERROR)

# ---------------------------------------------------------------------------
# Paths & Palette
# ---------------------------------------------------------------------------

ROOT_DIR = Path(__file__).resolve().parent.parent
PROFILE_DIR = Path(__file__).resolve().parent
FONTS_DIR = PROFILE_DIR / "fonts"
CARDS_DIR = PROFILE_DIR / "cards"
CONFIG_PATH = PROFILE_DIR / "config.json"
ICONS_PATH = PROFILE_DIR / "icons.json"
AVATAR_CACHE_PATH = PROFILE_DIR / "avatar.png"

STATIC = os.environ.get("STATIC", "0") == "1" or "--static" in sys.argv

BG = "#0F1012"
BG_ELEV = "#15171B"
BG_INNER = "#191C21"
BORDER = "#26292E"
TEXT = "#F3EEE6"
MUTED = "#A29C94"
DARK_TEXT = "#0F1012"
DARK_SUB = "#23201C"

TANGERINE = "#FF8A3D"
BUTTER = "#FFD45C"
SAGE = "#8FD694"
BLUSH = "#FF9EB1"

HEAT_SCALE = ["#1C1E22", "#2E4429", "#4C7A38", "#8FD694", "#FFD45C", "#FF8A3D"]

FONT_FILES = {
    "bricolage-500": ("Bricolage Grotesque", 500, FONTS_DIR / "bricolage-grotesque-500.woff"),
    "bricolage-700": ("Bricolage Grotesque", 700, FONTS_DIR / "bricolage-grotesque-700.woff"),
    "bricolage-800": ("Bricolage Grotesque", 800, FONTS_DIR / "bricolage-grotesque-800.woff"),
    "mono-400": ("Fragment Mono", 400, FONTS_DIR / "fragment-mono-400.woff"),
}


# ---------------------------------------------------------------------------
# XML, Color & Geometry Helpers
# ---------------------------------------------------------------------------


def esc(text: Any) -> str:
    """Escape text for safe XML/SVG embedding, including ampersands."""
    return html.escape(str(text), quote=True)


def hex_to_rgb(hex_color: str) -> tuple[int, int, int]:
    h = hex_color.lstrip("#")
    if len(h) == 3:
        h = "".join(c * 2 for c in h)
    return int(h[0:2], 16), int(h[2:4], 16), int(h[4:6], 16)


def rgb_to_hex(rgb: tuple[int, int, int]) -> str:
    r, g, b = (max(0, min(255, int(round(c)))) for c in rgb)
    return f"#{r:02X}{g:02X}{b:02X}"


def rel_luminance(hex_color: str) -> float:
    def lin(c: int) -> float:
        s = c / 255.0
        return s / 12.92 if s <= 0.03928 else ((s + 0.055) / 1.055) ** 2.4

    r, g, b = hex_to_rgb(hex_color)
    return 0.2126 * lin(r) + 0.7152 * lin(g) + 0.0722 * lin(b)


def mix_hex(c1: str, c2: str, t: float) -> str:
    r1, g1, b1 = hex_to_rgb(c1)
    r2, g2, b2 = hex_to_rgb(c2)
    t = max(0.0, min(1.0, t))
    return rgb_to_hex((r1 + (r2 - r1) * t, g1 + (g2 - g1) * t, b1 + (b2 - b1) * t))


def adjust_for_cream_ball(hex_color: str) -> str:
    """Darken very light brand colours so icons read crisply on cream 3D spheres."""
    c = "#" + hex_color.lstrip("#")
    lum = rel_luminance(c)
    if lum > 0.52:
        return mix_hex(c, "#1A1B1E", 0.62)
    if lum > 0.36:
        return mix_hex(c, "#1A1B1E", 0.35)
    return c


def adjust_for_dark_card(hex_color: str) -> str:
    """Lighten near-black brand colours so icons read crisply on #0F1012 cards."""
    c = "#" + hex_color.lstrip("#")
    if rel_luminance(c) < 0.06:
        return TEXT
    return c


def heat_color(count: int, max_count: int) -> str:
    if count <= 0:
        return HEAT_SCALE[0]
    ratio = count / max(1, max_count)
    if ratio <= 0.18:
        return HEAT_SCALE[1]
    if ratio <= 0.38:
        return HEAT_SCALE[2]
    if ratio <= 0.60:
        return HEAT_SCALE[3]
    if ratio <= 0.82:
        return HEAT_SCALE[4]
    return HEAT_SCALE[5]


def fmt_num(n: int) -> str:
    if n >= 1_000_000:
        return f"{n / 1_000_000:.1f}M"
    if n >= 10_000:
        return f"{n / 1_000:.1f}k"
    return f"{n:,}"


# ---------------------------------------------------------------------------
# Font Management (hmtx Measurement + Exact Character Subsetting)
# ---------------------------------------------------------------------------


class FontSuite:
    """Loads WOFF fonts, measures text via hmtx, and subsets to used characters."""

    def __init__(self) -> None:
        self._raw: dict[str, bytes] = {}
        self._fonts: dict[str, TTFont] = {}
        self._cmaps: dict[str, dict[int, str]] = {}
        self._hmtx: dict[str, dict[str, tuple[int, int]]] = {}
        self._upem: dict[str, int] = {}

        for key, (_family, _weight, path) in FONT_FILES.items():
            raw = path.read_bytes()
            self._raw[key] = raw
            tt = TTFont(io.BytesIO(raw))
            self._fonts[key] = tt
            self._cmaps[key] = tt.getBestCmap() or {}
            self._hmtx[key] = tt["hmtx"].metrics
            self._upem[key] = tt["head"].unitsPerEm

    def measure(self, text: str, font_key: str, size_px: float) -> float:
        cmap = self._cmaps[font_key]
        hmtx = self._hmtx[font_key]
        upem = self._upem[font_key]
        space_w = hmtx.get(cmap.get(32, "space"), (upem * 0.35, 0))[0]
        total = 0.0
        for ch in text:
            gname = cmap.get(ord(ch))
            if gname and gname in hmtx:
                total += hmtx[gname][0]
            else:
                total += space_w
        return total * (size_px / upem)

    def truncate(self, text: str, font_key: str, size_px: float, max_w: float) -> str:
        if self.measure(text, font_key, size_px) <= max_w:
            return text
        ell = "..."
        out = text
        while out and self.measure(out + ell, font_key, size_px) > max_w:
            out = out[:-1]
        return (out.rstrip() + ell) if out else ell

    def wrap(self, text: str, font_key: str, size_px: float, max_w: float, max_lines: int = 2) -> list[str]:
        words = text.split()
        lines: list[str] = []
        cur = ""
        for w in words:
            cand = f"{cur} {w}".strip() if cur else w
            if self.measure(cand, font_key, size_px) <= max_w:
                cur = cand
            else:
                if cur:
                    lines.append(cur)
                cur = w
                if len(lines) >= max_lines - 1:
                    break
        if cur and len(lines) < max_lines:
            # Append any remaining words onto last line and truncate cleanly
            idx = sum(len(l.split()) for l in lines)
            rest = " ".join(words[idx:])
            lines.append(self.truncate(rest, font_key, size_px, max_w))
        elif len(lines) == max_lines:
            lines[-1] = self.truncate(lines[-1], font_key, size_px, max_w)
        return lines

    def subset_data_uri(self, font_key: str, chars: set[str]) -> str:
        text_chars = "".join(sorted(chars | {" "}))
        tt = TTFont(io.BytesIO(self._raw[font_key]))
        opts = SubsetOptions(flavor="woff", hinting=False, layout_features=["*"])
        subsetter = Subsetter(opts)
        subsetter.populate(text=text_chars)
        subsetter.subset(tt)
        buf = io.BytesIO()
        tt.save(buf)
        b64 = base64.b64encode(buf.getvalue()).decode("ascii")
        return f"data:font/woff;base64,{b64}"

    def build_font_face_css(self, used: dict[str, set[str]]) -> str:
        rules = []
        for key, chars in used.items():
            if not chars:
                continue
            family, weight, _path = FONT_FILES[key]
            uri = self.subset_data_uri(key, chars)
            rules.append(
                f"@font-face{{font-family:'{family}';font-weight:{weight};"
                f"font-style:normal;src:url('{uri}') format('woff');}}"
            )
        return "\n".join(rules)


class CharTracker:
    """Tracks exact characters rendered per font key for fontTools subsetting."""

    def __init__(self, fonts: FontSuite) -> None:
        self.fonts = fonts
        self.used: dict[str, set[str]] = {k: set() for k in FONT_FILES}

    def add(self, font_key: str, text: str) -> str:
        s = str(text)
        self.used[font_key].update(s)
        return s

    def text_el(
        self,
        text: str,
        x: float,
        y: float,
        font_key: str,
        size: float,
        fill: str = TEXT,
        anchor: str = "start",
        cls: str = "",
        extra: str = "",
    ) -> str:
        self.add(font_key, text)
        family, weight, _ = FONT_FILES[font_key]
        cls_attr = f' class="{esc(cls)}"' if cls else ""
        ex_attr = f" {extra}" if extra else ""
        return (
            f'<text x="{x:.1f}" y="{y:.1f}" fill="{fill}" text-anchor="{anchor}" '
            f'font-family="\'{family}\', sans-serif" font-weight="{weight}" '
            f'font-size="{size:.1f}px"{cls_attr}{ex_attr}>{esc(text)}</text>'
        )

    def mono_el(
        self,
        text: str,
        x: float,
        y: float,
        size: float,
        fill: str = MUTED,
        anchor: str = "start",
        cls: str = "",
        extra: str = "",
    ) -> str:
        self.add("mono-400", text)
        cls_attr = f' class="{esc(cls)}"' if cls else ""
        ex_attr = f" {extra}" if extra else ""
        return (
            f'<text x="{x:.1f}" y="{y:.1f}" fill="{fill}" text-anchor="{anchor}" '
            f'font-family="\'Fragment Mono\', monospace" font-weight="400" '
            f'font-size="{size:.1f}px"{cls_attr}{ex_attr}>{esc(text)}</text>'
        )


def svg_wrap(
    w: int,
    h: int,
    aria_label: str,
    tracker: CharTracker,
    css: str,
    defs: str,
    body: str,
    outer_border: bool = True,
) -> str:
    """Wrap defs, styles, and body in a complete GitHub-safe SVG document."""
    font_css = tracker.fonts.build_font_face_css(tracker.used)
    reduced_css = (
        "@media (prefers-reduced-motion: reduce){"
        "*,*::before,*::after{animation:none !important;transition:none !important;}"
        ".anim-only{display:none !important;}"
        ".reduced-show{opacity:1 !important;transform:none !important;}"
        "}"
    )
    all_css = f"{font_css}\n{css if not STATIC else ''}\n{reduced_css}"
    bg_rect = (
        f'<rect x="0.75" y="0.75" width="{w - 1.5:.2f}" height="{h - 1.5:.2f}" '
        f'rx="18" fill="{BG}" stroke="{BORDER}" stroke-width="1.5"/>'
        if outer_border
        else ""
    )
    return (
        f'<svg xmlns="http://www.w3.org/2000/svg" xmlns:xlink="http://www.w3.org/1999/xlink" '
        f'viewBox="0 0 {w} {h}" width="{w}" height="{h}" role="img" aria-label="{esc(aria_label)}">\n'
        f"<defs>\n{defs}\n</defs>\n"
        f"<style>\n{all_css}\n</style>\n"
        f"{bg_rect}\n"
        f"{body}\n"
        f"</svg>\n"
    )


def icon_svg(
    icons: dict[str, Any],
    slug: str,
    cx: float,
    cy: float,
    size: float,
    color: str,
    opacity: float = 1.0,
) -> str:
    ic = icons.get(slug)
    if not ic:
        return ""
    scale = size / 24.0
    tx = cx - size / 2.0
    ty = cy - size / 2.0
    op_attr = f' opacity="{opacity:.2f}"' if opacity < 0.999 else ""
    return (
        f'<g transform="translate({tx:.2f},{ty:.2f}) scale({scale:.4f})"{op_attr}>'
        f'<path d="{esc(ic["path"])}" fill="{color}"/></g>'
    )


# ---------------------------------------------------------------------------
# Data Loading (GitHub GraphQL + Achievements Scraper + Avatar + Fallback)
# ---------------------------------------------------------------------------


def _http_get(url: str, headers: dict[str, str] | None = None, timeout: int = 12) -> bytes:
    hdrs = {"User-Agent": "praneet505-profile-renderer/1.0"}
    if headers:
        hdrs.update(headers)
    req = urllib.request.Request(url, headers=hdrs)
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def _http_graphql(query: str, variables: dict[str, Any], token: str) -> dict[str, Any]:
    payload = json.dumps({"query": query, "variables": variables}).encode("utf-8")
    req = urllib.request.Request(
        "https://api.github.com/graphql",
        data=payload,
        headers={
            "Authorization": f"Bearer {token}",
            "Content-Type": "application/json",
            "User-Agent": "praneet505-profile-renderer/1.0",
        },
    )
    with urllib.request.urlopen(req, timeout=15) as resp:
        res = json.loads(resp.read().decode("utf-8"))
        if "errors" in res:
            raise RuntimeError(str(res["errors"]))
        return res["data"]


def _generate_sample_calendar(seed_text: str) -> list[dict[str, Any]]:
    """Generate a deterministic 53-week sample contribution calendar."""
    rng = random.Random(int(hashlib.sha256(seed_text.encode()).hexdigest()[:8], 16))
    today = dt.date.today()
    # Align grid start to Sunday 52 weeks before this week's Sunday
    days_since_sun = (today.weekday() + 1) % 7
    current_sun = today - dt.timedelta(days=days_since_sun)
    start_sun = current_sun - dt.timedelta(weeks=52)
    days = []
    cur = start_sun
    while cur <= today:
        # Realistic bursts & quiet weekdays
        wave = 0.5 + 0.5 * math.sin((cur - start_sun).days / 19.0)
        p = rng.random()
        if p < 0.28:
            c = 0
        elif p < 0.62:
            c = rng.randint(1, 3)
        elif p < 0.86:
            c = rng.randint(3, int(5 + 4 * wave))
        else:
            c = rng.randint(6, int(9 + 6 * wave))
        days.append({"date": cur.isoformat(), "contributionCount": c, "weekday": (cur.weekday() + 1) % 7})
        cur += dt.timedelta(days=1)
    return days


def _compute_streaks(days: list[dict[str, Any]]) -> dict[str, Any]:
    if not days:
        return {
            "total": 0,
            "current": 0,
            "current_range": "—",
            "longest": 0,
            "longest_range": "—",
            "calendar_range": "—",
        }
    total = sum(d["contributionCount"] for d in days)
    longest = 0
    longest_start = longest_end = days[0]["date"]
    cur_run = 0
    run_start = days[0]["date"]

    for d in days:
        if d["contributionCount"] > 0:
            if cur_run == 0:
                run_start = d["date"]
            cur_run += 1
            if cur_run >= longest:
                longest = cur_run
                longest_start = run_start
                longest_end = d["date"]
        else:
            cur_run = 0

    # Current streak: allow today to be 0 if yesterday had commits
    idx = len(days) - 1
    if days[idx]["contributionCount"] == 0 and idx > 0 and days[idx - 1]["contributionCount"] > 0:
        idx -= 1
    cur_streak = 0
    cur_end = days[idx]["date"]
    cur_start = days[idx]["date"]
    while idx >= 0 and days[idx]["contributionCount"] > 0:
        cur_streak += 1
        cur_start = days[idx]["date"]
        idx -= 1

    def fmt_date(iso: str) -> str:
        d = dt.date.fromisoformat(iso)
        return d.strftime("%b %d, %Y")

    def fmt_short(iso: str) -> str:
        d = dt.date.fromisoformat(iso)
        return d.strftime("%b %d")

    cal_range = f"{fmt_date(days[0]['date'])} - {fmt_date(days[-1]['date'])}"
    cur_range = f"{fmt_short(cur_start)} - {fmt_short(cur_end)}" if cur_streak > 0 else "No active streak"
    long_range = f"{fmt_date(longest_start)} - {fmt_date(longest_end)}" if longest > 0 else "None yet"

    return {
        "total": total,
        "current": cur_streak,
        "current_range": cur_range,
        "longest": longest,
        "longest_range": long_range,
        "calendar_range": cal_range,
    }


def _scrape_achievements(username: str) -> tuple[list[dict[str, Any]], bool]:
    """Scrape earned achievements and tiers from github.com/USERNAME?tab=achievements."""
    url = f"https://github.com/{username}?tab=achievements"
    try:
        html_text = _http_get(url, timeout=10).decode("utf-8", "replace")
        # Extract achievement cards
        names = re.findall(r'alt="Achievement:\s*([^"]+)"', html_text)
        tiers = re.findall(r"achievement-tier-label[^>]*>\s*([^<\s]+)\s*<", html_text)
        if names:
            items = []
            seen = set()
            for idx, name in enumerate(names):
                clean = name.strip()
                if clean in seen:
                    continue
                seen.add(clean)
                tier = tiers[idx] if idx < len(tiers) else ""
                items.append({"name": clean, "tier": tier})
            return items[:6], False
    except Exception:
        pass

    # Clearly labelled sample fallback when profile has no public achievements yet
    return [
        {"name": "Pull Shark", "tier": "x2"},
        {"name": "Quickdraw", "tier": ""},
        {"name": "YOLO", "tier": ""},
        {"name": "Starstruck", "tier": "x2"},
        {"name": "Pair Extraordinaire", "tier": ""},
        {"name": "Galaxy Brain", "tier": ""},
    ], True


def _load_avatar_and_tiles(avatar_url: str | None, username: str) -> tuple[str, list[dict[str, Any]]]:
    """Load avatar PNG/JPG, encode circular PNG data URI, and sample ~450 mosaic tiles."""
    img: Image.Image | None = None
    urls = [u for u in [avatar_url, f"https://avatars.githubusercontent.com/{username}"] if u]
    for u in urls:
        try:
            raw = _http_get(u, timeout=10)
            img = Image.open(io.BytesIO(raw)).convert("RGBA")
            # Refresh local cache so offline runs also have the real avatar
            img.save(AVATAR_CACHE_PATH, format="PNG")
            break
        except Exception:
            continue

    if img is None and AVATAR_CACHE_PATH.exists():
        try:
            img = Image.open(AVATAR_CACHE_PATH).convert("RGBA")
        except Exception:
            img = None

    if img is None:
        # Geometric fallback avatar
        img = Image.new("RGBA", (256, 256), (22, 24, 29, 255))
        draw = ImageDraw.Draw(img)
        draw.ellipse((20, 20, 236, 236), fill=(255, 138, 61, 255))
        draw.ellipse((56, 56, 200, 200), fill=(15, 16, 18, 255))
        draw.ellipse((96, 96, 160, 160), fill=(255, 212, 92, 255))

    size = 240
    img_sq = img.resize((size, size), Image.Resampling.LANCZOS)
    buf = io.BytesIO()
    img_sq.save(buf, format="PNG")
    avatar_uri = "data:image/png;base64," + base64.b64encode(buf.getvalue()).decode("ascii")

    # Sample 24x24 grid inside circle r=11.95 -> ~450 tiles
    grid_n = 24
    small = img_sq.convert("RGB").resize((grid_n, grid_n), Image.Resampling.BILINEAR)
    rng = random.Random(42)
    tiles: list[dict[str, Any]] = []
    center = (grid_n - 1) / 2.0
    for gy in range(grid_n):
        for gx in range(grid_n):
            dx_c = gx - center
            dy_c = gy - center
            if dx_c * dx_c + dy_c * dy_c <= 11.95 * 11.95:
                r, g, b = small.getpixel((gx, gy))
                # If pixel is nearly flat black, tint slightly so mosaic reads crisply
                if r + g + b < 30:
                    r, g, b = 34, 37, 42
                ang = rng.uniform(0, math.tau)
                dist = rng.uniform(110, 230)
                tiles.append(
                    {
                        "gx": gx,
                        "gy": gy,
                        "color": f"#{r:02X}{g:02X}{b:02X}",
                        "dx": round(math.cos(ang) * dist, 1),
                        "dy": round(math.sin(ang) * dist, 1),
                        "rot": round(rng.uniform(-190, 190), 1),
                        "delay": round(((gx + gy) / (2 * grid_n)) * 1.15, 3),
                    }
                )
    return avatar_uri, tiles


def load_data(config: dict[str, Any]) -> dict[str, Any]:
    """Fetch live GitHub data via GraphQL (or REST + clearly labelled sample fallback)."""
    username = config["username"]
    token = os.environ.get("GITHUB_TOKEN", "").strip()

    is_sample_stats = True
    avatar_url: str | None = None
    gh_name: str | None = None
    gh_location: str | None = None

    stats = {
        "commits": 342,
        "prs": 28,
        "issues": 19,
        "stars": 14,
        "followers": 0,
        "repos": 8,
        "contributed_to": 4,
        "years": 1,
        "yearly_contribs": 412,
    }
    languages: list[dict[str, Any]] = [
        {"name": "Python", "bytes": 48200, "pct": 41.2, "color": TANGERINE},
        {"name": "TypeScript", "bytes": 28400, "pct": 24.3, "color": BUTTER},
        {"name": "C++", "bytes": 19100, "pct": 16.3, "color": SAGE},
        {"name": "Go", "bytes": 12400, "pct": 10.6, "color": BLUSH},
        {"name": "Shell", "bytes": 8900, "pct": 7.6, "color": "#D4CEC3"},
    ]
    calendar_days = _generate_sample_calendar(username)

    if token:
        gql = """
        query($login: String!) {
          user(login: $login) {
            name
            avatarUrl
            createdAt
            location
            followers { totalCount }
            pullRequests(states: [OPEN, CLOSED, MERGED]) { totalCount }
            issues { totalCount }
            repositoriesContributedTo(contributionTypes: [COMMIT, PULL_REQUEST, ISSUE, REPOSITORY]) { totalCount }
            repositories(first: 100, ownerAffiliations: OWNER, isFork: false, orderBy: {field: STARGAZERS, direction: DESC}) {
              totalCount
              nodes {
                stargazerCount
                languages(first: 8, orderBy: {field: SIZE, direction: DESC}) {
                  edges { size node { name } }
                }
              }
            }
            contributionsCollection {
              totalCommitContributions
              restrictedContributionsCount
              contributionCalendar {
                totalContributions
                weeks {
                  contributionDays {
                    date
                    contributionCount
                    weekday
                  }
                }
              }
            }
          }
        }
        """
        try:
            res = _http_graphql(gql, {"login": username}, token)
            u = res.get("user")
            if u:
                is_sample_stats = False
                gh_name = u.get("name")
                gh_location = u.get("location")
                avatar_url = u.get("avatarUrl")
                created = dt.datetime.fromisoformat(u["createdAt"].replace("Z", "+00:00"))
                years = max(1, round((dt.datetime.now(dt.timezone.utc) - created).days / 365.25))
                repos = u["repositories"]
                stars = sum(n.get("stargazerCount", 0) for n in repos.get("nodes", []))
                cc = u["contributionsCollection"]
                cal = cc["contributionCalendar"]
                flat_days = []
                for w in cal["weeks"]:
                    for d in w["contributionDays"]:
                        flat_days.append(d)
                if flat_days:
                    calendar_days = flat_days

                lang_totals: dict[str, int] = {}
                for repo in repos.get("nodes", []):
                    for edge in repo.get("languages", {}).get("edges", []):
                        lname = edge["node"]["name"]
                        lang_totals[lname] = lang_totals.get(lname, 0) + edge["size"]
                if lang_totals:
                    sorted_langs = sorted(lang_totals.items(), key=lambda x: x[1], reverse=True)
                    top = sorted_langs[:4]
                    other = sum(v for _, v in sorted_langs[4:])
                    if other > 0:
                        top.append(("Other", other))
                    total_b = sum(v for _, v in top) or 1
                    palette = [TANGERINE, BUTTER, SAGE, BLUSH, "#D4CEC3"]
                    languages = [
                        {
                            "name": name,
                            "bytes": sz,
                            "pct": round((sz / total_b) * 100, 1),
                            "color": palette[i % len(palette)],
                        }
                        for i, (name, sz) in enumerate(top)
                    ]

                stats = {
                    "commits": cc["totalCommitContributions"] + cc["restrictedContributionsCount"],
                    "prs": u["pullRequests"]["totalCount"],
                    "issues": u["issues"]["totalCount"],
                    "stars": stars,
                    "followers": u["followers"]["totalCount"],
                    "repos": repos["totalCount"],
                    "contributed_to": u["repositoriesContributedTo"]["totalCount"],
                    "years": years,
                    "yearly_contribs": cal["totalContributions"],
                }
        except Exception as exc:
            print(f"[warn] GraphQL fetch failed, using fallback sample stats: {exc}", file=sys.stderr)
    else:
        # Try public REST API for basic real account counts (no token needed)
        try:
            raw = _http_get(f"https://api.github.com/users/{username}", timeout=8)
            rest_u = json.loads(raw.decode("utf-8"))
            avatar_url = rest_u.get("avatar_url")
            gh_name = rest_u.get("name")
            gh_location = rest_u.get("location")
            stats["followers"] = rest_u.get("followers", stats["followers"])
            stats["repos"] = rest_u.get("public_repos", stats["repos"])
            if rest_u.get("created_at"):
                created = dt.datetime.fromisoformat(rest_u["created_at"].replace("Z", "+00:00"))
                stats["years"] = max(1, round((dt.datetime.now(dt.timezone.utc) - created).days / 365.25))
        except Exception:
            pass

    achievements, is_sample_ach = _scrape_achievements(username)
    avatar_uri, avatar_tiles = _load_avatar_and_tiles(avatar_url, username)
    streaks = _compute_streaks(calendar_days)

    return {
        "username": username,
        "display_name": gh_name or config["display_name"],
        "location": gh_location or config["location"],
        "college": config["college"],
        "learning": config["learning"],
        "status_text": config["status_text"],
        "roles": config["roles"],
        "header_orbit_icons": config["header_orbit_icons"],
        "stats": stats,
        "languages": languages,
        "calendar": calendar_days,
        "streaks": streaks,
        "achievements": achievements,
        "is_sample_stats": is_sample_stats,
        "is_sample_ach": is_sample_ach,
        "avatar_uri": avatar_uri,
        "avatar_tiles": avatar_tiles,
        "config": config,
    }


# ---------------------------------------------------------------------------
# Card 1: Header (1280 x 440)
# ---------------------------------------------------------------------------


def render_header(data: dict[str, Any], fonts: FontSuite, icons: dict[str, Any]) -> str:
    W, H = 1280, 440
    tr = CharTracker(fonts)

    cx, cy = 232.0, 220.0
    avatar_r = 104.0
    ring_r = 119.0
    halo_r_in = 134.0
    orbit_r = 179.0

    # Group calendar into 52 weekly totals for halo bars
    days = data["calendar"]
    weeks_totals = []
    for i in range(0, len(days), 7):
        weeks_totals.append(sum(d["contributionCount"] for d in days[i : i + 7]))
    weeks_totals = (weeks_totals + [0] * 52)[-52:]
    max_w_tot = max(weeks_totals) if weeks_totals else 1

    defs = f"""
    <linearGradient id="ringGrad" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="{TANGERINE}"/>
      <stop offset="50%" stop-color="{BUTTER}"/>
      <stop offset="100%" stop-color="{SAGE}"/>
    </linearGradient>
    <linearGradient id="scanSweep" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="{TEXT}" stop-opacity="0"/>
      <stop offset="45%" stop-color="{TEXT}" stop-opacity="0"/>
      <stop offset="50%" stop-color="{TEXT}" stop-opacity="0.55"/>
      <stop offset="55%" stop-color="{TEXT}" stop-opacity="0"/>
      <stop offset="100%" stop-color="{TEXT}" stop-opacity="0"/>
    </linearGradient>
    <clipPath id="avatarClip">
      <circle cx="{cx}" cy="{cy}" r="{avatar_r}"/>
    </clipPath>
    <clipPath id="roleClip">
      <rect x="475" y="160" width="760" height="44"/>
    </clipPath>
    """

    css = f"""
    @keyframes spinRing {{
      0% {{ transform: rotate(0deg); }}
      100% {{ transform: rotate(360deg); }}
    }}
    @keyframes orbitCW {{
      0% {{ transform: rotate(0deg); }}
      100% {{ transform: rotate(360deg); }}
    }}
    @keyframes orbitCCW {{
      0% {{ transform: rotate(0deg); }}
      100% {{ transform: rotate(-360deg); }}
    }}
    @keyframes tileMosaic {{
      0% {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.4); }}
      16% {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
      26% {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
      32% {{ opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
      78% {{ opacity: 0; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
      84% {{ opacity: 1; transform: translate(0px, 0px) rotate(0deg) scale(1); }}
      96%, 100% {{ opacity: 0; transform: translate(var(--dx), var(--dy)) rotate(var(--r)) scale(0.35); }}
    }}
    @keyframes photoReveal {{
      0%, 20% {{ opacity: 0; }}
      28%, 78% {{ opacity: 1; }}
      86%, 100% {{ opacity: 0; }}
    }}
    @keyframes scanPass {{
      0%, 32% {{ opacity: 0; transform: translate(-180px, -180px); }}
      36% {{ opacity: 1; }}
      52% {{ opacity: 1; transform: translate(180px, 180px); }}
      56%, 100% {{ opacity: 0; transform: translate(180px, 180px); }}
    }}
    @keyframes dotPulse {{
      0%, 100% {{ opacity: 1; transform: scale(1); }}
      50% {{ opacity: 0.45; transform: scale(0.8); }}
    }}
    .ring-spin {{ transform-origin: {cx}px {cy}px; animation: spinRing 10s linear infinite; }}
    .orbit-spin {{ transform-origin: {cx}px {cy}px; animation: orbitCW 28s linear infinite; }}
    .orbit-icon-upright {{ animation: orbitCCW 28s linear infinite; }}
    .tile {{ animation: tileMosaic 14s ease-in-out infinite; }}
    .photo-layer {{ animation: photoReveal 14s ease-in-out infinite; }}
    .scan-layer {{ animation: scanPass 14s ease-in-out infinite; }}
    .dot-pulse {{ transform-origin: center; transform-box: fill-box; animation: dotPulse 2.2s ease-in-out infinite; }}
    """

    # 52 radial bars
    halo_parts = []
    for i, val in enumerate(weeks_totals):
        ang = (i / 52.0) * math.tau - math.pi / 2.0
        bar_len = 6.0 + (val / max(1, max_w_tot)) * 24.0
        x1 = cx + math.cos(ang) * halo_r_in
        y1 = cy + math.sin(ang) * halo_r_in
        x2 = cx + math.cos(ang) * (halo_r_in + bar_len)
        y2 = cy + math.sin(ang) * (halo_r_in + bar_len)
        col = heat_color(val, max_w_tot)
        halo_parts.append(
            f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
            f'stroke="{col}" stroke-width="3.2" stroke-linecap="round"/>'
        )

    # 8 orbiting tech logos
    orbit_parts = [f'<circle cx="{cx}" cy="{cy}" r="{orbit_r}" fill="none" stroke="{BORDER}" stroke-width="1.3" stroke-dasharray="5 6"/>']
    orbit_slugs = data["header_orbit_icons"][:8]
    for i, slug in enumerate(orbit_slugs):
        ang = (i / len(orbit_slugs)) * math.tau - math.pi / 2.0
        ix = cx + math.cos(ang) * orbit_r
        iy = cy + math.sin(ang) * orbit_r
        ic = icons.get(slug, {})
        ic_col = adjust_for_dark_card(ic.get("hex", TEXT))
        orbit_parts.append(
            f'<g transform="translate({ix:.1f},{iy:.1f})">'
            f'<g class="orbit-icon-upright">'
            f'<circle cx="0" cy="0" r="15.5" fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'{icon_svg(icons, slug, 0, 0, 16, ic_col)}'
            f'</g></g>'
        )

    # ~450 avatar mosaic tiles
    tile_step = (avatar_r * 2.0) / 24.0
    tile_origin_x = cx - avatar_r
    tile_origin_y = cy - avatar_r
    tile_parts = []
    if not STATIC:
        for t in data["avatar_tiles"]:
            tx = tile_origin_x + t["gx"] * tile_step
            ty = tile_origin_y + t["gy"] * tile_step
            to_x = tx + tile_step / 2.0
            to_y = ty + tile_step / 2.0
            tile_parts.append(
                f'<rect class="tile anim-only" x="{tx:.1f}" y="{ty:.1f}" '
                f'width="{tile_step + 0.5:.1f}" height="{tile_step + 0.5:.1f}" rx="1.8" '
                f'fill="{t["color"]}" '
                f'style="transform-origin:{to_x:.1f}px {to_y:.1f}px;'
                f'--dx:{t["dx"]}px;--dy:{t["dy"]}px;--r:{t["rot"]}deg;'
                f'animation-delay:{t["delay"]}s"/>'
            )

    # Status bubble below-right of avatar
    st_text = fonts.truncate(data["status_text"], "mono-400", 11.5, 155)
    st_w = max(92.0, fonts.measure(st_text, "mono-400", 11.5) + 34.0)
    st_x = cx + 48.0
    st_y = cy + 94.0
    status_bubble = (
        f'<g>'
        f'<rect x="{st_x:.1f}" y="{st_y:.1f}" width="{st_w:.1f}" height="28" rx="14" '
        f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.3"/>'
        f'<circle class="dot-pulse" cx="{st_x + 15:.1f}" cy="{st_y + 14:.1f}" r="4.5" fill="{SAGE}"/>'
        f'{tr.mono_el(st_text, st_x + 26, st_y + 18, 11.5, TEXT)}'
        f'</g>'
    )

    # Right side: prompt + badge + name + typewriter roles + info lines + 4 stats
    rx = 475.0
    max_right_w = 755.0

    prompt_el = tr.mono_el("~/github $ whoami", rx, 72, 16, TANGERINE)

    badge_txt = "SAMPLE DATA" if data["is_sample_stats"] else "LIVE GITHUB"
    badge_col = BUTTER if data["is_sample_stats"] else SAGE
    bw = fonts.measure(badge_txt, "mono-400", 11) + 22
    bx = 1230 - bw
    badge_el = (
        f'<rect x="{bx:.1f}" y="52" width="{bw:.1f}" height="24" rx="12" '
        f'fill="{BG_ELEV}" stroke="{badge_col}" stroke-opacity="0.45" stroke-width="1"/>'
        f'{tr.mono_el(badge_txt, bx + bw / 2.0, 68, 11, badge_col, anchor="middle")}'
    )

    # Display name in Bricolage 800 at 70px (scale down only if ultra long)
    name_size = 70.0
    disp_name = data["display_name"]
    while name_size > 46 and fonts.measure(disp_name, "bricolage-800", name_size) > max_right_w:
        name_size -= 2.0
    disp_name = fonts.truncate(disp_name, "bricolage-800", name_size, max_right_w)
    name_el = tr.text_el(disp_name, rx, 146, "bricolage-800", name_size, TEXT)

    # Typewriter cycling 4 roles on 16s loop with tangerine block cursor
    roles = [fonts.truncate(r, "mono-400", 18, max_right_w - 40) for r in data["roles"][:4]]
    while len(roles) < 4:
        roles.append(roles[0])

    role_els = []
    if STATIC:
        rw = fonts.measure(roles[0], "mono-400", 18)
        role_els.append(tr.mono_el(roles[0], rx, 192, 18, BUTTER))
        role_els.append(f'<rect x="{rx + rw + 6:.1f}" y="176" width="10" height="20" rx="2" fill="{TANGERINE}"/>')
    else:
        role_css_parts = []
        for idx, r_txt in enumerate(roles):
            rw = fonts.measure(r_txt, "mono-400", 18)
            steps = max(8, len(r_txt))
            start_pct = idx * 25
            reveal_end = start_pct + 8
            hold_end = start_pct + 22
            fade_end = start_pct + 24.5
            vis_start = f"0%,{hold_end}%{{opacity:1;}}" if idx == 0 else f"0%,{start_pct}%{{opacity:0;}}{start_pct + 0.5}%,{hold_end}%{{opacity:1;}}"
            curt_start = f"0%{{transform:translateX(0px);}}" if idx == 0 else f"0%,{start_pct}%{{transform:translateX(0px);}}"
            curs_start = (
                f"0%{{opacity:1;transform:translateX(0px);}}"
                if idx == 0
                else f"0%,{start_pct}%{{opacity:0;transform:translateX(0px);}}{start_pct + 0.5}%{{opacity:1;transform:translateX(0px);}}"
            )
            role_css_parts.append(
                f"@keyframes roleVis{idx}{{"
                f"{vis_start}"
                f"{fade_end}%,100%{{opacity:0;}}"
                f"}}"
                f"@keyframes curtain{idx}{{"
                f"{curt_start}"
                f"{reveal_end}%,{hold_end}%{{transform:translateX({rw + 4:.1f}px);}}"
                f"100%{{transform:translateX({rw + 4:.1f}px);}}"
                f"}}"
                f"@keyframes cursor{idx}{{"
                f"{curs_start}"
                f"{reveal_end}%,{hold_end}%{{opacity:1;transform:translateX({rw + 6:.1f}px);}}"
                f"{fade_end}%,100%{{opacity:0;transform:translateX({rw + 6:.1f}px);}}"
                f"}}"
                f".role-g-{idx}{{animation:roleVis{idx} 16s linear infinite;}}"
                f".curtain-{idx}{{animation:curtain{idx} 16s steps({steps}) infinite;}}"
                f".cursor-{idx}{{animation:cursor{idx} 16s steps({steps}) infinite;}}"
            )
            extra_cls = " reduced-show" if idx == 0 else " anim-only"
            curtain_cls = f"curtain-{idx} anim-only"
            cursor_cls = f"cursor-{idx} reduced-show" if idx == 0 else f"cursor-{idx} anim-only"
            role_els.append(
                f'<g class="role-g-{idx}{extra_cls}" clip-path="url(#roleClip)">'
                f'{tr.mono_el(r_txt, rx, 192, 18, BUTTER)}'
                f'<rect class="{curtain_cls}" x="{rx:.1f}" y="168" width="{rw + 24:.1f}" height="32" fill="{BG}"/>'
                f'<rect class="{cursor_cls}" x="{rx:.1f}" y="175" width="10" height="20" rx="2" fill="{TANGERINE}"/>'
                f'</g>'
            )
        css += "\n" + "\n".join(role_css_parts)

    # Info lines with small drawn SVG icons
    info_lines = [
        (
            "pin",
            fonts.truncate(data["location"], "bricolage-500", 15.5, max_right_w - 30),
            234,
            TANGERINE,
            f'<path d="M8 1.5a4.5 4.5 0 0 0-4.5 4.5c0 3.3 4.5 8.5 4.5 8.5s4.5-5.2 4.5-8.5A4.5 4.5 0 0 0 8 1.5zm0 6.2a1.7 1.7 0 1 1 0-3.4 1.7 1.7 0 0 1 0 3.4z" fill="{TANGERINE}"/>',
        ),
        (
            "edu",
            fonts.truncate(data["college"], "bricolage-500", 15.5, max_right_w - 30),
            264,
            BUTTER,
            f'<path d="M8 2L1 5.5 8 9l5.5-2.75V11h1.5V5.5L8 2zm-4.5 5.2v3.3C3.5 12.1 5.5 13.3 8 13.3s4.5-1.2 4.5-2.8V7.2L8 9.5 3.5 7.2z" fill="{BUTTER}"/>',
        ),
        (
            "learn",
            fonts.truncate("Learning: " + data["learning"], "bricolage-500", 15.5, max_right_w - 30),
            294,
            SAGE,
            f'<path d="M2.5 3.5L6.5 8l-4 4.5M8 12.5h5.5" stroke="{SAGE}" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round" fill="none"/>',
        ),
    ]
    info_parts = []
    for _id, txt, iy, _col, svg_ic in info_lines:
        info_parts.append(
            f'<g transform="translate({rx:.1f},{iy - 13:.1f})">{svg_ic}</g>'
            f'{tr.text_el(txt, rx + 26, iy, "bricolage-500", 15.5, TEXT)}'
        )

    # 4 metric pills at bottom
    st = data["stats"]
    metrics = [
        ("FOLLOWERS", fmt_num(st["followers"]), TANGERINE),
        ("STARS", fmt_num(st["stars"]), BUTTER),
        ("REPOS", fmt_num(st["repos"]), SAGE),
        ("YEARLY CONTRIBS", fmt_num(st["yearly_contribs"]), BLUSH),
    ]
    pill_w = 176.0
    pill_gap = 17.0
    pill_parts = []
    for i, (lbl, val, acc) in enumerate(metrics):
        px = rx + i * (pill_w + pill_gap)
        py = 334.0
        pill_parts.append(
            f'<rect x="{px:.1f}" y="{py:.1f}" width="{pill_w:.1f}" height="68" rx="12" '
            f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<rect x="{px:.1f}" y="{py + 14:.1f}" width="3.5" height="40" rx="1.75" fill="{acc}"/>'
            f'{tr.text_el(val, px + 18, py + 37, "bricolage-700", 25, TEXT)}'
            f'{tr.mono_el(lbl, px + 18, py + 56, 10.5, MUTED)}'
        )

    body = f"""
    {''.join(halo_parts)}
    <g class="orbit-spin">{''.join(orbit_parts)}</g>
    <circle class="ring-spin" cx="{cx}" cy="{cy}" r="{ring_r}" fill="none" stroke="url(#ringGrad)" stroke-width="4.5" stroke-dasharray="180 28 90 22"/>
    <circle cx="{cx}" cy="{cy}" r="{avatar_r + 2}" fill="{BG}" stroke="{BORDER}" stroke-width="1.5"/>
    <g clip-path="url(#avatarClip)">
      <image class="photo-layer reduced-show" href="{data['avatar_uri']}" x="{cx - avatar_r:.1f}" y="{cy - avatar_r:.1f}" width="{avatar_r * 2:.1f}" height="{avatar_r * 2:.1f}" preserveAspectRatio="xMidYMid slice"/>
      {''.join(tile_parts)}
      {'<rect class="scan-layer anim-only" x="' + f'{cx - avatar_r:.1f}' + '" y="' + f'{cy - avatar_r:.1f}' + '" width="' + f'{avatar_r * 2:.1f}' + '" height="' + f'{avatar_r * 2:.1f}' + '" fill="url(#scanSweep)"/>' if not STATIC else ''}
    </g>
    {status_bubble}
    {prompt_el}
    {badge_el}
    {name_el}
    {''.join(role_els)}
    {''.join(info_parts)}
    {''.join(pill_parts)}
    """

    return svg_wrap(W, H, f"{data['username']} profile header", tr, css, defs, body)


# ---------------------------------------------------------------------------
# Card 2: About as a Chat App (1280 x 580)
# ---------------------------------------------------------------------------


def render_about_chat(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 580
    tr = CharTracker(fonts)
    chat = data["config"]["chat"]

    defs = f"""
    <clipPath id="chatAvatarClip">
      <circle cx="48" cy="36" r="20"/>
    </clipPath>
    """

    css = f"""
    @keyframes dotBounce {{
      0%, 60%, 100% {{ transform: translateY(0px); opacity: 0.45; }}
      30% {{ transform: translateY(-4px); opacity: 1; }}
    }}
    @keyframes onlinePulse {{
      0%, 100% {{ opacity: 1; r: 5; }}
      50% {{ opacity: 0.5; r: 6.5; }}
    }}
    .online-dot {{ animation: onlinePulse 2.4s ease-in-out infinite; }}
    .t-dot-1 {{ animation: dotBounce 1s ease-in-out infinite; }}
    .t-dot-2 {{ animation: dotBounce 1s ease-in-out 0.16s infinite; }}
    .t-dot-3 {{ animation: dotBounce 1s ease-in-out 0.32s infinite; }}
    """

    # Header bar
    header = (
        f'<path d="M18 1 H1262 A17 17 0 0 1 1279 18 V70 H1 V18 A17 17 0 0 1 18 1 Z" fill="{BG_ELEV}"/>'
        f'<line x1="1" y1="70" x2="1279" y2="70" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<image href="{data["avatar_uri"]}" x="28" y="16" width="40" height="40" clip-path="url(#chatAvatarClip)" preserveAspectRatio="xMidYMid slice"/>'
        f'<circle cx="48" cy="36" r="20" fill="none" stroke="{BORDER}" stroke-width="1.5"/>'
        f'<circle class="online-dot" cx="63" cy="50" r="5" fill="{SAGE}" stroke="{BG_ELEV}" stroke-width="2"/>'
        f'{tr.text_el(chat["header_name"], 84, 34, "bricolage-700", 19, TEXT)}'
        f'{tr.mono_el(chat["header_status"], 84, 54, 12.5, SAGE)}'
        f'<rect x="1116" y="23" width="132" height="26" rx="13" fill="{BG_INNER}" stroke="{BORDER}" stroke-width="1"/>'
        f'{tr.mono_el("~/about.chat", 1182, 40, 12, MUTED, anchor="middle")}'
    )

    # 8 alternating bubbles
    msgs = chat["messages"][:8]
    bubble_parts = []
    anim_css = []
    y_cursor = 94.0
    row_h = 58.0

    for i, m in enumerate(msgs):
        side = m["side"]
        txt = fonts.truncate(m["text"], "bricolage-500", 16.5, 680)
        tw = fonts.measure(txt, "bricolage-500", 16.5)
        bw = max(160.0, tw + 40.0)
        bh = 44.0
        by = y_cursor + i * row_h

        if side == "left":
            bx = 40.0
            fill = "#1B1E24"
            stroke = BORDER
            tcol = TEXT
            tx = bx + 20.0
            ty_x = bx
        else:
            bx = W - 40.0 - bw
            fill = TANGERINE
            stroke = TANGERINE
            tcol = DARK_TEXT
            tx = bx + 20.0
            ty_x = W - 40.0 - 76.0

        # Typing indicator timing before bubble pops in on 18s loop
        t_start = round((i * 0.9) / 18.0 * 100.0, 2)
        t_pop = round((i * 0.9 + 0.55) / 18.0 * 100.0, 2)
        b_show = round((i * 0.9 + 0.7) / 18.0 * 100.0, 2)
        loop_end = 92.0

        if not STATIC:
            anim_css.append(
                f"@keyframes typ{i}{{"
                f"0%,{max(0, t_start - 0.5):.2f}%{{opacity:0;}}"
                f"{t_start + 0.4:.2f}%,{t_pop:.2f}%{{opacity:1;}}"
                f"{b_show:.2f}%,100%{{opacity:0;}}"
                f"}}"
                f"@keyframes bub{i}{{"
                f"0%,{t_pop:.2f}%{{opacity:0;transform:translateY(8px) scale(0.97);}}"
                f"{b_show:.2f}%,{loop_end}%{{opacity:1;transform:translateY(0px) scale(1);}}"
                f"97%,100%{{opacity:0;transform:translateY(-4px) scale(0.98);}}"
                f"}}"
                f".typ-{i}{{animation:typ{i} 18s ease-in-out infinite;}}"
                f".bub-{i}{{transform-origin:{bx + bw / 2.0:.1f}px {by + bh / 2.0:.1f}px;animation:bub{i} 18s ease-out infinite;}}"
            )
            # Typing indicator pill
            bubble_parts.append(
                f'<g class="typ-{i} anim-only">'
                f'<rect x="{ty_x:.1f}" y="{by + 4:.1f}" width="76" height="36" rx="18" '
                f'fill="{BG_INNER}" stroke="{BORDER}" stroke-width="1.2"/>'
                f'<circle class="t-dot-1" cx="{ty_x + 24:.1f}" cy="{by + 22:.1f}" r="4" fill="{MUTED}"/>'
                f'<circle class="t-dot-2" cx="{ty_x + 38:.1f}" cy="{by + 22:.1f}" r="4" fill="{MUTED}"/>'
                f'<circle class="t-dot-3" cx="{ty_x + 52:.1f}" cy="{by + 22:.1f}" r="4" fill="{MUTED}"/>'
                f'</g>'
            )

        b_cls = f"bub-{i} reduced-show" if not STATIC else ""
        bubble_parts.append(
            f'<g class="{b_cls}">'
            f'<rect x="{bx:.1f}" y="{by:.1f}" width="{bw:.1f}" height="{bh:.1f}" rx="16" '
            f'fill="{fill}" stroke="{stroke}" stroke-width="1.2"/>'
            f'{tr.text_el(txt, tx, by + 27.5, "bricolage-500", 16.5, tcol)}'
            f'</g>'
        )

    css += "\n" + "\n".join(anim_css)
    body = header + "\n" + "\n".join(bubble_parts)
    return svg_wrap(W, H, "About me chat", tr, css, defs, body)


# ---------------------------------------------------------------------------
# Card 3: Tech Stack — 36 Tools on 3 Tilted 3D Rings (1280 x 510)
# ---------------------------------------------------------------------------


def render_tech_stack(data: dict[str, Any], fonts: FontSuite, icons: dict[str, Any]) -> str:
    W, H = 1280, 510
    tr = CharTracker(fonts)
    rings = data["config"]["tech_rings"][:3]

    defs = f"""
    <radialGradient id="creamBall" cx="34%" cy="30%" r="70%" fx="32%" fy="28%">
      <stop offset="0%" stop-color="#FFFFFF"/>
      <stop offset="52%" stop-color="#F1EAE0"/>
      <stop offset="86%" stop-color="#C9BFB0"/>
      <stop offset="100%" stop-color="#B7AD9E"/>
    </radialGradient>
    <radialGradient id="ballShadow" cx="50%" cy="50%" r="50%">
      <stop offset="0%" stop-color="#000000" stop-opacity="0.55"/>
      <stop offset="100%" stop-color="#000000" stop-opacity="0"/>
    </radialGradient>
    <clipPath id="backHalfClip">
      <rect x="0" y="0" width="{W}" height="275"/>
    </clipPath>
    <clipPath id="frontHalfClip">
      <rect x="0" y="275" width="{W}" height="{H - 275}"/>
    </clipPath>
    """

    css = ""
    header = (
        f'{tr.mono_el("TECH STACK", 40, 44, 12.5, TANGERINE)}'
        f'{tr.text_el("36 Tools in 3D Orbit", 40, 76, "bricolage-700", 26, TEXT)}'
        f'{tr.mono_el("3 tilted rings · alternate spin", 1240, 52, 12, MUTED, anchor="end")}'
    )

    centers_x = [232.0, 640.0, 1048.0]
    cy = 275.0
    rx_ring = 166.0
    ry_ring = 66.0
    tilt_deg = -14.0
    tilt_rad = math.radians(tilt_deg)
    cos_t = math.cos(tilt_rad)
    sin_t = math.sin(tilt_rad)

    def ring_point(cx_r: float, theta: float) -> tuple[float, float]:
        lx = rx_ring * math.cos(theta)
        ly = ry_ring * math.sin(theta)
        x = cx_r + lx * cos_t - ly * sin_t
        y = cy + lx * sin_t + ly * cos_t
        return x, y

    back_spheres = []
    front_spheres = []
    tracks_and_labels = []

    steps = 36
    dur_sec = 20.0

    for r_idx, ring in enumerate(rings):
        cx_r = centers_x[r_idx]
        col = ring["color"]
        items = ring["items"][:12]
        direction = 1 if r_idx % 2 == 0 else -1

        # Ring title above each ring
        tracks_and_labels.append(
            tr.mono_el(ring["title"], cx_r, 120, 12.5, col, anchor="middle")
        )
        # Tilted ellipse track + subtle inner core hub
        tracks_and_labels.append(
            f'<ellipse cx="{cx_r:.1f}" cy="{cy:.1f}" rx="{rx_ring:.1f}" ry="{ry_ring:.1f}" '
            f'transform="rotate({tilt_deg} {cx_r:.1f} {cy:.1f})" '
            f'fill="none" stroke="{col}" stroke-opacity="0.32" stroke-width="1.8" stroke-dasharray="6 5"/>'
        )
        tracks_and_labels.append(
            f'<circle cx="{cx_r:.1f}" cy="{cy:.1f}" r="18" fill="{BG_ELEV}" stroke="{col}" stroke-opacity="0.5" stroke-width="1.5"/>'
            f'<circle cx="{cx_r:.1f}" cy="{cy:.1f}" r="6" fill="{col}"/>'
        )

        # Compact readable tool list strip below each ring
        names = [icons.get(s, {}).get("title", s) for s in items]
        line1 = " · ".join(names[:6])
        line2 = " · ".join(names[6:12])
        tracks_and_labels.append(tr.mono_el(fonts.truncate(line1, "mono-400", 9.6, 396), cx_r, 446, 9.6, MUTED, anchor="middle"))
        tracks_and_labels.append(tr.mono_el(fonts.truncate(line2, "mono-400", 9.6, 396), cx_r, 466, 9.6, MUTED, anchor="middle"))

        for j, slug in enumerate(items):
            base_theta = (j / len(items)) * math.tau
            ic = icons.get(slug, {})
            brand_col = adjust_for_cream_ball(ic.get("hex", "#181A1F"))

            # Static / resting coordinates
            sx, sy = ring_point(cx_r, base_theta)
            depth0 = math.sin(base_theta)  # -1 back, +1 front
            sc0 = 0.72 + 0.36 * ((depth0 + 1.0) / 2.0)
            op0 = 0.44 + 0.56 * ((depth0 + 1.0) / 2.0)

            ball_inner = (
                f'<ellipse cx="0" cy="18" rx="14" ry="5" fill="url(#ballShadow)"/>'
                f'<circle cx="0" cy="0" r="19" fill="url(#creamBall)" stroke="#9A9082" stroke-width="0.9"/>'
                f'<ellipse cx="-6" cy="-7" rx="7.5" ry="4.2" transform="rotate(-28 -6 -7)" fill="#FFFFFF" fill-opacity="0.72"/>'
                f'{icon_svg(icons, slug, 0, 0, 20, brand_col)}'
            )

            if STATIC:
                el = (
                    f'<g transform="translate({sx:.1f},{sy:.1f}) scale({sc0:.3f})" opacity="{op0:.2f}">'
                    f'{ball_inner}</g>'
                )
                if depth0 < 0:
                    back_spheres.append(el)
                else:
                    front_spheres.append(el)
            else:
                trans_vals = []
                scale_vals = []
                op_vals = []
                for k in range(steps + 1):
                    th = base_theta + direction * (k / steps) * math.tau
                    px, py = ring_point(cx_r, th)
                    d = math.sin(th)
                    sc = 0.70 + 0.40 * ((d + 1.0) / 2.0)
                    op = 0.42 + 0.58 * ((d + 1.0) / 2.0)
                    trans_vals.append(f"{px:.1f} {py:.1f}")
                    scale_vals.append(f"{sc:.3f} {sc:.3f}")
                    op_vals.append(f"{op:.2f}")

                t_str = ";".join(trans_vals)
                s_str = ";".join(scale_vals)
                o_str = ";".join(op_vals)

                # Back-half copy (dimmed slightly more behind center) and front-half copy
                # Clipped cleanly at y=275 so balls pass behind center ring/track in back half
                # and in front of center ring/track in front half!
                for layer_list in (back_spheres, front_spheres):
                    layer_list.append(
                        f'<g transform="translate({sx:.1f},{sy:.1f})">'
                        f'<animateTransform attributeName="transform" type="translate" '
                        f'values="{t_str}" dur="{dur_sec}s" repeatCount="indefinite"/>'
                        f'<g transform="scale({sc0:.3f})">'
                        f'<animateTransform attributeName="transform" type="scale" '
                        f'values="{s_str}" dur="{dur_sec}s" repeatCount="indefinite"/>'
                        f'<g opacity="{op0:.2f}">'
                        f'<animate attributeName="opacity" values="{o_str}" dur="{dur_sec}s" repeatCount="indefinite"/>'
                        f'{ball_inner}'
                        f'</g></g></g>'
                    )

    if STATIC:
        body = (
            f"{header}\n"
            f"{''.join(back_spheres)}\n"
            f"{''.join(tracks_and_labels)}\n"
            f"{''.join(front_spheres)}"
        )
    else:
        # Render tracks between backHalfClip and frontHalfClip
        body = (
            f"{header}\n"
            f'<g clip-path="url(#backHalfClip)">{"".join(back_spheres)}</g>\n'
            f"{''.join(tracks_and_labels)}\n"
            f'<g clip-path="url(#frontHalfClip)">{"".join(front_spheres)}</g>'
        )

    return svg_wrap(W, H, "36 Tools in 3D Orbit", tr, css, defs, body)


# ---------------------------------------------------------------------------
# Card 4a: GitHub Stats (630 x 360)
# ---------------------------------------------------------------------------


def _compute_rank(st: dict[str, Any]) -> str:
    score = (
        st["commits"] * 0.45
        + st["prs"] * 4.0
        + st["stars"] * 5.0
        + st["repos"] * 3.0
        + st["followers"] * 4.0
        + st["issues"] * 2.0
    )
    if score >= 900:
        return "S"
    if score >= 500:
        return "A+"
    if score >= 250:
        return "A"
    if score >= 120:
        return "A-"
    if score >= 50:
        return "B+"
    return "B"


def render_stats_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 630, 360
    tr = CharTracker(fonts)
    st = data["stats"]
    rank = _compute_rank(st)

    defs = f"""
    <linearGradient id="goldCoin" x1="15%" y1="10%" x2="85%" y2="90%">
      <stop offset="0%" stop-color="#FFF2B8"/>
      <stop offset="42%" stop-color="{BUTTER}"/>
      <stop offset="78%" stop-color="{TANGERINE}"/>
      <stop offset="100%" stop-color="#B87414"/>
    </linearGradient>
    <linearGradient id="coinShine" x1="0%" y1="0%" x2="100%" y2="100%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="46%" stop-color="#FFFFFF" stop-opacity="0.55"/>
      <stop offset="54%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    """

    css = """
    @keyframes barGrow {
      0% { transform: scaleY(0.18); opacity: 0.85; }
      14%, 88% { transform: scaleY(1); opacity: 1; }
      100% { transform: scaleY(0.18); opacity: 0.85; }
    }
    @keyframes popVal {
      0%, 6% { opacity: 0.25; transform: translateY(6px); }
      16%, 88% { opacity: 1; transform: translateY(0px); }
      100% { opacity: 0.25; transform: translateY(6px); }
    }
    @keyframes coinFlip {
      0%, 72% { transform: scaleX(1); }
      82% { transform: scaleX(0.08); }
      92%, 100% { transform: scaleX(1); }
    }
    .iso-bar { transform-box: fill-box; transform-origin: bottom center; animation: barGrow 8s cubic-bezier(0.22,1,0.36,1) infinite; }
    .iso-val { animation: popVal 8s ease-out infinite; }
    .rank-coin { transform-origin: 515px 198px; animation: coinFlip 6s ease-in-out infinite; }
    """

    badge = ""
    if data["is_sample_stats"]:
        badge = (
            f'<rect x="506" y="24" width="96" height="22" rx="11" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-opacity="0.5" stroke-width="1"/>'
            f'{tr.mono_el("SAMPLE", 554, 39, 10.5, BUTTER, anchor="middle")}'
        )

    header = (
        f'{tr.mono_el("GITHUB STATS", 32, 38, 12, TANGERINE)}'
        f'{tr.text_el("Impact & Activity", 32, 68, "bricolage-700", 24, TEXT)}'
        f"{badge}"
    )

    # Isometric floor grid
    floor_y = 294.0
    floor_lines = [
        f'<polygon points="34,{floor_y} 214,{floor_y - 36} 418,{floor_y - 6} 238,{floor_y + 32}" '
        f'fill="{BG_ELEV}" stroke="{BORDER}" stroke-width="1.2"/>'
    ]
    for g in range(1, 4):
        t = g / 4.0
        lx1 = 34 + (214 - 34) * t
        ly1 = floor_y + (-36) * t
        lx2 = 238 + (418 - 238) * t
        ly2 = (floor_y + 32) + (-38) * t
        floor_lines.append(f'<line x1="{lx1:.1f}" y1="{ly1:.1f}" x2="{lx2:.1f}" y2="{ly2:.1f}" stroke="{BORDER}" stroke-width="0.9" stroke-opacity="0.7"/>')

    # 5 isometric 3D bars (log-scaled)
    bars = [
        ("Commits", st["commits"], TANGERINE),
        ("PRs", st["prs"], BUTTER),
        ("Issues", st["issues"], SAGE),
        ("Stars", st["stars"], BLUSH),
        ("Repos", st["repos"], "#E6DFD3"),
    ]
    max_log = max(math.log1p(v) for _, v, _ in bars) or 1.0
    bar_parts = []
    for idx, (lbl, val, col) in enumerate(bars):
        bx = 78.0 + idx * 72.0
        by = floor_y - idx * 3.0
        h = 26.0 + (math.log1p(val) / max_log) * 145.0
        w_half = 17.0
        iso_dy = 9.0

        top_col = mix_hex(col, "#FFFFFF", 0.22)
        left_col = col
        right_col = mix_hex(col, "#000000", 0.34)

        top_poly = (
            f"{bx:.1f},{by - h - iso_dy:.1f} "
            f"{bx + w_half:.1f},{by - h:.1f} "
            f"{bx:.1f},{by - h + iso_dy:.1f} "
            f"{bx - w_half:.1f},{by - h:.1f}"
        )
        left_poly = (
            f"{bx - w_half:.1f},{by - h:.1f} "
            f"{bx:.1f},{by - h + iso_dy:.1f} "
            f"{bx:.1f},{by + iso_dy:.1f} "
            f"{bx - w_half:.1f},{by:.1f}"
        )
        right_poly = (
            f"{bx:.1f},{by - h + iso_dy:.1f} "
            f"{bx + w_half:.1f},{by - h:.1f} "
            f"{bx + w_half:.1f},{by:.1f} "
            f"{bx:.1f},{by + iso_dy:.1f}"
        )
        delay = idx * 0.12
        bar_cls = "iso-bar reduced-show" if not STATIC else ""
        val_cls = "iso-val reduced-show" if not STATIC else ""
        bar_parts.append(
            f'<g class="{bar_cls}" style="animation-delay:{delay:.2f}s">'
            f'<polygon points="{left_poly}" fill="{left_col}"/>'
            f'<polygon points="{right_poly}" fill="{right_col}"/>'
            f'<polygon points="{top_poly}" fill="{top_col}"/>'
            f'</g>'
            f'<g class="{val_cls}" style="animation-delay:{delay + 0.15:.2f}s">'
            f'{tr.text_el(fmt_num(val), bx, by - h - 18, "bricolage-700", 14, TEXT, anchor="middle")}'
            f'</g>'
            f'{tr.mono_el(lbl, bx, by + 30, 11.5, MUTED, anchor="middle")}'
        )

    # Gold 3D rank coin on right
    coin_cx, coin_cy = 515.0, 198.0
    coin = (
        f'<g class="rank-coin">'
        f'<ellipse cx="{coin_cx}" cy="{coin_cy + 74}" rx="46" ry="9" fill="#000000" fill-opacity="0.45"/>'
        f'<circle cx="{coin_cx + 4}" cy="{coin_cy + 4}" r="64" fill="#9C6214"/>'
        f'<circle cx="{coin_cx}" cy="{coin_cy}" r="64" fill="url(#goldCoin)" stroke="#FFF2B8" stroke-width="2"/>'
        f'<circle cx="{coin_cx}" cy="{coin_cy}" r="53" fill="none" stroke="#8F5710" stroke-width="2" stroke-dasharray="5 4"/>'
        f'<circle cx="{coin_cx}" cy="{coin_cy}" r="47" fill="{BG}" fill-opacity="0.16"/>'
        f'<circle cx="{coin_cx}" cy="{coin_cy}" r="62" fill="url(#coinShine)"/>'
        f'{tr.text_el(rank, coin_cx, coin_cy + 16, "bricolage-800", 48, DARK_TEXT, anchor="middle")}'
        f'</g>'
        f'{tr.mono_el("PROFILE RANK", coin_cx, 294, 11, MUTED, anchor="middle")}'
    )

    body = header + "\n" + "".join(floor_lines) + "\n" + "".join(bar_parts) + "\n" + coin
    return svg_wrap(W, H, "GitHub Stats", tr, css, defs, body)


# ---------------------------------------------------------------------------
# Card 4b: Most Used Languages — Tilted 3D Donut (630 x 360)
# ---------------------------------------------------------------------------


def _donut_slice_paths(
    cx: float, cy: float, rx: float, ry: float, irx: float, iry: float, dz: float, a0: float, a1: float
) -> tuple[str, str | None]:
    """Build top face path and optional extruded front outer wall path for a tilted 3D donut slice."""
    large = 1 if (a1 - a0) > math.pi else 0
    x0o, y0o = cx + rx * math.cos(a0), cy + ry * math.sin(a0)
    x1o, y1o = cx + rx * math.cos(a1), cy + ry * math.sin(a1)
    x1i, y1i = cx + irx * math.cos(a1), cy + iry * math.sin(a1)
    x0i, y0i = cx + irx * math.cos(a0), cy + iry * math.sin(a0)

    top_d = (
        f"M {x0o:.2f} {y0o:.2f} "
        f"A {rx:.2f} {ry:.2f} 0 {large} 1 {x1o:.2f} {y1o:.2f} "
        f"L {x1i:.2f} {y1i:.2f} "
        f"A {irx:.2f} {iry:.2f} 0 {large} 0 {x0i:.2f} {y0i:.2f} Z"
    )

    # Outer front wall exists on portion of [a0, a1] intersecting [0, pi] (sin >= 0)
    wall_d = None
    fa0 = max(a0, 0.0)
    fa1 = min(a1, math.pi)
    if fa1 > fa0 + 0.01:
        wx0, wy0 = cx + rx * math.cos(fa0), cy + ry * math.sin(fa0)
        wx1, wy1 = cx + rx * math.cos(fa1), cy + ry * math.sin(fa1)
        wlarge = 1 if (fa1 - fa0) > math.pi else 0
        wall_d = (
            f"M {wx0:.2f} {wy0:.2f} "
            f"A {rx:.2f} {ry:.2f} 0 {wlarge} 1 {wx1:.2f} {wy1:.2f} "
            f"L {wx1:.2f} {wy1 + dz:.2f} "
            f"A {rx:.2f} {ry:.2f} 0 {wlarge} 0 {wx0:.2f} {wy0 + dz:.2f} Z"
        )
    return top_d, wall_d


def render_languages_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 630, 360
    tr = CharTracker(fonts)
    langs = data["languages"][:5]

    css = """
    @keyframes sliceDrop {
      0% { opacity: 0.65; transform: translateY(-18px); }
      14%, 88% { opacity: 1; transform: translateY(0px); }
      100% { opacity: 0.65; transform: translateY(-18px); }
    }
    @keyframes topLift {
      0%, 28%, 100% { transform: translateY(0px); }
      48%, 72% { transform: translateY(-11px); }
    }
    .slice-drop { animation: sliceDrop 8s cubic-bezier(0.22,1,0.36,1) infinite; }
    .top-slice { animation: topLift 6s ease-in-out infinite; }
    """

    badge = ""
    if data["is_sample_stats"]:
        badge = (
            f'<rect x="506" y="24" width="96" height="22" rx="11" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-opacity="0.5" stroke-width="1"/>'
            f'{tr.mono_el("SAMPLE", 554, 39, 10.5, BUTTER, anchor="middle")}'
        )

    header = (
        f'{tr.mono_el("MOST USED LANGUAGES", 32, 38, 12, BUTTER)}'
        f'{tr.text_el("Codebase Breakdown", 32, 68, "bricolage-700", 24, TEXT)}'
        f"{badge}"
    )

    cx, cy = 195.0, 205.0
    rx, ry = 132.0, 74.0
    irx, iry = 62.0, 35.0
    dz = 24.0

    total_pct = sum(l["pct"] for l in langs) or 100.0
    # Start front-right so top slice sits nicely in the front-facing arc
    cur_a = 0.15
    slices_meta = []
    for i, lang in enumerate(langs):
        span = (lang["pct"] / total_pct) * math.tau
        a0 = cur_a
        a1 = cur_a + span
        cur_a = a1
        # Split across 0..2pi boundaries for accurate front-wall calculation
        mid_y = math.sin((a0 + a1) / 2.0)
        slices_meta.append((mid_y, i, lang, a0, a1))

    # Draw back slices first, front slices last (painter's order)
    slices_meta.sort(key=lambda item: item[0])
    slice_parts = []
    for _mid, i, lang, a0, a1 in slices_meta:
        # Normalize segments across [0, 2pi] so wall logic catches [0, pi]
        seg_a0 = a0 % math.tau
        seg_a1 = seg_a0 + (a1 - a0)
        top_d, wall_d = _donut_slice_paths(cx, cy, rx, ry, irx, iry, dz, seg_a0, min(seg_a1, math.tau))
        wall2_d = None
        if seg_a1 > math.tau:
            _, wall2_d = _donut_slice_paths(cx, cy, rx, ry, irx, iry, dz, 0.0, seg_a1 - math.tau)
            # Combine top over full range (already handled by seg_a0..seg_a1)
            top_d, _ = _donut_slice_paths(cx, cy, rx, ry, irx, iry, dz, seg_a0, seg_a1)

        wall_col = mix_hex(lang["color"], "#000000", 0.36)
        cls = "top-slice reduced-show" if (i == 0 and not STATIC) else ("slice-drop reduced-show" if not STATIC else "")
        style = f' style="animation-delay:{i * 0.12:.2f}s"' if (i > 0 and not STATIC) else ""
        wall_svg = f'<path d="{wall_d}" fill="{wall_col}"/>' if wall_d else ""
        wall2_svg = f'<path d="{wall2_d}" fill="{wall_col}"/>' if wall2_d else ""
        slice_parts.append(
            f'<g class="{cls}"{style}>'
            f"{wall_svg}{wall2_svg}"
            f'<path d="{top_d}" fill="{lang["color"]}" stroke="{BG}" stroke-width="1.5"/>'
            f"</g>"
        )

    # Right-side percentage legend
    legend_parts = []
    lx = 368.0
    for i, lang in enumerate(langs):
        ly = 114.0 + i * 44.0
        name_txt = fonts.truncate(lang["name"], "bricolage-500", 15, 145)
        pct_txt = f"{lang['pct']:.1f}%"
        bar_w = max(8.0, (lang["pct"] / 100.0) * 224.0)
        legend_parts.append(
            f'<circle cx="{lx + 6}" cy="{ly - 5}" r="5.5" fill="{lang["color"]}"/>'
            f'{tr.text_el(name_txt, lx + 20, ly, "bricolage-500", 15, TEXT)}'
            f'{tr.mono_el(pct_txt, 594, ly, 13.5, MUTED, anchor="end")}'
            f'<rect x="{lx}" y="{ly + 10}" width="226" height="5" rx="2.5" fill="{BG_INNER}"/>'
            f'<rect x="{lx}" y="{ly + 10}" width="{bar_w:.1f}" height="5" rx="2.5" fill="{lang["color"]}"/>'
        )

    body = (
        f"{header}\n"
        f'<ellipse cx="{cx}" cy="{cy + dz + 10}" rx="{rx * 0.92:.1f}" ry="{ry * 0.88:.1f}" fill="#000000" fill-opacity="0.38"/>\n'
        f"{''.join(slice_parts)}\n"
        f"{''.join(legend_parts)}"
    )
    return svg_wrap(W, H, "Most Used Languages", tr, css, "", body)


# ---------------------------------------------------------------------------
# Card 5: Streak Card (1280 x 240)
# ---------------------------------------------------------------------------


def render_streak_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 240
    tr = CharTracker(fonts)
    st = data["streaks"]

    circ = 2.0 * math.pi * 68.0
    streak_ratio = min(1.0, max(0.08, st["current"] / max(30, st["longest"] or 30)))
    dash_target = circ * (1.0 - streak_ratio)

    css = f"""
    @keyframes ringDraw {{
      0% {{ stroke-dashoffset: {circ:.1f}; }}
      100% {{ stroke-dashoffset: {dash_target:.1f}; }}
    }}
    @keyframes flameFlicker {{
      0%, 100% {{ transform: scale(1) rotate(0deg); }}
      35% {{ transform: scale(1.08, 1.12) rotate(-3deg); }}
      70% {{ transform: scale(0.96, 1.05) rotate(3deg); }}
    }}
    .streak-ring {{ animation: ringDraw 1.4s ease-out forwards; }}
    .flame-anim {{ transform-origin: 640px 50px; animation: flameFlicker 1.8s ease-in-out infinite; }}
    """

    dividers = (
        f'<line x1="426" y1="34" x2="426" y2="206" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<line x1="854" y1="34" x2="854" y2="206" stroke="{BORDER}" stroke-width="1.2"/>'
    )

    sample_tag = ""
    if data["is_sample_stats"]:
        sample_tag = (
            f'<rect x="1158" y="18" width="96" height="22" rx="11" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-opacity="0.5" stroke-width="1"/>'
            f'{tr.mono_el("SAMPLE", 1206, 33, 10.5, BUTTER, anchor="middle")}'
        )

    left = (
        f'{tr.text_el(fmt_num(st["total"]), 213, 108, "bricolage-800", 52, TEXT, anchor="middle")}'
        f'{tr.mono_el("TOTAL CONTRIBUTIONS", 213, 142, 12.5, TANGERINE, anchor="middle")}'
        f'{tr.mono_el(fonts.truncate(st["calendar_range"], "mono-400", 12, 360), 213, 174, 12, MUTED, anchor="middle")}'
    )

    # Center: Current streak + progress ring + animated flame
    dash_now = dash_target if STATIC else dash_target
    ring_cls = "streak-ring" if not STATIC else ""
    flame_cls = "flame-anim" if not STATIC else ""
    center = (
        f'<circle cx="640" cy="116" r="68" fill="none" stroke="{BG_INNER}" stroke-width="7"/>'
        f'<circle class="{ring_cls}" cx="640" cy="116" r="68" fill="none" stroke="{TANGERINE}" stroke-width="7" '
        f'stroke-linecap="round" stroke-dasharray="{circ:.1f}" stroke-dashoffset="{dash_now:.1f}" '
        f'transform="rotate(-90 640 116)"/>'
        f'<circle cx="640" cy="48" r="17" fill="{BG}" stroke="{BORDER}" stroke-width="1.2"/>'
        f'<g class="{flame_cls}">'
        f'<path d="M640 34 C645 41 649 46 649 52 A9 9 0 1 1 631 52 C631 46 635 42 637 39 C637 42 639 44 640 44 C640 40 640 37 640 34 Z" fill="{TANGERINE}"/>'
        f'<path d="M640 43 C643 47 644 50 644 53 A4 4 0 1 1 636 53 C636 50 638 47 640 43 Z" fill="{BUTTER}"/>'
        f'</g>'
        f'{tr.text_el(str(st["current"]), 640, 128, "bricolage-800", 48, TANGERINE, anchor="middle")}'
        f'{tr.mono_el("CURRENT STREAK", 640, 152, 11.5, TEXT, anchor="middle")}'
        f'{tr.mono_el(fonts.truncate(st["current_range"], "mono-400", 12, 360), 640, 214, 12, MUTED, anchor="middle")}'
    )

    right = (
        f'{tr.text_el(str(st["longest"]), 1067, 108, "bricolage-800", 52, SAGE, anchor="middle")}'
        f'{tr.mono_el("LONGEST STREAK", 1067, 142, 12.5, SAGE, anchor="middle")}'
        f'{tr.mono_el(fonts.truncate(st["longest_range"], "mono-400", 12, 360), 1067, 174, 12, MUTED, anchor="middle")}'
    )

    body = dividers + sample_tag + left + center + right
    return svg_wrap(W, H, "GitHub Contribution Streak", tr, css, "", body)


# ---------------------------------------------------------------------------
# Card 6: Contribution Tetris (1280 x 415)
# ---------------------------------------------------------------------------


def render_tetris_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 415
    tr = CharTracker(fonts)
    days = data["calendar"]

    # Group into up to 53 week columns
    weeks: list[list[dict[str, Any]]] = []
    cur_week: list[dict[str, Any]] = []
    for d in days:
        wd = d["weekday"]  # 0=Sun..6=Sat
        if wd == 0 and cur_week:
            weeks.append(cur_week)
            cur_week = []
        cur_week.append(d)
    if cur_week:
        weeks.append(cur_week)
    weeks = weeks[-53:]
    n_cols = len(weeks)

    grid_x = 72.0
    grid_y = 148.0
    cell = 17.0
    step = 21.8
    max_cnt = max((d["contributionCount"] for w in weeks for d in w), default=1)
    total_cnt = sum(d["contributionCount"] for w in weeks for d in w)

    # Find busiest day & today
    busiest = max((d for w in weeks for d in w), key=lambda d: d["contributionCount"], default={"date": "", "contributionCount": 0})
    busiest_pos = (0, 0)
    today_pos = (n_cols - 1, len(weeks[-1]) - 1 if weeks else 0)

    for c, w in enumerate(weeks):
        for d in w:
            r = d["weekday"]
            if d["date"] == busiest["date"]:
                busiest_pos = (c, r)

    # Light sweep mask across the grid
    grid_w = n_cols * step
    grid_h = 7 * step
    defs = f"""
    <linearGradient id="tetrisSweepGrad" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="42%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="50%" stop-color="#FFFFFF" stop-opacity="0.72"/>
      <stop offset="58%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    <clipPath id="gridClip">
      <rect x="{grid_x - 2}" y="{grid_y - 2}" width="{grid_w + 4:.1f}" height="{grid_h + 4:.1f}" rx="4"/>
    </clipPath>
    <mask id="tetrisMask">
      <rect x="0" y="0" width="{W}" height="{H}" fill="#000000"/>
    """

    # Build cells + add rects to mask
    cell_els = []
    mask_rects = []
    for c, w in enumerate(weeks):
        for d in w:
            r = d["weekday"]
            x = grid_x + c * step
            y = grid_y + r * step
            col = heat_color(d["contributionCount"], max_cnt)
            delay = round(c * 0.13 + (6 - r) * 0.018, 3)
            cx_cell = x + cell / 2.0
            cy_cell = y + cell / 2.0
            cls = "t-cell reduced-show" if not STATIC else ""
            cell_els.append(
                f'<rect class="{cls}" x="{x:.1f}" y="{y:.1f}" width="{cell}" height="{cell}" rx="3.2" '
                f'fill="{col}" style="transform-origin:{cx_cell:.1f}px {cy_cell:.1f}px;animation-delay:{delay}s"/>'
            )
            mask_rects.append(f'<rect x="{x:.1f}" y="{y:.1f}" width="{cell}" height="{cell}" rx="3.2" fill="#FFFFFF"/>')

    defs += "\n".join(mask_rects) + "\n</mask>"

    # 16s loop keyframes: drop in (0..55%), hold (55..82%), swell & vanish (82..96%)
    crane_start_x = grid_x + cell / 2.0
    crane_end_x = grid_x + (n_cols - 1) * step + cell / 2.0
    css = f"""
    @keyframes tetrisDrop {{
      0% {{ opacity: 0; transform: translateY(-48px) scale(0.92); }}
      8% {{ opacity: 1; transform: translateY(3px) scale(1.03); }}
      12%, 82% {{ opacity: 1; transform: translateY(0px) scale(1); }}
      90% {{ opacity: 0.7; transform: scale(1.25); }}
      95%, 100% {{ opacity: 0; transform: scale(0.2); }}
    }}
    @keyframes craneRide {{
      0% {{ transform: translateX({crane_start_x:.1f}px); opacity: 1; }}
      46% {{ transform: translateX({crane_end_x:.1f}px); opacity: 1; }}
      52%, 84% {{ transform: translateX({crane_end_x:.1f}px); opacity: 0.35; }}
      95%, 100% {{ transform: translateX({crane_start_x:.1f}px); opacity: 1; }}
    }}
    @keyframes sweepMask {{
      0%, 54% {{ transform: translateX(-320px); opacity: 0; }}
      58% {{ opacity: 1; }}
      78% {{ transform: translateX({grid_w + 320:.1f}px); opacity: 1; }}
      82%, 100% {{ transform: translateX({grid_w + 320:.1f}px); opacity: 0; }}
    }}
    @keyframes todayPulse {{
      0%, 100% {{ opacity: 1; transform: scale(1); }}
      50% {{ opacity: 0.35; transform: scale(1.3); }}
    }}
    .t-cell {{ animation: tetrisDrop 16s cubic-bezier(0.2,0.85,0.3,1) infinite; }}
    .crane-g {{ animation: craneRide 16s linear infinite; }}
    .sweep-bar {{ animation: sweepMask 16s ease-in-out infinite; }}
    .today-ring {{ transform-box: fill-box; transform-origin: center; animation: todayPulse 1.8s ease-in-out infinite; }}
    """

    # Title + legend
    sub_label = f"{fmt_num(total_cnt)} contributions" + (" (Sample)" if data["is_sample_stats"] else "")
    header = (
        f'{tr.mono_el("CONTRIBUTION TETRIS", 40, 42, 12, TANGERINE)}'
        f'{tr.text_el("53 Weeks of Activity", 40, 72, "bricolage-700", 24, TEXT)}'
        f'{tr.mono_el(sub_label, 960, 62, 12.5, MUTED, anchor="end")}'
        f'{tr.mono_el("Less", 1018, 62, 11, MUTED, anchor="end")}'
    )
    legend_swatches = [
        f'<rect x="{1028 + i * 21}" y="49" width="15" height="15" rx="3" fill="{c}"/>'
        for i, c in enumerate(HEAT_SCALE)
    ]
    header += "".join(legend_swatches) + tr.mono_el("More", 1160, 62, 11, MUTED)

    # Overhead gantry rail + crane
    rail_y = 96.0
    gantry = (
        f'<line x1="{grid_x - 8:.1f}" y1="{rail_y}" x2="{grid_x + grid_w + 8:.1f}" y2="{rail_y}" stroke="#353A42" stroke-width="4" stroke-linecap="round"/>'
        f'<line x1="{grid_x - 8:.1f}" y1="{rail_y + 5}" x2="{grid_x + grid_w + 8:.1f}" y2="{rail_y + 5}" stroke="{BORDER}" stroke-width="1.5"/>'
    )
    if not STATIC:
        gantry += (
            f'<g class="crane-g anim-only">'
            f'<rect x="-18" y="{rail_y - 9}" width="36" height="16" rx="4" fill="{BUTTER}" stroke="{DARK_TEXT}" stroke-width="1.2"/>'
            f'<circle cx="-10" cy="{rail_y + 6}" r="3.5" fill="{DARK_TEXT}"/>'
            f'<circle cx="10" cy="{rail_y + 6}" r="3.5" fill="{DARK_TEXT}"/>'
            f'<line x1="0" y1="{rail_y + 7}" x2="0" y2="{rail_y + 24}" stroke="{MUTED}" stroke-width="1.8"/>'
            f'<path d="M-8 {rail_y + 24} L0 {rail_y + 19} L8 {rail_y + 24} L6 {rail_y + 31} M-8 {rail_y + 24} L-6 {rail_y + 31}" fill="none" stroke="{BUTTER}" stroke-width="1.8" stroke-linecap="round"/>'
            f'<rect x="-6.5" y="{rail_y + 27}" width="13" height="13" rx="2.5" fill="{TANGERINE}"/>'
            f'</g>'
        )

    # Weekday labels (left) + Month labels (below grid so zero collision with gantry!)
    labels_parts = []
    for wd_idx, wd_lbl in [(1, "Mon"), (3, "Wed"), (5, "Fri")]:
        ly = grid_y + wd_idx * step + 12.5
        labels_parts.append(tr.mono_el(wd_lbl, 34, ly, 11, MUTED))

    last_month = None
    last_mx = -999.0
    for c, w in enumerate(weeks):
        m_lbl = dt.date.fromisoformat(w[0]["date"]).strftime("%b")
        mx = grid_x + c * step
        if m_lbl != last_month and (mx - last_mx) >= 42.0:
            labels_parts.append(tr.mono_el(m_lbl, mx, grid_y + grid_h + 22, 11, MUTED))
            last_month = m_lbl
            last_mx = mx

    # Today pulsing indicator
    tc, tr_row = today_pos
    tx = grid_x + tc * step
    ty = grid_y + tr_row * step
    today_ring = (
        f'<rect class="today-ring" x="{tx - 2.5:.1f}" y="{ty - 2.5:.1f}" width="{cell + 5}" height="{cell + 5}" '
        f'rx="4.5" fill="none" stroke="{BUTTER}" stroke-width="1.8"/>'
    )

    # Busiest day tooltip (smart clamping so it never clips)
    bc, br = busiest_pos
    bx_c = grid_x + bc * step + cell / 2.0
    by_c = grid_y + br * step
    tip_txt = f"Peak: {busiest['contributionCount']} on {busiest['date']}"
    tip_w = fonts.measure(tip_txt, "mono-400", 11) + 20.0
    tip_x = max(grid_x, min(W - 40.0 - tip_w, bx_c - tip_w / 2.0))
    tip_y = grid_y + grid_h + 40.0
    tooltip = (
        f'<line x1="{bx_c:.1f}" y1="{by_c + cell + 2:.1f}" x2="{bx_c:.1f}" y2="{tip_y:.1f}" stroke="{TANGERINE}" stroke-width="1.2" stroke-dasharray="3 3"/>'
        f'<rect x="{tip_x:.1f}" y="{tip_y:.1f}" width="{tip_w:.1f}" height="24" rx="6" fill="{BG_ELEV}" stroke="{TANGERINE}" stroke-width="1.2"/>'
        f'{tr.mono_el(tip_txt, tip_x + tip_w / 2.0, tip_y + 15.5, 11, TEXT, anchor="middle")}'
    )

    sweep_el = ""
    if not STATIC:
        sweep_el = (
            f'<g mask="url(#tetrisMask)">'
            f'<rect class="sweep-bar anim-only" x="{grid_x:.1f}" y="{grid_y - 10:.1f}" width="220" height="{grid_h + 20:.1f}" fill="url(#tetrisSweepGrad)"/>'
            f'</g>'
        )

    body = (
        header
        + gantry
        + "".join(labels_parts)
        + "".join(cell_els)
        + today_ring
        + sweep_el
        + tooltip
    )
    return svg_wrap(W, H, "Contribution Tetris 53x7 grid", tr, css, defs, body)


# ---------------------------------------------------------------------------
# Card 7: Contribution Activity Last 60 Days — 3D Extruded Ribbon (1280 x 360)
# ---------------------------------------------------------------------------


def render_activity_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 360
    tr = CharTracker(fonts)
    last60 = data["calendar"][-60:]
    if len(last60) < 2:
        last60 = _generate_sample_calendar(data["username"])[-60:]

    vals = [d["contributionCount"] for d in last60]
    max_v = max(vals) or 1
    peak_idx = vals.index(max(vals))

    x0, x1 = 76.0, 1188.0
    base_y = 292.0
    max_h = 132.0
    iso_dx = 34.0
    iso_dy = -24.0
    n = len(vals)

    front_pts = []
    back_pts = []
    for i, v in enumerate(vals):
        px = x0 + (i / (n - 1)) * (x1 - x0)
        py = base_y - (v / max_v) * max_h
        front_pts.append((px, py))
        back_pts.append((px + iso_dx, py + iso_dy))

    defs = f"""
    <linearGradient id="ribbonFront" x1="0%" y1="0%" x2="0%" y2="100%">
      <stop offset="0%" stop-color="{TANGERINE}" stop-opacity="0.92"/>
      <stop offset="65%" stop-color="{TANGERINE}" stop-opacity="0.32"/>
      <stop offset="100%" stop-color="{BG}" stop-opacity="0.08"/>
    </linearGradient>
    """

    css = """
    @keyframes ribbonRise {
      0% { opacity: 0.75; transform: scaleY(0.18); }
      16%, 90% { opacity: 1; transform: scaleY(1); }
      100% { opacity: 0.75; transform: scaleY(0.18); }
    }
    .ribbon-g { transform-origin: 640px 292px; animation: ribbonRise 10s cubic-bezier(0.22,1,0.36,1) infinite; }
    """

    badge = ""
    if data["is_sample_stats"]:
        badge = (
            f'<rect x="1144" y="26" width="96" height="22" rx="11" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-opacity="0.5" stroke-width="1"/>'
            f'{tr.mono_el("SAMPLE", 1192, 41, 10.5, BUTTER, anchor="middle")}'
        )

    header = (
        f'{tr.mono_el("CONTRIBUTION ACTIVITY", 40, 42, 12, BUTTER)}'
        f'{tr.text_el("Last 60 Days · 3D Extruded Ribbon", 40, 72, "bricolage-700", 24, TEXT)}'
        f"{badge}"
    )

    # Isometric floor grid
    floor = []
    for row in range(4):
        t = row / 3.0
        fy1 = base_y + iso_dy * t
        fx1 = x0 + iso_dx * t
        fx2 = x1 + iso_dx * t
        floor.append(f'<line x1="{fx1:.1f}" y1="{fy1:.1f}" x2="{fx2:.1f}" y2="{fy1:.1f}" stroke="{BORDER}" stroke-width="1"/>')
    for col in range(0, 11):
        t = col / 10.0
        fx = x0 + t * (x1 - x0)
        floor.append(f'<line x1="{fx:.1f}" y1="{base_y:.1f}" x2="{fx + iso_dx:.1f}" y2="{base_y + iso_dy:.1f}" stroke="{BORDER}" stroke-width="1"/>')

    # Roof quads shaded butter -> tangerine by height
    roof_quads = []
    for i in range(n - 1):
        h_norm = ((vals[i] + vals[i + 1]) * 0.5) / max_v
        q_col = mix_hex(TANGERINE, BUTTER, h_norm)
        p1, p2 = front_pts[i], front_pts[i + 1]
        p3, p4 = back_pts[i + 1], back_pts[i]
        pts = f"{p1[0]:.1f},{p1[1]:.1f} {p2[0]:.1f},{p2[1]:.1f} {p3[0]:.1f},{p3[1]:.1f} {p4[0]:.1f},{p4[1]:.1f}"
        roof_quads.append(f'<polygon points="{pts}" fill="{q_col}" stroke="{q_col}" stroke-width="0.6"/>')

    # Front extruded wall
    front_wall_pts = " ".join(f"{px:.1f},{py:.1f}" for px, py in front_pts)
    front_wall_pts += f" {x1:.1f},{base_y:.1f} {x0:.1f},{base_y:.1f}"
    ridge_path_d = "M " + " L ".join(f"{px:.1f} {py:.1f}" for px, py in front_pts)

    # Peak tag
    pk_x, pk_y = front_pts[peak_idx]
    pk_txt = f"Peak: {vals[peak_idx]} ({last60[peak_idx]['date'][5:]})"
    pk_w = fonts.measure(pk_txt, "mono-400", 11) + 20.0
    pk_box_x = max(40.0, min(W - 40.0 - pk_w, pk_x - pk_w / 2.0))
    pk_box_y = max(78.0, pk_y - 58.0)
    peak_tag = (
        f'<line x1="{pk_x:.1f}" y1="{pk_y:.1f}" x2="{pk_x:.1f}" y2="{pk_box_y + 24:.1f}" stroke="{BUTTER}" stroke-width="1.2" stroke-dasharray="3 3"/>'
        f'<rect x="{pk_box_x:.1f}" y="{pk_box_y:.1f}" width="{pk_w:.1f}" height="24" rx="6" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-width="1.2"/>'
        f'{tr.mono_el(pk_txt, pk_box_x + pk_w / 2.0, pk_box_y + 15.5, 11, BUTTER, anchor="middle")}'
    )

    # Dot riding the ridge via animateMotion
    rider = ""
    if not STATIC:
        rider = (
            f'<circle r="6" fill="{BUTTER}" stroke="{BG}" stroke-width="2">'
            f'<animateMotion dur="7s" repeatCount="indefinite" path="{ridge_path_d}"/>'
            f'</circle>'
        )
    else:
        rider = f'<circle cx="{pk_x:.1f}" cy="{pk_y:.1f}" r="6" fill="{BUTTER}" stroke="{BG}" stroke-width="2"/>'

    # Date axis labels
    axis_labels = (
        tr.mono_el(last60[0]["date"], x0, 324, 11, MUTED)
        + tr.mono_el(last60[n // 2]["date"], (x0 + x1) / 2.0, 324, 11, MUTED, anchor="middle")
        + tr.mono_el(last60[-1]["date"], x1, 324, 11, MUTED, anchor="end")
    )

    rib_cls = "ribbon-g reduced-show" if not STATIC else ""
    body = (
        header
        + "".join(floor)
        + f'<g class="{rib_cls}">'
        + f'<polygon points="{front_wall_pts}" fill="url(#ribbonFront)"/>'
        + "".join(roof_quads)
        + f'<path d="{ridge_path_d}" fill="none" stroke="{BUTTER}" stroke-width="2.2"/>'
        + rider
        + peak_tag
        + "</g>"
        + axis_labels
    )
    return svg_wrap(W, H, "60-day contribution activity 3D ribbon", tr, css, defs, body)


# ---------------------------------------------------------------------------
# Card 8: Trophy Cabinet — 7 Auto-Ranked 3D Metal Trophies (1280 x 350)
# ---------------------------------------------------------------------------


def _trophy_rank(val: int, thresholds: tuple[int, int, int]) -> tuple[str, str, float, int]:
    """Return (tier_name, rank_letter, progress_0_1, next_target)."""
    bronze, silver, gold = thresholds
    if val >= gold:
        return "GOLD", "S", 1.0, gold
    if val >= silver:
        return "SILVER", "A", max(0.15, (val - silver) / max(1, gold - silver)), gold
    if val >= bronze:
        return "BRONZE", "B", max(0.12, (val - bronze) / max(1, silver - bronze)), silver
    return "BRONZE", "C", max(0.06, val / max(1, bronze)), bronze


def render_trophies_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 350
    tr = CharTracker(fonts)
    st = data["stats"]

    specs = [
        ("Commits", st["commits"], (50, 250, 800)),
        ("Stars", st["stars"], (5, 25, 100)),
        ("PRs", st["prs"], (5, 20, 60)),
        ("Repos", st["repos"], (5, 15, 40)),
        ("Followers", st["followers"], (5, 25, 100)),
        ("Issues", st["issues"], (5, 20, 50)),
        ("Years", st["years"], (1, 3, 5)),
    ]

    tier_palettes = {
        "GOLD": ("#FFF0B8", BUTTER, "#A86B14", BUTTER),
        "SILVER": ("#F5F7FA", "#C8D0DC", "#68707D", "#D6DCE6"),
        "BRONZE": ("#FFD6B8", "#D98B5F", "#7D4424", TANGERINE),
    }

    defs_parts = [
        f'<linearGradient id="spotCone" x1="0%" y1="0%" x2="0%" y2="100%">'
        f'<stop offset="0%" stop-color="#FFFFFF" stop-opacity="0.16"/>'
        f'<stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>'
        f'</linearGradient>'
    ]
    for tname, (c_hi, c_mid, c_lo, _acc) in tier_palettes.items():
        if STATIC:
            anim_x = ""
        else:
            anim_x = '<animate attributeName="x1" values="-40%;60%;-40%" dur="5.5s" repeatCount="indefinite"/><animate attributeName="x2" values="60%;160%;60%" dur="5.5s" repeatCount="indefinite"/>'
        defs_parts.append(
            f'<linearGradient id="metal_{tname}" x1="0%" y1="0%" x2="100%" y2="0%">'
            f'<stop offset="0%" stop-color="{c_lo}"/>'
            f'<stop offset="32%" stop-color="{c_mid}"/>'
            f'<stop offset="50%" stop-color="{c_hi}"/>'
            f'<stop offset="72%" stop-color="{c_mid}"/>'
            f'<stop offset="100%" stop-color="{c_lo}"/>'
            f'{anim_x}'
            f'</linearGradient>'
        )

    css = """
    @keyframes trophyFloat {
      0%, 100% { transform: translateY(0px); }
      50% { transform: translateY(-6px); }
    }
    .trophy-float { animation: trophyFloat 4s ease-in-out infinite; }
    """

    badge = ""
    if data["is_sample_stats"]:
        badge = (
            f'<rect x="1144" y="24" width="96" height="22" rx="11" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-opacity="0.5" stroke-width="1"/>'
            f'{tr.mono_el("SAMPLE", 1192, 39, 10.5, BUTTER, anchor="middle")}'
        )

    header = (
        f'{tr.mono_el("TROPHY CABINET", 40, 42, 12, TANGERINE)}'
        f'{tr.text_el("7 Auto-Ranked Developer Milestones", 40, 72, "bricolage-700", 24, TEXT)}'
        f"{badge}"
    )

    items_svg = []
    start_x = 114.0
    step_x = 175.0
    for i, (label, val, thresh) in enumerate(specs):
        cx = start_x + i * step_x
        tier, rank_ltr, prog, next_t = _trophy_rank(val, thresh)
        _hi, _mid, _lo, acc = tier_palettes[tier]
        grad_id = f"metal_{tier}"

        # Spotlight cone
        spot = f'<polygon points="{cx - 26},84 {cx + 26},84 {cx + 62},232 {cx - 62},232" fill="url(#spotCone)"/>'

        # 3D Pedestal
        pedestal = (
            f'<ellipse cx="{cx}" cy="242" rx="46" ry="11" fill="#1F2329" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<path d="M{cx - 46} 242 L{cx - 46} 260 A46 11 0 0 0 {cx + 46} 260 L{cx + 46} 242 A46 11 0 0 1 {cx - 46} 242 Z" fill="#16181D" stroke="{BORDER}" stroke-width="1.2"/>'
            f'<ellipse cx="{cx}" cy="242" rx="34" ry="7" fill="{acc}" fill-opacity="0.18"/>'
        )

        # Floating 3D Trophy Cup
        fl_cls = "trophy-float" if not STATIC else ""
        fl_style = f' style="animation-delay:{i * 0.35:.2f}s"' if not STATIC else ""
        cup = (
            f'<g class="{fl_cls}"{fl_style}>'
            # Handles
            f'<path d="M{cx - 25} 136 C{cx - 43} 136 {cx - 43} 166 {cx - 22} 168" fill="none" stroke="url(#{grad_id})" stroke-width="4.5" stroke-linecap="round"/>'
            f'<path d="M{cx + 25} 136 C{cx + 43} 136 {cx + 43} 166 {cx + 22} 168" fill="none" stroke="url(#{grad_id})" stroke-width="4.5" stroke-linecap="round"/>'
            # Cup body
            f'<path d="M{cx - 28} 126 H{cx + 28} L{cx + 22} 170 C{cx + 18} 188 {cx + 7} 194 {cx + 6} 204 H{cx - 6} C{cx - 7} 194 {cx - 18} 188 {cx - 22} 170 Z" fill="url(#{grad_id})"/>'
            # Rim ellipse
            f'<ellipse cx="{cx}" cy="126" rx="28" ry="6.5" fill="{_hi}" stroke="{_lo}" stroke-width="1"/>'
            # Stem & Base
            f'<rect x="{cx - 5}" y="202" width="10" height="16" fill="url(#{grad_id})"/>'
            f'<path d="M{cx - 20} 218 H{cx + 20} L{cx + 24} 228 H{cx - 24} Z" fill="url(#{grad_id})"/>'
            # Engraved rank letter
            f'{tr.text_el(rank_ltr, cx, 166, "bricolage-800", 24, DARK_TEXT, anchor="middle")}'
            f'</g>'
        )

        # Metric + progress bar
        pb_w = 112.0
        pb_x = cx - pb_w / 2.0
        meta = (
            f'{tr.text_el(fmt_num(val), cx, 290, "bricolage-700", 19, TEXT, anchor="middle")}'
            f'{tr.mono_el(f"{label} · {tier}", cx, 308, 10.5, acc, anchor="middle")}'
            f'<rect x="{pb_x:.1f}" y="318" width="{pb_w:.1f}" height="5" rx="2.5" fill="{BG_INNER}"/>'
            f'<rect x="{pb_x:.1f}" y="318" width="{max(6.0, pb_w * prog):.1f}" height="5" rx="2.5" fill="{acc}"/>'
        )
        items_svg.append(spot + pedestal + cup + meta)

    body = header + "\n" + "\n".join(items_svg)
    return svg_wrap(W, H, "Trophy Cabinet", tr, css, "\n".join(defs_parts), body)


# ---------------------------------------------------------------------------
# Card 9: GitHub Achievements — Hexagon Badges (1280 x 300)
# ---------------------------------------------------------------------------


def _ach_glyph(name: str, cx: float, cy: float, color: str) -> str:
    n = name.lower()
    if "shark" in n or "pull" in n:
        return (
            f'<path d="M{cx - 18} {cy + 10} Q{cx - 4} {cy - 18} {cx + 16} {cy - 14} '
            f'Q{cx + 6} {cy + 2} {cx + 18} {cy + 10} Z" fill="{color}"/>'
        )
    if "quick" in n:
        return f'<path d="M{cx + 3} {cy - 18} L{cx - 12} {cy + 2} H{cx - 1} L{cx - 5} {cy + 18} L{cx + 13} {cy - 3} H{cx + 1} Z" fill="{color}"/>'
    if "star" in n:
        return f'<path d="M{cx} {cy - 18} L{cx + 5} {cy - 5} L{cx + 18} {cy - 4} L{cx + 8} {cy + 4} L{cx + 11} {cy + 17} L{cx} {cy + 10} L{cx - 11} {cy + 17} L{cx - 8} {cy + 4} L{cx - 18} {cy - 4} L{cx - 5} {cy - 5} Z" fill="{color}"/>'
    if "yolo" in n:
        return (
            f'<path d="M{cx} {cy - 18} C{cx + 10} {cy - 8} {cx + 10} {cy + 6} {cx} {cy + 14} '
            f'C{cx - 10} {cy + 6} {cx - 10} {cy - 8} {cx} {cy - 18} Z" fill="{color}"/>'
            f'<circle cx="{cx}" cy="{cy - 4}" r="4" fill="{BG}"/>'
        )
    if "pair" in n:
        return (
            f'<circle cx="{cx - 8}" cy="{cy - 4}" r="6.5" fill="{color}"/>'
            f'<circle cx="{cx + 8}" cy="{cy + 4}" r="6.5" fill="{color}" fill-opacity="0.78"/>'
        )
    # Galaxy Brain / fallback orbit glyph
    return (
        f'<ellipse cx="{cx}" cy="{cy}" rx="17" ry="7" transform="rotate(-30 {cx} {cy})" fill="none" stroke="{color}" stroke-width="2.4"/>'
        f'<ellipse cx="{cx}" cy="{cy}" rx="17" ry="7" transform="rotate(30 {cx} {cy})" fill="none" stroke="{color}" stroke-width="2.4"/>'
        f'<circle cx="{cx}" cy="{cy}" r="5" fill="{color}"/>'
    )


def render_achievements_card(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 300
    tr = CharTracker(fonts)
    achs = data["achievements"][:6]

    css = """
    @keyframes hexSpinFlip {
      0% { opacity: 0.7; transform: scale(0.72) rotate(-18deg); }
      12% { opacity: 1; transform: scale(1) rotate(0deg); }
      62% { transform: scaleX(1); }
      70% { transform: scaleX(0.12); }
      78%, 100% { opacity: 1; transform: scaleX(1); }
    }
    .hex-badge { animation: hexSpinFlip 7s ease-in-out infinite; }
    """

    badge = ""
    if data["is_sample_ach"]:
        badge = (
            f'<rect x="1144" y="24" width="96" height="22" rx="11" fill="{BG_ELEV}" stroke="{BUTTER}" stroke-opacity="0.5" stroke-width="1"/>'
            f'{tr.mono_el("SAMPLE", 1192, 39, 10.5, BUTTER, anchor="middle")}'
        )

    header = (
        f'{tr.mono_el("GITHUB ACHIEVEMENTS", 40, 42, 12, SAGE)}'
        f'{tr.text_el("Earned Badges & Tier Chips", 40, 72, "bricolage-700", 24, TEXT)}'
        f"{badge}"
    )

    accents = [TANGERINE, BUTTER, SAGE, BLUSH, TANGERINE, SAGE]
    n = len(achs)
    span = W - 140.0
    step_x = span / max(1, n)
    start_x = 70.0 + step_x / 2.0
    cy = 174.0
    r_hex = 52.0

    hex_parts = []
    for i, a in enumerate(achs):
        cx = start_x + i * step_x
        acc = accents[i % len(accents)]
        pts = []
        pts_in = []
        for k in range(6):
            ang = math.radians(60 * k - 90)
            pts.append(f"{cx + r_hex * math.cos(ang):.1f},{cy + r_hex * math.sin(ang):.1f}")
            pts_in.append(f"{cx + (r_hex - 7) * math.cos(ang):.1f},{cy + (r_hex - 7) * math.sin(ang):.1f}")

        tier_chip = ""
        if a.get("tier"):
            tier_chip = (
                f'<rect x="{cx + 18:.1f}" y="{cy + 28:.1f}" width="32" height="20" rx="10" fill="{acc}"/>'
                f'{tr.mono_el(a["tier"], cx + 34, cy + 42, 11, DARK_TEXT, anchor="middle")}'
            )

        cls = "hex-badge reduced-show" if not STATIC else ""
        style = f' style="transform-origin:{cx:.1f}px {cy:.1f}px;animation-delay:{i * 0.45:.2f}s"' if not STATIC else ""
        lbl = fonts.truncate(a["name"], "bricolage-500", 14, step_x - 18)

        hex_parts.append(
            f'<g class="{cls}"{style}>'
            f'<polygon points="{" ".join(pts)}" fill="{BG_ELEV}" stroke="{acc}" stroke-width="2.2"/>'
            f'<polygon points="{" ".join(pts_in)}" fill="{acc}" fill-opacity="0.12" stroke="{acc}" stroke-opacity="0.35" stroke-width="1"/>'
            f'{_ach_glyph(a["name"], cx, cy, acc)}'
            f"{tier_chip}"
            f"</g>"
            f'{tr.text_el(lbl, cx, 258, "bricolage-500", 14, TEXT, anchor="middle")}'
        )

    body = header + "\n" + "\n".join(hex_parts)
    return svg_wrap(W, H, "GitHub Achievements", tr, css, "", body)


# ---------------------------------------------------------------------------
# Card 10: Competitive Programming — 4 Solid-Color Cards (630 x 230 each)
# ---------------------------------------------------------------------------


def render_cp_card(cp: dict[str, Any], fonts: FontSuite, icons: dict[str, Any]) -> str:
    W, H = 630, 230
    tr = CharTracker(fonts)
    bg = cp["bg"]

    defs = f"""
    <linearGradient id="cpShine" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="46%" stop-color="#FFFFFF" stop-opacity="0.34"/>
      <stop offset="54%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    <clipPath id="cpCardClip">
      <rect x="0" y="0" width="{W}" height="{H}" rx="18"/>
    </clipPath>
    """

    css = """
    @keyframes cpFloat {
      0%, 100% { transform: translateY(0px); }
      50% { transform: translateY(-4px); }
    }
    @keyframes cpShinePass {
      0%, 60% { transform: translateX(-280px); opacity: 0; }
      70% { opacity: 1; }
      92%, 100% { transform: translateX(740px); opacity: 0; }
    }
    .cp-float { animation: cpFloat 4.5s ease-in-out infinite; }
    .cp-shine { animation: cpShinePass 6.5s ease-in-out infinite; }
    """

    card_bg = f'<rect x="0.75" y="0.75" width="{W - 1.5}" height="{H - 1.5}" rx="18" fill="{bg}" stroke="{DARK_TEXT}" stroke-opacity="0.18" stroke-width="1.5"/>'

    # Big faded logo watermark on right
    watermark = icon_svg(icons, cp["icon"], 536, 138, 134, DARK_TEXT, opacity=0.12)

    # Top row: platform icon badge + platform name + handle + sample chip
    top_row = (
        f'<rect x="28" y="24" width="38" height="38" rx="10" fill="{DARK_TEXT}" fill-opacity="0.12"/>'
        f'{icon_svg(icons, cp["icon"], 47, 43, 22, DARK_TEXT)}'
        f'{tr.text_el(cp["platform"], 78, 41, "bricolage-700", 20, DARK_TEXT)}'
        f'{tr.mono_el(fonts.truncate(cp["handle"], "mono-400", 11.5, 250), 78, 59, 11.5, DARK_SUB)}'
    )

    sample_chip = ""
    if cp.get("is_sample"):
        sample_chip = (
            f'<rect x="518" y="26" width="84" height="22" rx="11" fill="{DARK_TEXT}" fill-opacity="0.14"/>'
            f'{tr.mono_el("SAMPLE", 560, 41, 10.5, DARK_TEXT, anchor="middle")}'
        )

    # Main headline + subline + secondary metric pill
    headline = fonts.truncate(cp["headline"], "bricolage-800", 38, 390)
    subline = fonts.truncate(cp["subline"], "bricolage-500", 14.5, 420)
    fl_cls = "cp-float" if not STATIC else ""
    main_content = (
        f'<g class="{fl_cls}">'
        f'{tr.text_el(headline, 28, 126, "bricolage-800", 38, DARK_TEXT)}'
        f'{tr.text_el(subline, 28, 154, "bricolage-500", 14.5, DARK_SUB)}'
        f'</g>'
        f'<rect x="28" y="176" width="574" height="9" rx="4.5" fill="{DARK_TEXT}" fill-opacity="0.16"/>'
        f'<rect x="28" y="176" width="{max(20.0, 574.0 * cp["progress"]):.1f}" height="9" rx="4.5" fill="{DARK_TEXT}"/>'
        f'{tr.mono_el(cp["metric_label"] + ": " + cp["metric_value"], 28, 208, 11.5, DARK_TEXT)}'
    )

    shine = (
        f'<g clip-path="url(#cpCardClip)">'
        f'<rect class="cp-shine anim-only" x="-160" y="-40" width="160" height="{H + 80}" transform="skewX(-18)" fill="url(#cpShine)"/>'
        f'</g>'
        if not STATIC
        else ""
    )

    body = card_bg + watermark + top_row + sample_chip + main_content + shine
    return svg_wrap(W, H, f"{cp['platform']} stats", tr, css, defs, body, outer_border=False)


# ---------------------------------------------------------------------------
# Card 11: 4 Pinned-Repo Project Cards in Solid Colors (630 x 240 each)
# ---------------------------------------------------------------------------


def render_project_card(proj: dict[str, Any], fonts: FontSuite, icons: dict[str, Any]) -> str:
    W, H = 630, 240
    tr = CharTracker(fonts)
    bg = proj["bg"]

    defs = f"""
    <linearGradient id="projShine" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="46%" stop-color="#FFFFFF" stop-opacity="0.30"/>
      <stop offset="54%" stop-color="#FFFFFF" stop-opacity="0"/>
      <stop offset="100%" stop-color="#FFFFFF" stop-opacity="0"/>
    </linearGradient>
    <clipPath id="projClip">
      <rect x="0" y="0" width="{W}" height="{H}" rx="18"/>
    </clipPath>
    """

    css = """
    @keyframes projShinePass {
      0%, 64% { transform: translateX(-280px); opacity: 0; }
      74% { opacity: 1; }
      94%, 100% { transform: translateX(740px); opacity: 0; }
    }
    .proj-shine { animation: projShinePass 7.5s ease-in-out infinite; }
    """

    card_bg = f'<rect x="0.75" y="0.75" width="{W - 1.5}" height="{H - 1.5}" rx="18" fill="{bg}" stroke="{DARK_TEXT}" stroke-opacity="0.18" stroke-width="1.5"/>'

    # Repo icon + repo name + Public/Sample chip
    repo_icon = (
        f'<path d="M32 30 H44 V49 H32 Z M34 34 H42 M34 38 H42 M34 42 H40" '
        f'fill="none" stroke="{DARK_TEXT}" stroke-width="1.8" stroke-linecap="round"/>'
    )
    rname = fonts.truncate(proj["name"], "bricolage-800", 23, 390)
    vis = proj.get("visibility", "Public")
    vis_w = fonts.measure(vis, "mono-400", 11) + 22.0
    vis_x = W - 28.0 - vis_w

    top_row = (
        repo_icon
        + tr.text_el(rname, 56, 46, "bricolage-800", 23, DARK_TEXT)
        + f'<rect x="{vis_x:.1f}" y="27" width="{vis_w:.1f}" height="24" rx="12" fill="{DARK_TEXT}" fill-opacity="0.12" stroke="{DARK_TEXT}" stroke-opacity="0.28" stroke-width="1"/>'
        + tr.mono_el(vis, vis_x + vis_w / 2.0, 43, 11, DARK_TEXT, anchor="middle")
    )

    # Two-line wrapped description
    desc_lines = fonts.wrap(proj["description"], "bricolage-500", 16, 570, max_lines=2)
    desc_svg = "".join(
        tr.text_el(line, 28, 92 + idx * 25, "bricolage-500", 16, DARK_SUB)
        for idx, line in enumerate(desc_lines)
    )

    # Bottom row: language pill + tech-logo chips
    lang_txt = proj["language"]
    lw = fonts.measure(lang_txt, "mono-400", 12) + 34.0
    lang_pill = (
        f'<rect x="28" y="176" width="{lw:.1f}" height="32" rx="16" fill="{DARK_TEXT}"/>'
        f'<circle cx="44" cy="192" r="4.5" fill="{bg}"/>'
        f'{tr.mono_el(lang_txt, 56, 196, 12, TEXT)}'
    )

    chip_x = 28.0 + lw + 12.0
    tech_chips = []
    for slug in proj["tech"][:4]:
        ic = icons.get(slug, {})
        t_name = ic.get("title", slug)
        cw = fonts.measure(t_name, "mono-400", 11) + 36.0
        if chip_x + cw > W - 24.0:
            break
        tech_chips.append(
            f'<rect x="{chip_x:.1f}" y="178" width="{cw:.1f}" height="28" rx="14" fill="{DARK_TEXT}" fill-opacity="0.12"/>'
            f'{icon_svg(icons, slug, chip_x + 15, 192, 14, DARK_TEXT)}'
            f'{tr.mono_el(t_name, chip_x + 27, 196, 11, DARK_TEXT)}'
        )
        chip_x += cw + 8.0

    shine = (
        f'<g clip-path="url(#projClip)">'
        f'<rect class="proj-shine anim-only" x="-160" y="-40" width="160" height="{H + 80}" transform="skewX(-18)" fill="url(#projShine)"/>'
        f'</g>'
        if not STATIC
        else ""
    )

    body = card_bg + top_row + desc_svg + lang_pill + "".join(tech_chips) + shine
    return svg_wrap(W, H, f"Project {proj['name']}", tr, css, defs, body, outer_border=False)


# ---------------------------------------------------------------------------
# Card 12: 7 Link Buttons (170 x 92 each) + Footer (1280 x 84)
# ---------------------------------------------------------------------------


def render_link_button(link: dict[str, Any], fonts: FontSuite, icons: dict[str, Any]) -> str:
    W, H = 170, 92
    tr = CharTracker(fonts)
    acc = link["accent"]
    ic = icons.get(link["icon"], {})
    ic_col = adjust_for_dark_card(ic.get("hex", acc))

    defs = f"""
    <linearGradient id="glowLine" x1="0%" y1="0%" x2="100%" y2="0%">
      <stop offset="0%" stop-color="{acc}" stop-opacity="0.15"/>
      <stop offset="50%" stop-color="{acc}" stop-opacity="1"/>
      <stop offset="100%" stop-color="{acc}" stop-opacity="0.15"/>
    </linearGradient>
    """

    css = """
    @keyframes underlineGlow {
      0%, 100% { opacity: 0.55; transform: scaleX(0.68); }
      50% { opacity: 1; transform: scaleX(1); }
    }
    .glow-bar { transform-box: fill-box; transform-origin: center; animation: underlineGlow 3s ease-in-out infinite; }
    """

    lbl = fonts.truncate(link["label"], "bricolage-700", 13.5, 140)
    bar_cls = "glow-bar" if not STATIC else ""
    body = (
        f'{icon_svg(icons, link["icon"], W / 2.0, 31, 24, ic_col)}'
        f'{tr.text_el(lbl, W / 2.0, 62, "bricolage-700", 13.5, TEXT, anchor="middle")}'
        f'<rect class="{bar_cls}" x="28" y="74" width="114" height="3.5" rx="1.75" fill="url(#glowLine)"/>'
    )
    return svg_wrap(W, H, link["label"], tr, css, defs, body)


def render_footer(data: dict[str, Any], fonts: FontSuite, _icons: dict[str, Any]) -> str:
    W, H = 1280, 84
    tr = CharTracker(fonts)
    msg = data["config"]["footer_text"]
    tw = fonts.measure(msg, "mono-400", 16)
    prompt = "$ "
    pw = fonts.measure(prompt, "mono-400", 16)
    start_x = (W - (pw + tw + 16)) / 2.0
    text_x = start_x + pw

    steps = max(12, len(msg))
    css = f"""
    @keyframes footType {{
      0%, 8% {{ transform: translateX(0px); }}
      52%, 90% {{ transform: translateX({tw + 6:.1f}px); }}
      100% {{ transform: translateX({tw + 6:.1f}px); }}
    }}
    @keyframes footCursor {{
      0%, 8% {{ transform: translateX(0px); opacity: 1; }}
      52%, 88% {{ transform: translateX({tw + 8:.1f}px); opacity: 1; }}
      94% {{ transform: translateX({tw + 8:.1f}px); opacity: 0.2; }}
      100% {{ transform: translateX({tw + 8:.1f}px); opacity: 1; }}
    }}
    .foot-curtain {{ animation: footType 10s steps({steps}) infinite; }}
    .foot-cursor {{ animation: footCursor 10s steps({steps}) infinite; }}
    """

    curtain_svg = (
        f'<rect class="foot-curtain anim-only" x="{text_x:.1f}" y="24" width="{tw + 26:.1f}" height="34" fill="{BG}"/>'
        if not STATIC
        else ""
    )
    cursor_x = text_x + tw + 8.0 if STATIC else text_x
    cursor_cls = "foot-cursor" if not STATIC else ""

    body = (
        f'{tr.mono_el(prompt, start_x, 48, 16, TANGERINE)}'
        f'{tr.mono_el(msg, text_x, 48, 16, TEXT)}'
        f'{curtain_svg}'
        f'<rect class="{cursor_cls}" x="{cursor_x:.1f}" y="32" width="10" height="20" rx="2" fill="{TANGERINE}"/>'
    )
    return svg_wrap(W, H, "Profile Footer", tr, css, "", body)


# ---------------------------------------------------------------------------
# Main Render Pipeline
# ---------------------------------------------------------------------------


def main() -> int:
    CARDS_DIR.mkdir(parents=True, exist_ok=True)
    config = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
    icons = json.loads(ICONS_PATH.read_text(encoding="utf-8"))

    fonts = FontSuite()
    data = load_data(config)

    outputs: list[tuple[str, str]] = [
        ("01-header.svg", render_header(data, fonts, icons)),
        ("02-about-chat.svg", render_about_chat(data, fonts, icons)),
        ("03-tech-stack.svg", render_tech_stack(data, fonts, icons)),
        ("04a-stats.svg", render_stats_card(data, fonts, icons)),
        ("04b-languages.svg", render_languages_card(data, fonts, icons)),
        ("05-streak.svg", render_streak_card(data, fonts, icons)),
        ("06-contribution-tetris.svg", render_tetris_card(data, fonts, icons)),
        ("07-contribution-activity.svg", render_activity_card(data, fonts, icons)),
        ("08-trophies.svg", render_trophies_card(data, fonts, icons)),
        ("09-achievements.svg", render_achievements_card(data, fonts, icons)),
    ]

    cp_ids = ["10a-cp-leetcode.svg", "10b-cp-codechef.svg", "10c-cp-geeksforgeeks.svg", "10d-cp-hackerrank.svg"]
    for fname, cp_item in zip(cp_ids, config["competitive_programming"]):
        outputs.append((fname, render_cp_card(cp_item, fonts, icons)))

    proj_ids = ["11a-project-1.svg", "11b-project-2.svg", "11c-project-3.svg", "11d-project-4.svg"]
    for fname, proj_item in zip(proj_ids, config["projects"]):
        outputs.append((fname, render_project_card(proj_item, fonts, icons)))

    link_ids = [
        "12a-link-github.svg",
        "12b-link-linkedin.svg",
        "12c-link-email.svg",
        "12d-link-leetcode.svg",
        "12e-link-codechef.svg",
        "12f-link-geeksforgeeks.svg",
        "12g-link-hackerrank.svg",
    ]
    for fname, link_item in zip(link_ids, config["links"]):
        outputs.append((fname, render_link_button(link_item, fonts, icons)))

    outputs.append(("13-footer.svg", render_footer(data, fonts, icons)))

    for fname, svg_text in outputs:
        # Validate well-formed XML (catches any unescaped '&' or broken tag)
        ET.fromstring(svg_text.encode("utf-8"))
        out_path = CARDS_DIR / fname
        out_path.write_text(svg_text, encoding="utf-8")

    mode_str = "STATIC" if STATIC else "ANIMATED"
    src_str = "sample fallback" if data["is_sample_stats"] else "live GraphQL"
    print(f"Rendered {len(outputs)} SVGs ({mode_str}, {src_str}) -> {CARDS_DIR}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
