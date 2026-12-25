#!/usr/bin/env python3
"""Generate Page-1 wide hero graphic at 1:1 print scale (6.50 in x 1.56 in, 300 DPI)."""

from __future__ import annotations

from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch
import numpy as np

DRAFT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(DRAFT_DIR))
import compute as R  # noqa: E402

OUT_PNG = Path(__file__).resolve().parent / "hero_octal_game_twelve_losing_lengths.png"
OUT_LOG = Path(__file__).resolve().parent / "hero_octal_game_twelve_losing_lengths.out"

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
TINT = "#EDF3F7"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"


def main() -> int:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.7,
        "xtick.color": INK,
        "ytick.color": INK,
    })

    # Exact 1:1 print scale: 6.50 in x 1.56 in (aspect ratio 4.17:1)
    fig = plt.figure(figsize=(6.50, 1.56), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 2, width_ratios=[1.16, 2.52], wspace=0.15,
                          left=0.012, right=0.988, top=0.86, bottom=0.22)

    # --- Panel A: Rule & opening nimbers for k = 4 (n = 0..20) ---
    ax_a = fig.add_subplot(gs[0, 0])
    ax_a.set_xlim(0, 10)
    ax_a.set_ylim(0, 10)
    ax_a.axis("off")

    ax_a.text(0.0, 10.2, "A. Octal game .0\u1d4f\u207b\u00b97 (k = 4)",
              fontsize=8.1, fontweight="bold", color=DARK_NAVY, va="top", ha="left")
    ax_a.text(0.0, 8.75, "Remove k adjacent pins; last move wins.",
              fontsize=7.0, color=MUTED, va="top", ha="left")

    # Draw n = 11 = 3k - 1 pins with move removing pins 4..7 (leaving 3 and 4)
    pin_y = 6.90
    dx = 0.85
    x0 = 0.45
    for idx in range(11):
        cx = x0 + idx * dx
        removed = (3 <= idx <= 6)
        fc = GOLD if removed else (NAVY if idx >= 7 else RULE)
        ec = DARK_NAVY if not removed else "#9A6F0D"
        ax_a.scatter([cx], [pin_y], s=38, facecolor=fc, edgecolor=ec, linewidth=0.7, zorder=3)
    ax_a.annotate("", xy=(x0 + 6 * dx + 0.25, pin_y - 0.88),
                  xytext=(x0 + 3 * dx - 0.25, pin_y - 0.88),
                  arrowprops=dict(arrowstyle="<->", color="#9A6F0D", lw=0.85))
    ax_a.text(x0 + 4.5 * dx, pin_y - 1.25, "take 4", fontsize=6.7,
              color="#9A6F0D", ha="center", va="top", fontweight="bold")
    ax_a.text(x0 + 1.0 * dx, pin_y - 1.25, "3 (G=0)", fontsize=6.5,
              color=MUTED, ha="center", va="top")
    ax_a.text(x0 + 8.5 * dx, pin_y - 1.25, "4 (G=1)", fontsize=6.5,
              color=NAVY, ha="center", va="top", fontweight="bold")

    # Opening nimbers strip G_4(0..20) cleanly separated below
    g4 = R.concrete_grundy(4, 20)
    cell_w = 0.458
    strip_x0 = 0.12
    strip_y = 0.90
    strip_h = 1.95
    ax_a.text(0.0, 3.15, "G\u2084(0..20)  (dark = losing, G = 0):",
              fontsize=6.9, color=DARK_NAVY, va="bottom", ha="left", fontweight="bold")
    for n in range(21):
        v = int(g4[n])
        x = strip_x0 + n * cell_w
        if v == 0:
            fc = DARK_NAVY if n >= 4 else "#5B7287"
            tc = "white"
        else:
            fc = TINT if v % 2 == 1 else "#DCE8F1"
            tc = INK
        rect = FancyBboxPatch(
            (x, strip_y), cell_w - 0.04, strip_h,
            boxstyle="square,pad=0", facecolor=fc, edgecolor="white", linewidth=0.5
        )
        ax_a.add_patch(rect)
        ax_a.text(x + (cell_w - 0.04) / 2, strip_y + strip_h / 2, str(v),
                  fontsize=6.4, color=tc, ha="center", va="center",
                  fontweight="bold" if v == 0 else "normal")
    for n_lbl in (0, 11, 19):
        cx = strip_x0 + n_lbl * cell_w + (cell_w - 0.04) / 2
        ax_a.text(cx, strip_y - 0.30, f"n={n_lbl}", fontsize=6.4,
                  color=DARK_NAVY if n_lbl > 0 else MUTED, ha="center", va="top",
                  fontweight="bold" if n_lbl > 0 else "normal")

    # --- Panel B: Normalized losing lengths x = n/k for k = 4..40 ---
    ax_b = fig.add_subplot(gs[0, 1])
    alphas = [a for a, _ in R.TWELVE_FORMS]

    ax_b.axhspan(27.5, 41.5, color=TINT, alpha=0.92, zorder=0)
    ax_b.axhline(27.5, color=NAVY, linestyle="--", linewidth=0.85, zorder=2)

    for a in alphas:
        ax_b.axvline(a, color=RULE, linewidth=0.55, linestyle=":", zorder=1)

    pts_x, pts_y = [], []
    extra_x, extra_y = [], []
    for k in range(4, 41):
        g = np.asarray(R.concrete_grundy(k, 72 * k - 1), dtype=np.int64)
        losers = [int(n) for n in np.flatnonzero(g == 0) if n >= k]
        expected = set(a * k + b for a, b in R.TWELVE_FORMS)
        for n in losers:
            if n in expected:
                pts_x.append(n / k)
                pts_y.append(k)
            else:
                extra_x.append(n / k)
                extra_y.append(k)

    ax_b.scatter(pts_x, pts_y, s=6.5, color=NAVY, edgecolors="none", zorder=3)
    ax_b.scatter(extra_x, extra_y, s=24, facecolor=AMBER_BG, edgecolor=GOLD,
                 linewidth=1.1, zorder=4)

    ax_b.text(70.8, 34.6, "Symbolic\n175 runs\n(all k \u2265 28)",
              fontsize=6.9, color=DARK_NAVY, ha="left", va="center", fontweight="bold")
    ax_b.text(70.8, 14.5, "Direct check\n(4 \u2264 k \u2264 27)",
              fontsize=6.9, color=MUTED, ha="left", va="center")
    ax_b.text(36.0, 28.4, "T(70) = 27", fontsize=6.9, color=NAVY,
              ha="center", va="bottom", fontweight="bold",
              bbox=dict(boxstyle="square,pad=0.12", facecolor=TINT, edgecolor="none"))

    ax_b.annotate("k=4: 259\nk=5: 328", xy=(65.6, 5.2), xytext=(55.8, 12.2),
                  fontsize=6.5, color="#8A6108", ha="center", va="bottom",
                  arrowprops=dict(arrowstyle="->", color=GOLD, lw=0.75, shrinkA=0, shrinkB=2))

    ax_b.set_xlim(0.5, 84.0)
    ax_b.set_ylim(2.5, 41.5)
    ax_b.set_xticks([3, 9, 17, 29, 41, 49, 65, 69])
    ax_b.set_yticks([4, 15, 27, 40])
    ax_b.tick_params(axis="both", labelsize=7.4, length=2.5, pad=2)
    ax_b.set_xlabel("Normalized losing length  n / k   (12 asymptotes \u03b1 = 3, 5, 9, \u2026, 69)",
                    fontsize=7.5, color=INK, labelpad=2.5)
    ax_b.set_ylabel("k", fontsize=7.6, color=INK, labelpad=2.5, fontweight="bold")
    ax_b.set_title("B. Losing lengths below 72k lock onto 12 forms (k \u2265 4)",
                   fontsize=8.1, fontweight="bold", color=DARK_NAVY, loc="left", pad=4)
    ax_b.spines["top"].set_visible(False)
    ax_b.spines["right"].set_visible(False)

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    lines = [
        f"wrote {OUT_PNG.name} (6.50 in x 1.56 in at 300 DPI)",
        f"panel A: G_4(0..20) = {[int(v) for v in g4]}",
        f"panel B: k = 4..40, plotted {len(pts_x)} form points across 12 asymptotes {alphas}",
        f"panel B extra losing lengths below 72k: {[(round(x, 4), y) for x, y in zip(extra_x, extra_y)]}",
        "recorded threshold line: T(70) = 27 (symbolic 175 runs valid for all k >= 28)",
    ]
    OUT_LOG.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
