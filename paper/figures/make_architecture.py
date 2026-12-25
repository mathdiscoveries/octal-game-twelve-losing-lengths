#!/usr/bin/env python3
"""Generate Discovery & Proof Architecture schematic (7.00 in x 2.45 in, 300 DPI)."""

from __future__ import annotations

from pathlib import Path

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch

OUT_PNG = Path(__file__).resolve().parent / "discovery_architecture.png"
OUT_LOG = Path(__file__).resolve().parent / "discovery_architecture.out"

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
AMBER_BG = "#FDF6E7"
TINT = "#EDF3F7"
PANEL = "#F2F4F6"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"


def draw_card(ax, x, y, w, h, header, body_lines, header_bg, body_bg, border_color, badge=None, badge_bg=None,
              step=0.28):
    card = FancyBboxPatch(
        (x, y), w, h, boxstyle="round,pad=0.02,rounding_size=0.14",
        facecolor=body_bg, edgecolor=border_color, linewidth=0.95, zorder=2
    )
    ax.add_patch(card)
    hh = 0.56
    hdr = FancyBboxPatch(
        (x, y + h - hh), w, hh, boxstyle="round,pad=0.02,rounding_size=0.14",
        facecolor=header_bg, edgecolor=border_color, linewidth=0.95, zorder=3
    )
    ax.add_patch(hdr)
    ax.text(x + 0.14, y + h - hh / 2, header, fontsize=7.6, fontweight="bold",
            color="white", va="center", ha="left", zorder=4)
    if badge:
        ax.text(x + w - 0.12, y + h - hh / 2, badge, fontsize=6.4, fontweight="bold",
                color="white", va="center", ha="right", zorder=4,
                bbox=dict(boxstyle="square,pad=0.15", facecolor=badge_bg or DARK_NAVY, edgecolor="none"))

    line_y = y + h - hh - 0.22
    for text, is_bold, color in body_lines:
        ax.text(x + 0.14, line_y, text, fontsize=6.65, color=color,
                fontweight="bold" if is_bold else "normal",
                va="top", ha="left", zorder=4)
        line_y -= step


def main() -> int:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
    })

    fig, ax = plt.subplots(figsize=(7.00, 2.45), dpi=300, facecolor="white")
    ax.set_xlim(0, 14.0)
    ax.set_ylim(0, 4.90)
    ax.axis("off")

    ax.text(0.10, 4.74, "Problem Scope, Proof Architecture, and Pure-Kernel Lean 4 Verification Boundary",
            fontsize=8.6, fontweight="bold", color=DARK_NAVY, va="top", ha="left")

    cy = 1.08
    ch = 3.30

    # Card 1: Pure-Kernel Headline
    draw_card(
        ax, 0.10, cy, 4.44, ch,
        "1. Headline (2 of 6)",
        [
            ("Thm. 1 (All k \u2265 4 settled):", True, DARK_NAVY),
            ("  175-run symbolic cert (sharp k \u2265 23)", False, INK),
            ("  + concrete certs k = 2..22 in kernel;", False, INK),
            ("  proves 12 forms & k = 2, 3 failures.", False, INK),
            ("Prop. 2 (Hand proof for 3k\u22121):", True, DARK_NAVY),
            ("  Unconditional for k \u2265 2 (917 decls,", False, INK),
            ("  0 sorry, 0 native_decide).", False, INK),
        ],
        header_bg=NAVY, body_bg=TINT, border_color=NAVY,
        badge="Lean 4", badge_bg=DARK_NAVY,
    )

    # Card 2: Pure-Kernel General Theory
    draw_card(
        ax, 4.86, cy, 4.24, ch,
        "2. General Theory (3 of 6)",
        [
            ("Lem. 3 (Candidate Parity):", True, DARK_NAVY),
            ("  Losing n \u2265 k has odd m = n \u2212 k &", False, INK),
            ("  G\u2096((m\u22121)/2) \u2260 G\u2096((m+1)/2).", False, INK),
            ("Lem. 4 (General soundness):", True, DARK_NAVY),
            ("  Symbolic runs = G\u2096 for all k > T(M).", False, INK),
            ("Thm. 5 (Universal threshold):", True, DARK_NAVY),
            ("  Final breakpoints: a+2b \u2265 1, T \u2264 \u230aM/2\u230b.", False, INK),
            ("  Rows (M = 2k\u22121): 0 \u2264 n < (2k\u22121)k,", False, INK),
            ("  a range containing [0, k\u00b2).", False, INK),
        ],
        header_bg=NAVY, body_bg=TINT, border_color=NAVY,
        badge="Lean 4", badge_bg=DARK_NAVY,
    )

    # Card 3: Lean + Cert
    draw_card(
        ax, 9.42, cy, 4.48, ch,
        "3. Companions (1 of 6)",
        [
            ("Prop. 6 (Cert + Partial Lean):", True, DARK_NAVY),
            ("  First 8 (20k\u22125, k\u22653) & 16 (40k\u221210,", False, INK),
            ("  k\u22655) proved unconditionally in Lean.", False, INK),
            ("  compute.py: first 32, 64 (M=180); 128", False, INK),
            ("  by M=360 (k \u2265 131) + direct k \u2264 32.", False, INK),
            ("  Archived checks: 128 for 33 \u2264 k \u2264 130.", False, INK),
            ("  Archived sweeps: 13th 8255k\u22122441", False, INK),
            ("  (k \u2265 265), 14th 11247k\u22123475 (k \u2265 433).", False, INK),
        ],
        header_bg=DARK_NAVY, body_bg=AMBER_BG, border_color=GOLD,
        badge="Cert+Lean", badge_bg="#9A6F0D",
    )

    # Arrows between cards
    arrow_y = cy + ch * 0.48
    for x_start, x_end in ((4.56, 4.84), (9.12, 9.40)):
        ax.annotate("", xy=(x_end, arrow_y), xytext=(x_start, arrow_y),
                    arrowprops=dict(arrowstyle="-|>,head_width=0.22,head_length=0.28",
                                    color=DARK_NAVY, lw=1.25), zorder=5)

    # Bottom flat borderless footer row for Unsettled Conjecture 7 (NO button pill!)
    fy, fh = 0.12, 0.84
    footer = FancyBboxPatch(
        (0.10, fy), 13.80, fh, boxstyle="square,pad=0",
        facecolor=PANEL, edgecolor="none", zorder=2
    )
    ax.add_patch(footer)
    ax.plot([0.10, 13.90], [fy + fh, fy + fh], color=RULE, linewidth=0.8, zorder=3)
    ax.text(0.24, fy + fh * 0.66, "Unsettled  |  Conjecture 7 (outside the proved-result count):",
            fontsize=7.2, fontweight="bold", color=MUTED, va="center", ha="left", zorder=4)
    ax.text(0.24, fy + fh * 0.25,
            "Does the limiting all-k pattern have infinitely many losing forms (L(k) \u2192 \u221e)?  "
            "Does a hand proof of Thm. 1 exist?",
            fontsize=6.85, color=INK, va="center", ha="left", zorder=4)

    plt.subplots_adjust(left=0.005, right=0.995, top=0.99, bottom=0.01)
    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    lines = [
        f"wrote {OUT_PNG.name} (7.00 in x 2.45 in at 300 DPI)",
        "tiers shown: 5 of 6 Lean 4 (Thm. 1, Prop. 2, Lem. 3, Lem. 4, Thm. 5); 1 of 6 Lean+Cert (Prop. 6)",
        "footer: flat borderless Unsettled row for Conjecture 7 (outside the proved-result count)",
        "card 2: threshold T(M) <= floor(M/2) stated alone; row-length range 0 <= n < (2k-1)k (M = 2k-1) contains [0, k^2)",
        "card 3: 128 split as compute.py (M = 360 for k >= 131, direct k <= 32) and archived checks 33 <= k <= 130",
    ]
    OUT_LOG.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
