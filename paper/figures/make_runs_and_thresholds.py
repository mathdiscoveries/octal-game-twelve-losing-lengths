#!/usr/bin/env python3
"""Generate Body Figure 2: Nimber Run Structure & Symbolic Threshold Bound (7.00 in x 2.72 in, 300 DPI)."""

from __future__ import annotations

from pathlib import Path
import sys

import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.colors import BoundaryNorm, ListedColormap
import numpy as np

DRAFT_DIR = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(DRAFT_DIR))
import compute as R  # noqa: E402

OUT_PNG = Path(__file__).resolve().parent / "runs_and_thresholds.png"
OUT_LOG = Path(__file__).resolve().parent / "runs_and_thresholds.out"

NAVY = "#1B4F72"
DARK_NAVY = "#163A54"
GOLD = "#D49B1A"
TINT = "#EDF3F7"
RULE = "#A6BCCB"
MUTED = "#4A5568"
INK = "#1A1A1A"


def dyadic_band(v: np.ndarray) -> np.ndarray:
    """Map nimber v to band: 0->0, 1->1, 2..3->2, 4..7->3, 8..15->4, 16..31->5, >=32->6."""
    out = np.zeros_like(v, dtype=np.int64)
    out[(v == 1)] = 1
    out[(v >= 2) & (v <= 3)] = 2
    out[(v >= 4) & (v <= 7)] = 3
    out[(v >= 8) & (v <= 15)] = 4
    out[(v >= 16) & (v <= 31)] = 5
    out[(v >= 32)] = 6
    return out


def main() -> int:
    plt.rcParams.update({
        "font.family": "sans-serif",
        "font.sans-serif": ["DejaVu Sans", "Helvetica", "Arial"],
        "axes.edgecolor": RULE,
        "axes.linewidth": 0.75,
        "xtick.color": INK,
        "ytick.color": INK,
    })

    runs360, T360, hist360 = R.symbolic_grundy(360)
    ms = np.array([m for m, _ in hist360], dtype=np.float64)
    ts = np.array([t for _, t in hist360], dtype=np.float64)

    ks = list(range(4, 41))
    nx = 700
    grid = np.zeros((len(ks), nx), dtype=np.int64)
    losing_x, losing_k = [], []
    for row_idx, k in enumerate(ks):
        g = np.asarray(R.concrete_grundy(k, 70 * k - 1), dtype=np.int64)
        xs = np.floor(np.linspace(0, 70 * k - 1, nx)).astype(np.int64)
        grid[row_idx, :] = dyadic_band(g[xs])
        for n in np.flatnonzero(g == 0):
            if n >= k:
                losing_x.append(float(n) / k)
                losing_k.append(k)

    fig = plt.figure(figsize=(7.00, 2.72), dpi=300, facecolor="white")
    gs = fig.add_gridspec(1, 2, width_ratios=[1.24, 1.0], wspace=0.40,
                          left=0.062, right=0.982, top=0.88, bottom=0.18)

    # --- Panel A: Dyadic Nimber Run Structure Heatmap (k = 4..40, n < 70k) ---
    ax_a = fig.add_subplot(gs[0, 0])
    cmap = ListedColormap([
        "#163A54",  # 0 (losing)
        "#E5EFF6",  # 1
        "#BFD8EA",  # 2-3
        "#86B4D4",  # 4-7
        "#4888B5",  # 8-15
        "#255E87",  # 16-31
        "#D49B1A",  # >= 32
    ])
    norm = BoundaryNorm([-0.5, 0.5, 1.5, 2.5, 3.5, 4.5, 5.5, 6.5], cmap.N)
    im = ax_a.imshow(
        grid, aspect="auto", origin="lower", cmap=cmap, norm=norm,
        extent=[0.0, 70.0, 3.5, 40.5], interpolation="nearest"
    )
    ax_a.scatter(losing_x, losing_k, s=3.2, color="#111111", edgecolors="white",
                 linewidth=0.20, zorder=4)
    ax_a.axhline(22.5, color=GOLD, linestyle=":", linewidth=1.0, zorder=5)
    ax_a.axhline(27.5, color="#A62626", linestyle="--", linewidth=0.95, zorder=5)
    ax_a.text(2.0, 23.2, "proved stability (k \u2265 23)", fontsize=6.4,
              color="#7A5605", fontweight="bold", va="bottom", ha="left", zorder=7,
              bbox=dict(boxstyle="square,pad=0.14", facecolor="white", alpha=0.92, edgecolor="none"))
    ax_a.text(2.0, 28.6, "recorded T(70) = 27 (all k \u2265 28)", fontsize=6.4,
              color="#8E1E1E", fontweight="bold", va="bottom", ha="left", zorder=7,
              bbox=dict(boxstyle="square,pad=0.14", facecolor="white", alpha=0.92, edgecolor="none"))

    ax_a.set_xlim(0, 70)
    ax_a.set_ylim(3.5, 40.5)
    ax_a.set_xticks([0, 10, 20, 30, 40, 50, 60, 70])
    ax_a.set_yticks([4, 12, 22, 27, 40])
    ax_a.tick_params(labelsize=7.4)
    ax_a.set_xlabel("Normalized row length  n / k   (n < 70k)", fontsize=7.6, color=INK)
    ax_a.set_ylabel("Pin count  k", fontsize=7.6, color=INK)
    ax_a.set_title("A. Sprague\u2013Grundy runs align at ak + b",
                   fontsize=8.0, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)

    cbar = fig.colorbar(im, ax=ax_a, fraction=0.044, pad=0.025, ticks=[0, 1, 2, 3, 4, 5, 6])
    cbar.ax.set_yticklabels(["0", "1", "2\u20133", "4\u20137", "8\u201315", "16\u201331", "32+"], fontsize=6.3)
    cbar.ax.tick_params(length=2, pad=1.5)
    cbar.ax.set_title("G\u2096", fontsize=6.9, color=DARK_NAVY, pad=3, fontweight="bold")

    # --- Panel B: Recorded Threshold T(M) vs. Universal Bound M/2 ---
    ax_b = fig.add_subplot(gs[0, 1])
    ax_b.plot(ms, ms / 2.0, color=MUTED, linestyle="--", linewidth=1.1,
              label="Thm. 5 bound: M / 2")
    ax_b.fill_between(ms, ts, ms / 2.0, color=TINT, alpha=0.75)
    ax_b.plot(ms, ts, color=NAVY, linewidth=1.45, label="Recorded T(M)")

    pts = [
        (70, 27, (-20, 18)),
        (180, 66, (-52, 20)),
        (360, 130, (-62, 10)),
    ]
    for m_pt, t_pt, offset in pts:
        ax_b.scatter([m_pt], [t_pt], s=26, color=GOLD, edgecolor=DARK_NAVY, linewidth=0.8, zorder=5)
        ax_b.annotate(f"({m_pt}, {t_pt})", xy=(m_pt, t_pt), xytext=offset,
                      textcoords="offset points", fontsize=6.8, fontweight="bold",
                      color=DARK_NAVY,
                      arrowprops=dict(arrowstyle="->", color=DARK_NAVY, lw=0.65, shrinkA=0, shrinkB=2))

    # Clean bottom-right inset: breakpoint wedge -b vs a for M = 360
    ax_in = ax_b.inset_axes([0.65, 0.08, 0.33, 0.27])
    a_vals = np.array([p[0] for p, _ in runs360 if p != (0, 0)], dtype=np.float64)
    neg_b = np.array([-p[1] for p, _ in runs360 if p != (0, 0)], dtype=np.float64)
    ax_in.plot([1, 360], [0, 179.5], color=MUTED, linestyle="--", linewidth=0.75)
    ax_in.scatter(a_vals, neg_b, s=1.0, color=NAVY, alpha=0.55, edgecolors="none")
    ax_in.scatter([1, 3], [0, 1], s=14, color=GOLD, edgecolor=DARK_NAVY, linewidth=0.5, zorder=5)
    ax_in.set_xlim(0, 370)
    ax_in.set_ylim(-6, 198)
    ax_in.set_xticks([0, 180, 360])
    ax_in.set_yticks([0, 180])
    ax_in.tick_params(labelsize=5.5, length=1.6, pad=1.0)
    ax_in.set_xlabel("a", fontsize=5.8, labelpad=0.5)
    ax_in.set_ylabel("\u2212b", fontsize=5.8, labelpad=-3)
    ax_in.text(14, 184, "\u2212b \u2264 (a\u22121)/2", fontsize=5.5, color=DARK_NAVY,
               va="top", ha="left", fontweight="bold")
    ax_in.set_facecolor("white")
    ax_in.spines["top"].set_visible(False)
    ax_in.spines["right"].set_visible(False)

    ax_b.set_xlim(0, 375)
    ax_b.set_ylim(0, 195)
    ax_b.set_xticks([0, 70, 180, 270, 360])
    ax_b.set_yticks([0, 50, 100, 150, 180])
    ax_b.tick_params(labelsize=7.4)
    ax_b.set_xlabel("Block range  M   (n < Mk)", fontsize=7.6, color=INK)
    ax_b.set_ylabel("Threshold  T(M)", fontsize=7.6, color=INK)
    ax_b.set_title("B. Recorded T(M) stays well below M / 2",
                   fontsize=8.0, fontweight="bold", color=DARK_NAVY, loc="left", pad=5)
    ax_b.legend(loc="upper left", fontsize=6.7, frameon=True, facecolor="white",
                edgecolor=RULE, framealpha=0.95)
    ax_b.spines["top"].set_visible(False)
    ax_b.spines["right"].set_visible(False)

    fig.savefig(OUT_PNG, dpi=300, facecolor="white")
    plt.close(fig)

    max_ratio = float(np.max(neg_b / a_vals))
    lines = [
        f"wrote {OUT_PNG.name} (7.00 in x 2.72 in at 300 DPI)",
        f"panel A: k = 4..40 on [0, 70k), {len(losing_x)} losing points plotted; stability k >= 23, T(70) = 27",
        f"panel B: M = 1..360, T(70) = 27, T(180) = 66, T(360) = 130 (ratio T(360)/360 = {130/360:.4f} <= 0.5)",
        f"inset: {len(a_vals)} non-origin breakpoints in M = 360, max(-b/a) = {max_ratio:.4f} <= 0.5",
    ]
    OUT_LOG.write_text("\n".join(lines) + "\n", encoding="utf-8")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
