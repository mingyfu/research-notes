"""Figure 1: sorting and grouping in Example 1, with one complex and two simple requests.

Rows: sortings (unsorted, partial, efficient). Columns: groupings (spread evenly,
independent, concentrated). Each representative handles one complex request (order
twice as large; bottom cell) and two simple requests (upper cells). Senior
representatives fill a quarter of each panel and junior representatives the rest.

Writes ../figures/example1_sorting_grouping_large_small.png relative to this file,
or to the path given as the first argument.
"""
import math
import sys
from pathlib import Path

import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt
from matplotlib.patches import Patch, Rectangle
from scipy.optimize import brentq, linprog, minimize_scalar

# ---- example parameters (paper units) ----
S = 0.5                 # share of potential output that refinement adds
THETA_C = 0.2           # casual customer relative to serious
A_SEN, A_JUN = 4.0, 1.0 # productivity
SEN_SHARE = 0.25        # senior representatives' share of all representatives
M_LARGE, M_SMALL = 1/3, 1/2   # shares of complex and simple requests from serious customers


def mean_quality(x):
    return THETA_C + (1 - THETA_C) * x


def floor(x):
    """Lowest value of the truncated equal-revenue distribution of posterior means for a two-point prior with serious share x."""
    m = mean_quality(x)
    if x <= 1e-12:
        return THETA_C
    if x >= 1 - 1e-12:
        return 1.0
    if m <= THETA_C * (1 + math.log(1 / THETA_C)):
        return THETA_C
    return brentq(lambda f: f * (1 + math.log(1 / f)) - m, THETA_C, 1.0)


def optimal_sorting(m):
    """Serious shares (senior, junior) that maximise output less payments for one kind of request."""
    def firm(xs):
        xj = (m - SEN_SHARE * xs) / (1 - SEN_SHARE)
        if xj < 0 or xj > 1:
            return -1e9
        return (SEN_SHARE * A_SEN * (mean_quality(xs) - S * floor(xs))
                + (1 - SEN_SHARE) * A_JUN * (mean_quality(xj) - S * floor(xj)))
    lo = max(0.0, (m - (1 - SEN_SHARE)) / SEN_SHARE)
    hi = min(1.0, m / SEN_SHARE)
    grid = np.linspace(lo, hi, 20001)
    i = int(np.argmax([firm(x) for x in grid]))
    xs = minimize_scalar(lambda x: -firm(x), method="bounded",
                         bounds=(grid[max(i - 2, 0)], grid[min(i + 2, len(grid) - 1)]),
                         options={"xatol": 1e-12}).x
    return xs, (m - SEN_SHARE * xs) / (1 - SEN_SHARE)


def efficient_sorting(m):
    return min(1.0, m / SEN_SHARE), max(0.0, (m - SEN_SHARE) / (1 - SEN_SHARE))


SORTINGS = {
    "unsorted": {"L": (M_LARGE, M_LARGE), "S": (M_SMALL, M_SMALL)},
    "partial": {"L": optimal_sorting(M_LARGE), "S": optimal_sorting(M_SMALL)},
    "efficient": {"L": efficient_sorting(M_LARGE), "S": efficient_sorting(M_SMALL)},
}

# a representative's pattern: (complex request from a serious customer?, number of simple requests from serious customers)
PATTERNS = [(l, n) for l in (0, 1) for n in (0, 1, 2)]


def grouping_law(x_large, x_small, grouping):
    if grouping == "Independent":
        b = {2: x_small ** 2, 1: 2 * x_small * (1 - x_small), 0: (1 - x_small) ** 2}
        return {(l, n): (x_large if l else 1 - x_large) * b[n] for l, n in PATTERNS}
    if grouping == "Concentrated":   # all requests drawn on a common score
        out = {p: 0.0 for p in PATTERNS}
        cuts = sorted({0.0, x_large, x_small, 1.0})
        for lo, hi in zip(cuts[:-1], cuts[1:]):
            u = 0.5 * (lo + hi)
            out[(int(u < x_large), 2 * int(u < x_small))] += hi - lo
        return out
    # spread evenly: minimise the variance of serious order value (complex request counts 2)
    res = linprog([(2 * l + n) ** 2 for l, n in PATTERNS],
                  A_eq=[[1] * 6, [l for l, n in PATTERNS], [n for l, n in PATTERNS]],
                  b_eq=[1, x_large, 2 * x_small], bounds=[(0, 1)] * 6, method="highs")
    return dict(zip(PATTERNS, res.x))


# ---- drawing ----
plt.rcParams.update({"font.size": 9, "axes.titlesize": 9, "legend.fontsize": 8,
                     "xtick.labelsize": 7, "legend.frameon": False,
                     "savefig.bbox": "tight", "savefig.dpi": 400})
from plot_style import (BLUE_FILL, BLUE_LIGHT, YELLOW_FILL, YELLOW_LIGHT,
                        INK, MUTED, RULE, ink_rc, sans_rc)
plt.rcParams.update({**ink_rc(), **sans_rc()})
# Complex requests blue, simple requests straw yellow; light shades mark casual customers.
# STRONG uses the palette's darker blue (text colour 1) and ochre (line colour 2) for serious
# customers, so serious and casual stay apart in greyscale; False uses the plain fill shades.
STRONG = False
DARK_L, LIGHT_L = ("#4979A2" if STRONG else BLUE_FILL), BLUE_LIGHT
DARK_S, LIGHT_S = ("#A28E2B" if STRONG else YELLOW_FILL), YELLOW_LIGHT
EDGE, SEP = INK, RULE
CELLS = ((0, 1 / 3), (1 / 3, 2 / 3), (2 / 3, 1.0))
GAP = 0.05
X0 = {"sen": 0.0, "jun": 0.25 + GAP}
W = {"sen": 0.25, "jun": 0.75}


def draw_block(ax, title, x_large, x_small, grouping):
    law = grouping_law(x_large, x_small, grouping)
    pats = sorted([p for p in PATTERNS if law[p] > 1e-6], key=lambda p: (2 * p[0] + p[1], p[0]))
    x = X0[title]
    for l, n in pats:
        w = law[(l, n)] * W[title]
        for k, (y0, y1) in enumerate(CELLS):
            fc = (DARK_L if l else LIGHT_L) if k == 0 else (DARK_S if n >= k else LIGHT_S)
            ax.add_patch(Rectangle((x, y0), w, y1 - y0, facecolor=fc, edgecolor="none"))
        if x > X0[title] + 1e-9:
            ax.plot([x, x], [0, 1], color=SEP, lw=0.45)
        x += w
    for y in (1 / 3, 2 / 3):
        ax.plot([X0[title], X0[title] + W[title]], [y, y], color=SEP, lw=0.35)
    ax.add_patch(Rectangle((X0[title], 0), W[title], 1, facecolor="none", edgecolor=EDGE, lw=0.6))


ROWS = [("unsorted", "Unsorted", ("1/3, 1/3", "1/2, 1/2")),
        ("partial", "Partial", (".82, .17", ".82, .39")),
        ("efficient", "Efficient", ("1, 1/9", "1, 1/3"))]
COLS = ["Spread evenly", "Independent", "Concentrated"]

fig, axs = plt.subplots(3, 3, figsize=(4.3, 3.55),
                        gridspec_kw=dict(wspace=0.16, hspace=0.30, left=0.245, right=0.995,
                                         top=0.845, bottom=0.185))
for i, (key, name, shares) in enumerate(ROWS):
    for j, grouping in enumerate(COLS):
        ax = axs[i, j]
        for zi, title in enumerate(("sen", "jun")):
            draw_block(ax, title, SORTINGS[key]["L"][zi], SORTINGS[key]["S"][zi], grouping)
        ax.set_xlim(-0.01, 1.0 + GAP + 0.01)
        ax.set_ylim(-0.02, 1.02)
        ax.axis("off")
        if i == 0:
            ax.set_title(grouping, pad=4)
        if i == 2:
            ax.text(X0["sen"] + W["sen"] / 2, -0.08, "Senior", ha="center", va="top", fontsize=8)
            ax.text(X0["jun"] + W["jun"] / 2, -0.08, "Junior", ha="center", va="top", fontsize=8)
    b = axs[i, 0].get_position()
    fig.text(0.01, b.y0 + 0.80 * b.height, name, ha="left", va="center")
    fig.text(0.01, b.y0 + 0.47 * b.height, "Complex " + shares[0], ha="left", va="center", color=MUTED, fontsize=7)
    fig.text(0.01, b.y0 + 0.20 * b.height, "Simple " + shares[1], ha="left", va="center", color=MUTED, fontsize=7)
fig.text(0.01, 0.975, "Sorting", ha="left", va="top", fontweight="bold")
cx = (axs[0, 0].get_position().x0 + axs[0, 2].get_position().x1) / 2
fig.text(cx, 0.975, "Grouping", ha="center", va="top", fontweight="bold")
handles = [Patch(facecolor=DARK_L, edgecolor=EDGE, lw=0.4, label="Complex, serious customer"),
           Patch(facecolor=DARK_S, edgecolor=EDGE, lw=0.4, label="Simple, serious customer"),
           Patch(facecolor=LIGHT_L, edgecolor=EDGE, lw=0.4, label="Complex, casual customer"),
           Patch(facecolor=LIGHT_S, edgecolor=EDGE, lw=0.4, label="Simple, casual customer")]
fig.legend(handles=handles, loc="lower right", bbox_to_anchor=(0.995, 0.0), ncol=2,
           handlelength=1.0, handletextpad=0.4, columnspacing=1.0, borderaxespad=0.1)

out = Path(sys.argv[1]) if len(sys.argv) > 1 else \
    Path(__file__).resolve().parent.parent / "figures" / "example1_sorting_grouping_large_small.png"
out.parent.mkdir(parents=True, exist_ok=True)
fig.savefig(out)
print("saved", out)
