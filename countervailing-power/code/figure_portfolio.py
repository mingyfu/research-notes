"""Figure S1 (Supplementary Appendix S3): procurement surplus per task with independent Bernoulli(1/2) tasks.

Fixed portfolio with designed learning: 1/2 - r(Binomial(n, 1/2)) / n, where r is computed from the
integer strikes (Supplementary Appendix S7). Regrouping and designed learning: 1/2 - varrho(1/2).

    python3 figure_portfolio.py          # writes ../figures/portfolio_comparison.pdf
"""
from pathlib import Path

import matplotlib
import numpy as np
from scipy.stats import binom

matplotlib.use("Agg")
import matplotlib.pyplot as plt

from plot_style import BLUE as TEAL, OCHRE as ORANGE, ink_rc, sans_rc


def varrho(x):
    """Inverse of r (1 - log r) on [0, 1], by vectorized bisection."""
    x = np.clip(np.asarray(x, dtype=float), 0, 1)
    low, high = np.zeros_like(x), np.ones_like(x)
    for _ in range(90):
        mid = (low + high) / 2
        value = mid * (1 - np.log(mid))
        high = np.where(value >= x, mid, high)
        low = np.where(value < x, mid, low)
    out = (low + high) / 2
    return np.where(x == 0, 0.0, np.where(x == 1, 1.0, out))


def r_binomial(n, p=0.5):
    values = np.arange(n + 1)
    pmf = binom.pmf(values, n, p)
    strikes = np.arange(1, n + 1)
    truncated = np.cumsum(values * pmf)[strikes - 1] + strikes * binom.sf(strikes - 1, n, p)
    return float(np.max(strikes * varrho(truncated / strikes)))


def main():
    plt.rcParams.update({
        "font.size": 11, "axes.labelsize": 11,
        "axes.titlesize": 12, "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.65,
        "xtick.labelsize": 10, "ytick.labelsize": 10, "legend.frameon": False, "savefig.bbox": "tight",
        "pdf.fonttype": 42, **ink_rc(), **sans_rc(),
    })
    sizes = np.unique(np.rint(np.geomspace(1, 512, 110)).astype(int))
    fixed = [0.5 - r_binomial(int(n)) / n for n in sizes]
    regrouped = 0.5 - float(varrho(0.5))
    fig, ax = plt.subplots(figsize=(7.7, 3.5))
    ax.plot(sizes, fixed, color=ORANGE, lw=2.1, label="Designed learning, fixed portfolio")
    ax.axhline(regrouped, color=TEAL, lw=2.1, label="Designed learning and regrouping")
    ax.set_xscale("log", base=2)
    ticks = [1, 2, 4, 8, 16, 32, 64, 128, 256, 512]
    ax.set_xticks(ticks)
    ax.set_xticklabels(ticks)
    ax.set_xlim(1, 512)
    ax.set_ylim(0, 0.35)
    ax.set_xlabel(r"Number of tasks per office $n$ (log scale)")
    ax.set_ylabel("Procurement surplus per task")
    ax.legend(loc="lower left", fontsize=10)
    fig.tight_layout()
    out = Path(__file__).resolve().parent.parent / "figures"
    out.mkdir(exist_ok=True)
    fig.savefig(out / "portfolio_comparison.pdf")
    plt.close(fig)
    print(f"n = 10: gap {r_binomial(10):.4f}, fixed portfolio {0.5 - r_binomial(10) / 10:.4f}, regrouped {regrouped:.4f}")


if __name__ == "__main__":
    main()
