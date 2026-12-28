"""Figures 2 and 3.
single_service.pdf (Section 3.1): a junior representative's simple request in Example 1.
  Full information: values 0.5 (serious, share 1/3) and 0.1 (casual).
  Score: truncated equal-revenue distribution with lowest value 0.1, mean 7/30 and highest value 0.1*exp(4/3).
sorting.pdf (Section 4.3): left, payoff a[m - s r(m)] for a = 1, 2 at s = 1 (ideal share 2/e, pool share 0.85);
  middle, ideal share (1+s)e^{-s}; right, optimal shares at m = 0.85, productivity uniform on [1, 2].
"""
from pathlib import Path
import sys
import matplotlib
import numpy as np
from scipy.optimize import brentq
matplotlib.use("Agg")
import matplotlib.pyplot as plt

from plot_style import BLUE as TEAL, OCHRE as ORANGE, GREY, OCHRE_TEXT, ink_rc, sans_rc
plt.rcParams.update({
    "font.size": 11, "axes.labelsize": 11,
    "axes.titlesize": 11.5, "axes.spines.top": False, "axes.spines.right": False, "axes.linewidth": 0.65,
    "xtick.labelsize": 10, "ytick.labelsize": 10, "legend.frameon": False, "savefig.bbox": "tight",
    "pdf.fonttype": 42,
    **ink_rc(), **sans_rc(),
})
OUT = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).resolve().parent.parent / "figures"
OUT.mkdir(parents=True, exist_ok=True)

def single_service():
    lo, hi, mean = 0.1, 0.5, 1/3*0.5 + 2/3*0.1
    cap = lo*np.exp(mean/lo - 1)
    p = np.linspace(0.001, 0.6, 2000)
    full = np.where(p <= lo, 1.0, np.where(p <= hi, 1/3, 0.0))
    score = np.where(p <= lo, 1.0, np.where(p <= cap, lo/p, 0.0))
    fig, (l, r) = plt.subplots(1, 2, figsize=(8.8, 3.0), layout="constrained")
    for ax, y, ttl, ylab in [(l, (full, score), "Demand for the refinement", "Share buying at price $p$"),
                             (r, (p*full, p*score), "Supplier's revenue", "Revenue $p\\times$share")]:
        ax.plot(p, y[0], color=GREY, lw=1.8, ls="--", label="Full information")
        ax.plot(p, y[1], color=TEAL, lw=2, label="Score")
        ax.set(xlabel="Price $p$", ylabel=ylab, title=ttl, xlim=(0, 0.6))
    r.scatter([hi], [hi/3], color=GREY, s=22, zorder=5)
    r.annotate("best price 0.5", (hi, hi/3), xytext=(0.33, 0.185), size=9, color=GREY)
    r.plot([lo, cap], [lo, lo], color=ORANGE, lw=3, solid_capstyle="butt", zorder=4)
    r.text(0.105, 0.106, r"flat up to $p\approx 0.38$", size=9, color=OCHRE_TEXT)
    r.set_ylim(0, 0.2); l.set_ylim(0, 1.05)
    l.legend(loc="upper right", fontsize=9)
    fig.savefig(OUT / "single_service.pdf"); plt.close(fig)
    print("highest value", cap)

def r_binary(m):
    if m <= 0: return 0.0
    if m >= 1: return 1.0
    return brentq(lambda r: r*(1 - np.log(r)) - m, 1e-15, 1)

def m_hat(s): return (1 + s)*np.exp(-s)

def shares(a, lam, s):
    a = np.asarray(a, float); out = np.zeros_like(a); act = a > lam
    ell = s*a[act]/(a[act] - lam); out[act] = (1 + ell)*np.exp(-ell); return out

def sorting():
    POOL = 0.85
    fig, (l, mid, r) = plt.subplots(1, 3, figsize=(11.0, 3.1), layout="constrained")
    s = 1.0
    mh = m_hat(s); fh = mh - s*r_binary(mh)
    m = np.linspace(0.55, 0.95, 400); loss = np.array([fh - (x - s*r_binary(x)) for x in m])
    for a, col, lab in [(1, ORANGE, "$a=1$"), (2, TEAL, "$a=2$")]:
        l.plot(m, a*loss, color=col, lw=2, label=lab)
    l.axvline(mh, color=GREY, lw=1, ls=":"); l.axvline(POOL, color=GREY, lw=1, ls="--")
    l.text(mh + 0.006, 0.165, r"$\hat m=2/e$", size=10, color=GREY)
    l.text(POOL + 0.006, 0.177, "pool\nshare", size=9, color=GREY, va="top")  # two lines so the sans label clears the a=2 curve
    l.set(xlabel="Share $m$ of good tasks", ylabel=r"Loss $a\,[f(\hat m)-f(m)]$",
          title=r"Cost of departing from $\hat m$ at $s=1$", xlim=(0.55, 0.95), ylim=(0, 0.18))
    l.legend(loc="upper left", fontsize=9)
    sg = np.linspace(0, 1, 301)
    mid.plot(sg, m_hat(sg), color=TEAL, lw=2); mid.axhline(POOL, color=GREY, lw=1, ls="--")
    crit = brentq(lambda x: m_hat(x) - POOL, 1e-9, 1)
    mid.scatter([crit], [POOL], color=ORANGE, s=25, zorder=5)
    mid.text(.60, .955, "Sorting reverses", size=9, color=GREY); mid.text(.08, .775, "No reversal", size=9, color=GREY)
    mid.set(xlabel="Input share $s$", ylabel=r"Ideal share $\hat m$", xlim=(0, 1), ylim=(.70, 1),
            title=r"Ideal share $\hat m=(1+s)e^{-s}$")
    nodes, w = np.polynomial.legendre.leggauss(400); aq, w = 1.5 + 0.5*nodes, 0.5*w
    ag = np.linspace(1, 2, 501)
    for sv, lab, col, st in [(1.0, "1", TEAL, "-"), (crit, f"{crit:.3f} (critical)", GREY, "--"), (0.5, "1/2", ORANGE, "-")]:
        lam = 0.0 if sv == crit else brentq(lambda x: np.dot(w, shares(aq, x, sv)) - POOL, -1e4, 2 - 1e-12, xtol=1e-13)
        r.plot(ag, shares(ag, lam, sv), lw=2, color=col, ls=st, label=r"$s=$" + lab)
    r.set(xlabel="Office productivity $a$", ylabel="Share of good tasks", title=r"Optimal shares at $m=0.85$",
          xlim=(1, 2), xticks=[1, 1.5, 2]); r.legend(loc="best", fontsize=8)
    fig.savefig(OUT / "sorting.pdf"); plt.close(fig)
    print("m_hat(1)", mh, "crit", crit)

single_service(); sorting()
