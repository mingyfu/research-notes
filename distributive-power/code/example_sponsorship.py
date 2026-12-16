"""Numbers in the sponsorship example (Example 1) and its continuations.

Setting: value phi(q, v) = q v, Q and V uniform on [1, 3]. Payoffs are in
units of 1/24, as in the paper. Every number checked below appears in the
text or in Figure 1; the script stops on the first mismatch.

  Section 2   (model)                 104, 96, 24
  Section 4   (three messages)        56 and 152, 48, 80; the 40/40 construction
  Section 5   (private information)   48, 24, 80; 36, 3/4, 27, 77; 48, 56, 69;
                                      alpha* = 0.9662, 99.80, 3.80, 72.80, 4.20, 56, 43.80
  Section 7   (matching alone)        61.11, 102.31, 41.20
  Figure 1                            88 to 104, 72, 69
  Supplement S5.1, S5.3               4/log 3 > 3; the example for Remark 4 (6/11)
  Extensions E1, E3                   76; W(pi*) = 4.158303, E[Q r(Q)] = 7/3

Run from code/:  python example_sponsorship.py      (NumPy and SciPy, a few seconds)
"""
from math import log, sqrt
import numpy as np
from scipy.integrate import quad
from scipy.optimize import brentq

UNIT = 24.0
fQ = 0.5                                       # density of U[1, 3]


def check(label, value, target, tol=5e-3):
    ok = abs(value - target) <= tol
    print(f"{'ok ' if ok else 'BAD'} {label:60s} {value:12.6f}  (paper: {target:g})")
    if not ok:
        raise SystemExit(f"mismatch: {label}")


def E(f):                                      # expectation over U[1, 3]
    return quad(lambda x: f(x) * fQ, 1, 3, limit=200)[0]


print("Section 2: Example 1")
check("total surplus under PAM 24 E[V^2]", UNIT * E(lambda v: v * v), 104)
check("total surplus under independence 24 E[Q] E[V]", UNIT * E(lambda x: x) ** 2, 96)
check("least valuable sponsorship", UNIT * 1 * 1, 24)

print("\nSection 4: PAM, creator told whether V < 2")
check("group mean, V < 2", UNIT * quad(lambda v: v * v, 1, 2)[0], 56)
check("group mean, V >= 2", UNIT * quad(lambda v: v * v, 2, 3)[0], 152)
check("brand surplus at a common fee of 56", 104 - 56, 48)
check("brands receive up to 104 - 24", 104 - 24, 80)

print("\nSection 4: the construction targeting 40 for brands and 40 for creators")
w, p, pbar, v = 104.0, 40.0, 108.0, 112.0
f = 1 - 40 / (w - p)
check("share of high offers f", f, 3 / 8, 1e-12)
nM, nL = (w - p) / (v - p), 1 - (w - p) / (v - p)
check("n_M", nM, 8 / 9, 1e-12)
check("n_L", nL, 1 / 9, 1e-12)
check("mean value of group X equals w", nM * v + nL * p, w, 1e-9)
check("gain of a brand in X meeting M at 40", v - p, 72, 1e-12)
check("brands receive (8/9)(5/8) 72", nM * (1 - f) * (v - p), 40, 1e-9)
lam = f * (pbar - p) / (v - pbar)
check("lambda", lam, 51 / 8, 1e-12)
check("swing brand indifferent: 4 lambda / 68", (v - pbar) * lam / (pbar - p), 3 / 8, 1e-12)

print("\nSection 5: only creators informed")
check("every sponsorship on a video with reach 2 is worth at least", UNIT * 2 * 1, 48)

print("\nSection 5: only brands informed")
xs = np.linspace(1, 3, 200001)
rev = xs * (3 - xs) / 2                        # x P(V >= x); a brand with v values any match at >= 24 v
check("secure fee", UNIT * xs[rev.argmax()], 36)
check("share of brands with v >= 3/2", (3 - 1.5) / 2, 0.75)
K = UNIT * rev.max()
check("secure profit", K, 27)
check("highest brand surplus 104 - 27", 104 - K, 77)

print("\nSection 5: both sides informed")
check("secure profit near PAM 24 E[V]", UNIT * E(lambda v: v), 48)
check("brands near PAM 104 - 48", 104 - UNIT * E(lambda v: v), 56)
check("brands near independence 96 - 27", 96 - K, 69)
pp = 1.5
r = lambda q: max(1.0, q / 2)
P = lambda q: q - 1 if q <= 2 else q * q / 4      # P(x) = int_1^x r
c = lambda q: pp + sqrt(P(q))
check("alpha* = int log(c/p)", quad(lambda x: log(c(x) / pp), 1, 3, points=[2])[0], 0.9662, 5e-5)
check("alpha* = 6 log 2 - 25/4 log(5/3)", 6 * log(2) - 25 / 4 * log(5 / 3), 0.9662, 5e-5)
check("reach 2.5: lowest return", r(2.5), 1.25, 1e-12)
check("reach 2.5: highest return", c(2.5), 2.75, 1e-12)
tail = lambda v, q: 0.0 if v > c(q) else min(1.0, r(q) / v)
for vv in (1.2, 1.5, 2.0, 2.5, 2.9):            # the matching keeps V uniform
    m = quad(lambda q: tail(vv, q) * fQ, 1, 3, points=[2], limit=200)[0]
    check(f"marginal tail of V at {vv}", m, (3 - vv) / 2, 1e-7)
for q in (1.3, 2.0, 2.5, 2.9):                  # threshold 1.5 is optimal in every market
    g = np.linspace(1, c(q), 20001)
    check(f"secure revenue at reach {q} equals r(q), attained at 1.5", max(x * tail(x, q) for x in g), 1.5 * tail(1.5, q), 1e-9)
check("secure profit under the matching", UNIT * E(r), 27, 1e-9)
W = quad(lambda q: q * r(q) * (1 + log(c(q) / r(q))) * fQ, 1, 3, points=[2])[0]
check("W(pi*) (Extension E3)", W, 4.158303, 5e-7)
check("W(pi*) closed form", 10 / 3 - 875 / 192 * log(5 / 2) + 9 / 64 * log(3 / 2) + 9 / 2 * log(3), 4.158303, 5e-7)
check("total surplus", UNIT * W, 99.80)
check("gain over independence", UNIT * W - 96, 3.80)
check("brands", UNIT * W - 27, 72.80)
check("loss relative to 77", 77 - (UNIT * W - 27), 4.20)
EQr = E(lambda q: q * r(q))
check("E[Q r(Q)] (Extension E3)", EQr, 7 / 3, 1e-9)
check("creators secure with the matching held fixed", UNIT * EQr, 56, 1e-9)
check("brands with the matching held fixed", UNIT * (W - EQr), 43.80)

print("\nSection 7: matching alone, only brands informed")
rr = lambda u: u * u * (3 - u) / 2              # (U1): r = u^2 (3 - u) / 2
u = brentq(lambda u: 2 * rr(u) / 3 * log(2 * u / (3 - u)) - (u * u - 1) / 2, 2.4, 2.5, xtol=1e-14)
R = rr(u)
check("u", u, 2.40766, 5e-6)
check("r", R, 1.71685, 5e-6)
EY = R * log(2 / (3 - u)) + (27 - u ** 3) / 6   # Y: equal revenue 2r/(3-v) below u, v^2 above
check("brand surplus (unscaled)", EY - R, 2.54612, 5e-6)
check("brands", UNIT * (EY - R), 61.11)
check("total surplus", UNIT * EY, 102.31)
check("creator revenue", UNIT * R, 41.20)
vg = np.linspace(1, 3, 400001)[:-1]
y = np.where(vg < u, 2 * R / (3 - vg), vg ** 2)
check("revenue of Y is r at every price below u, less above", np.max(y * (3 - vg) / 2), R, 1e-9)
m = y / vg                                      # E[Q | V] must be a mean-preserving contraction of Q
check("E[E[Q|V]] = E[Q]", m.mean(), 2.0, 1e-4)
cs = np.linspace(1, 3, 401)
gap = max(np.mean(np.maximum(m - t, 0)) - E(lambda q: max(q - t, 0)) for t in cs)
check("E(E[Q|V]-t)+ <= E(Q-t)+ for all t (max excess)", max(gap, 0.0), 0.0, 1e-5)
lam = 3 * (log(2 / (3 - u)) - 1) / log(2 * u / (3 - u))
check("dual weight lambda (Supplement S5.1)", lam, 0.3104, 5e-5)

print("\nFigure 1 and Supplement S5.1")
check("matching alone, nobody informed: lowest total surplus 24 E[Q(4-Q)]", UNIT * E(lambda q: q * (4 - q)), 88)
check("4 / log 3 (silent matching with informed sellers needs <= 3)", 4 / log(3), 3.641, 5e-4)
check("messages alone, nobody or sellers informed: 96 - 24", 96 - 24, 72)
check("messages alone, buyers or both informed: 96 - 27", 96 - K, 69)

print("\nExtension E1: two messages")
check("24 (2 + E[(V^2 - 4)_+])", UNIT * (2 + quad(lambda v: (v * v - 4) * fQ, 2, 3)[0]), 76)
check("24 int_{1/2}^1 (1 + 2u)^2 du", UNIT * quad(lambda s: (1 + 2 * s) ** 2, 0.5, 1)[0], 76)

print("\nSupplement S5.3: example for Remark 4")
Fb = lambda v: 1 / v if v <= 1.1 else (2 - v) / (0.9 * v)
qV = lambda v: np.interp(v, [1, 1.1, 2], [3, 1.1, 1])
vv = np.linspace(1, 2, 100001)
check("secure profit max_x x P(V >= x)", max(vv * np.array([Fb(t) for t in vv])), 1, 1e-9)
check("revenue at 1", Fb(1.0), 1, 1e-12)
check("revenue at 1.1", 1.1 * Fb(1.1), 1, 1e-12)
hi = vv[vv >= 1.1]
check("Z <= 2.2 when V >= 1.1 (1 = true)", float(max(hi * qV(hi)) <= 2.2), 1, 0)
check("Z near V = 1", float(qV(1.0)), 3, 1e-12)
check("6 (1 - 1/v*)", 6 * (1 - 1 / 1.1), 6 / 11, 1e-12)

print("\nAll numbers match.")
