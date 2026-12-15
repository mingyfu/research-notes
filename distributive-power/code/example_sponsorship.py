"""Numbers in Example 1 (video sponsorships) and its continuations.

Setting: value phi(q, v) = q v, Q and V uniform on [1, 3]. Payoffs are
reported in units of 1/24, as in the paper. Every number printed below
appears in the text; the script checks each one and stops on a mismatch.

Sections reproduced (paper numbering):
  Example 1 (Section 2)         104, 96, 24
  Section 3 (no information)    56 and 152, 48, 80
  Section 4 (informed sellers)  48, 24, 80
  Section 5 (informed buyers)   36, 3/4, 27, 77
  Section 6 (both informed)     48, 56, 27, 96, 69, alpha* = 0.9662,
                                99.80, 3.80, 72.80, 4.20, 43.80, 5/11
  Section 7 (communication)     76, 48 under phi = sqrt(q + v)
  Appendix C.2 (fixed-matching example) K_0 = 1 at prices 1 and 1.1, 1/11, 6/11
  Supplement S4                 W(pi*) = 4.158303, E[Q r(Q)] = 7/3

Run:  python example_sponsorship.py      (NumPy and SciPy only, a few seconds)
"""
from math import log, sqrt
import numpy as np
from scipy.integrate import quad

UNIT = 24.0
fQ = 0.5                      # density of U[1, 3]


def check(label, value, target, tol=5e-3):
    ok = abs(value - target) <= tol
    print(f"{'ok ' if ok else 'BAD'} {label:58s} {value:12.6f}  (paper: {target})")
    if not ok:
        raise SystemExit(f"mismatch: {label}")


def E(f):                    # expectation of f(X), X ~ U[1, 3]
    return quad(lambda x: f(x) * fQ, 1, 3, limit=200)[0]


print("Example 1")
check("output under equal ranks 24 E[V^2]", UNIT * E(lambda v: v * v), 104)
check("output under independence 24 E[Q] E[V]", UNIT * E(lambda x: x) ** 2, 96)
check("least valuable sponsorship 24 * 1 * 1", UNIT * 1 * 1, 24)

print("\nSection 3: equal ranks, creator told whether V < 2")
low = quad(lambda v: v * v, 1, 2)[0]          # mean of V^2 on [1,2] (length 1)
high = quad(lambda v: v * v, 2, 3)[0]
check("group mean, V < 2", UNIT * low, 56)
check("group mean, V >= 2", UNIT * high, 152)
check("brand surplus at a common fee of 56", UNIT * E(lambda v: v * v) - 56, 48)
check("brand guarantee 104 - 24", 104 - 24, 80)

print("\nSection 4: only creators informed")
check("least sponsorship on a video with reach 2: 24 * 2 * 1", UNIT * 2 * 1, 48)
check("average creator receipts held to 24; brand guarantee 104 - 24", 104 - 24, 80)

print("\nSection 5: only brands informed (secure revenue)")
xs = np.linspace(1, 3, 200001)
rev = xs * (3 - xs) / 2                        # x * P(V >= x), the lowest value of v is 24 v
check("optimal secure fee 24 x*", UNIT * xs[rev.argmax()], 36)
check("share of brands with v >= 3/2", (3 - 1.5) / 2, 0.75)
K0 = UNIT * rev.max()
check("secure profit K_0", K0, 27)
check("brand guarantee 104 - K_0", 104 - K0, 77)

print("\nSection 6: both sides informed")
check("secure profit near equal ranks 24 E[V]", UNIT * E(lambda v: v), 48)
check("brand guarantee near equal ranks", 104 - UNIT * E(lambda v: v), 56)
check("brand guarantee near independence 96 - 27", 96 - K0, 69)

p = 1.5
r = lambda q: max(1.0, q / 2)
P = lambda q: q - 1 if q <= 2 else q * q / 4        # P(x) = int_1^x r(q) dq (Supplement S4)
c = lambda q: p + sqrt(P(q))
check("c(q) agrees with eq. (uniform), q = 1.7", c(1.7), 1.5 + sqrt(0.7), 1e-12)
check("c(q) agrees with eq. (uniform), q = 2.6", c(2.6), 1.5 + 1.3, 1e-12)

alpha_closed = 6 * log(2) - 25 / 4 * log(5 / 3)
alpha_int = quad(lambda x: log(c(x) / p), 1, 3, points=[2])[0]
check("alpha* = int log(c/p) dq", alpha_int, 0.9662, 5e-5)
check("alpha* closed form 6 log 2 - 25/4 log(5/3)", alpha_closed, 0.9662, 5e-5)

# Limiting assignment pi*: U ~ U(0,1) independent of Q, V = min{r(Q)/U, c(Q)}.
# Conditional tail: P(V >= v | q) = min{1, r(q)/v} for v <= c(q), zero above.
tail = lambda v, q: 0.0 if v > c(q) else min(1.0, r(q) / v)
for v in (1.2, 1.5, 2.0, 2.5, 2.9):            # V must be uniform on [1, 3]
    m = quad(lambda q: tail(v, q) * fQ, 1, 3, points=[2], limit=200)[0]
    check(f"marginal tail of V at v = {v}", m, (3 - v) / 2, 1e-7)
for q in (1.3, 2.0, 2.5, 2.9):                 # conditional revenue equals r(q)
    grid = np.linspace(1, c(q), 20001)
    best = max(v * tail(v, q) for v in grid)
    check(f"conditional secure revenue at q = {q}", best, r(q), 1e-9)
K_star = UNIT * E(r)
check("secure profit under pi*", K_star, 27, 1e-9)


def EQV_given_q(q):                            # E[V | q] = r + r log(c/r) (atom at c of mass r/c)
    return r(q) * (1 + log(c(q) / r(q)))


W_star = quad(lambda q: q * EQV_given_q(q) * fQ, 1, 3, points=[2])[0]
W_closed = 10 / 3 - 875 / 192 * log(5 / 2) + 9 / 64 * log(3 / 2) + 9 / 2 * log(3)
check("W(pi*) (Supplement S4)", W_star, 4.158303, 5e-7)
check("W(pi*) closed form", W_closed, 4.158303, 5e-7)
check("output under pi*", UNIT * W_star, 99.80)
check("gain over independence", UNIT * W_star - 96, 3.80)
check("brand guarantee 99.80 - 27", UNIT * W_star - 27, 72.80)
check("loss relative to 77", 77 - (UNIT * W_star - 27), 4.20)
EQr = E(lambda q: q * r(q))
check("E[Q r(Q)] (Supplement S4)", EQr, 7 / 3, 1e-9)
check("brand cap with pi* held fixed", UNIT * (W_star - EQr), 43.80)
q = 2.5
check("q = 2.5: lowest return r(q)", r(q), 1.25, 1e-12)
check("q = 2.5: cap c(q)", c(q), 2.75, 1e-12)
check("q = 2.5: atom r(q)/c(q)", r(q) / c(q), 5 / 11, 1e-12)

print("\nSection 7: communication")
two_msg = 2 + quad(lambda v: (v * v - 4) * fQ, 2, 3)[0]
check("two-message bound 24 (2 + E[(V^2 - 4)_+])", UNIT * two_msg, 76)
check("same as 24 int_{1/2}^1 (1 + 2u)^2 du", UNIT * quad(lambda u: (1 + 2 * u) ** 2, 0.5, 1)[0], 76)
check("phi = sqrt(q + v), Q = 4 - V: value is constant 2", sqrt(4.0), 2, 1e-12)
check("Jensen bound sqrt(E[Q + V])", sqrt(2 + 2), 2, 1e-12)
check("single fee extracting everything, in units", UNIT * 2, 48)

print("\nAppendix C.2: example with the limiting matching fixed")
Fbar = lambda v: 1 / v if v <= 1.1 else (2 - v) / (0.9 * v)
qV = lambda v: np.interp(v, [1, 1.1, 2], [3, 1.1, 1])
check("tail starts at one", Fbar(1.0), 1, 1e-12)
check("tail ends at zero", Fbar(2.0), 0, 1e-12)
check("revenue at price 1", 1 * Fbar(1.0), 1, 1e-12)
check("revenue at price 1.1", 1.1 * Fbar(1.1), 1, 1e-12)
vv = np.linspace(1, 2, 100001)
check("K_0 = max_x x P(V >= x)", max(vv * np.array([Fbar(v) for v in vv])), 1, 1e-9)
check("P(V < 1.1)", 1 - Fbar(1.1), 1 / 11, 1e-12)
hi = vv[vv >= 1.1]
check("Z = V q(V) <= 2.2 when V >= 1.1", float(max(hi * qV(hi))) <= 2.2, 1, 0)
check("Z > 2.5 near V = 1", float(1.0 * qV(1.0)), 3, 1e-12)
check("receipts on E at most 6 * 1/11", 6 * (1 - Fbar(1.1)), 6 / 11, 1e-12)

print("\nAll numbers match.")
