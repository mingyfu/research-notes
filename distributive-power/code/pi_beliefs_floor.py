"""Remark after Theorem 1: brands receive "at most about 61 units rather than 80"
when the buyer's beliefs may not depend on the price.

Example 1 at equal ranks: Z = V^2 with V ~ U[1, 3], units of 1/24 (E Z = 104,
ess inf Z = 24). With price-independent beliefs the seller's floor is the least
monopoly revenue over laws of the buyer's posterior mean, i.e. over
mean-preserving contractions of the law of Z. The minimiser is a truncated
equal-revenue law on [r, b] with an atom at b and mean E Z (Roesler and Szentes,
2017). The script finds the smallest r for which that law is a mean-preserving
contraction of Z (stop-loss order) and prints the largest buyer payoff E Z - r.

Run:  python pi_beliefs_floor.py      (NumPy only, a few seconds)
"""
import numpy as np

n = 4000
z = np.sort(((np.arange(n) + 0.5) / n * 2 + 1) ** 2)   # quantiles of V^2
m = z.mean()
xs = np.linspace(0, 10, 2001)
ref = np.array([np.mean(np.maximum(x - z, 0)) for x in xs])   # E[(x - Z)+]


def bisect(f, lo, hi, it=60):
    for _ in range(it):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(mid) else (mid, hi)
    return hi


def er_stoploss(r, b):        # E[(x - Y)+] for the truncated equal-revenue law
    x = xs
    return np.where(x <= r, 0, np.where(x < b, (x - r) - r * np.log(np.maximum(x, r) / r),
                                        (b - r) - r * np.log(b / r) + (x - b)))


def feasible(r):
    b = bisect(lambda b: r + r * np.log(b / r) >= m, r, 1e4)   # mean of the law equals E Z
    return np.all(er_stoploss(r, b) <= ref + 1e-6)


r = bisect(feasible, z[0], m)
buyer = 24 * (m - r)
print(f"E Z = {24*m:.2f}, seller floor = {24*r:.2f}, largest buyer payoff = {buyer:.2f} "
      f"(paper: about 61; guarantee without the restriction: {24*(m - z[0]):.0f})")
assert abs(buyer - 61) < 0.5 and abs(24 * (m - z[0]) - 80) < 0.05
print("Matches the paper.")
