"""Exact arithmetic for the shared sports channel and Appendix C.4.

Run python code/check_overlap.py. Only the Python standard library is needed.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product

COUNTS = (18, 18, 1)
RATES = (F(3, 10), F(9, 16), F(24, 25))


def payment(x, y, z):
    # Utility is the first coordinate. A tie goes to the higher payment.
    return max((0, 0), (x+z-4, 4), (y+z-7, 7), (x+y+z-11, 11))[1]


def bound(x, y, z):
    return (5*(x+z-3) + 12*(y+z-6)) / F(23)


@lru_cache(None)
def best_block(x, y, z):
    """Return (guarantee, price, binding prefix size) for one disjoint block."""
    probs = [RATES[2]]*z + [RATES[1]]*y + [RATES[0]]*x
    best = F(0), 0, 0
    total = F(0)
    for j, prob in enumerate(probs, 1):
        total += prob
        for k in range(1, j+1):
            best = max(best, (k*(total-k+1)/(j-k+1), k, j))
    return best


def sports():
    triples = list(product(*(range(n+1) for n in COUNTS)))
    assert len(triples) == 722
    assert all(payment(*state) >= bound(*state) for state in triples)
    law = {(3, 6, 0): F(1, 25), (2, 5, 1): F(73, 184),
           (18, 6, 1): F(2573, 13800), (3, 18, 1): F(26, 69)}
    assert sum(law.values()) == 1 and min(law.values()) > 0
    means = tuple(sum(t[j]*p for t, p in law.items()) for j in range(3))
    assert means == tuple(n*q for n, q in zip(COUNTS, RATES))
    assert all(payment(*t) == bound(*t) for t in law)
    assert {payment(*t) for t in law} == {0, 4, 7}
    crossing = sum(payment(*t)*p for t, p in law.items())
    assert crossing == bound(*means) == F(3891, 1150)

    # Symmetry within each sport reduces all labeled splits to count triples.
    revenues = {}
    for left in triples:
        right = tuple(n-k for n, k in zip(COUNTS, left))
        revenues[left] = best_block(*left)[0] + best_block(*right)[0]
    best = max(revenues.values())
    assert best == revenues[0, 0, 1] == F(2703, 800)
    assert best_block(0, 0, 1)[:2] == (F(24, 25), 1)
    assert best_block(18, 18, 0)[:2] == (F(387, 160), 9)
    assert crossing - best == F(87, 18400)
    print(f"Checked {len(triples)} payment bounds and {len(revenues)} labeled splits.")
    print(f"Partition {best}, crossing {crossing}, gain {crossing-best}.")


def limiting_gain():
    """Appendix C.2 with two offers: parameters 1/3, 2/3, 1 in equal groups."""
    u = F(1, 3), F(2, 3), F(1)
    crossing = sum(x*x for x in u)
    # Two bundles: drop one group or let two groups share their mean.
    loss = min([x*x for x in u] +
               [(x-y)**2/2 for i, x in enumerate(u) for y in u[i+1:]])
    assert (crossing, loss) == (F(14, 9), F(1, 18))
    assert crossing/(crossing-loss) == F(28, 27)
    print(f"Limiting guarantees: crossing {crossing}, partition {crossing-loss}.")


def log_interval(x, n=30):
    """Enclose -log(x) by truncating the power series for 2*atanh(z)."""
    z = (1-x)/(1+x)
    assert 0 <= z < 1
    lo = 2*sum(z**(2*k+1)/(2*k+1) for k in range(n))
    return lo, lo + 2*z**(2*n+1)/((2*n+1)*(1-z*z))


def slopes(d, q):
    w = d + (1-d)*q
    return tuple((value/((1-d)*(1-q))-1-q*(1/w-1))/(1-q)
                 for value in log_interval(w))


def regular():
    u0, u1, v0, v1 = (F(j, 10000) for j in (3167, 3169, 3271, 3273))
    dx, dy = F(1, 1000), F(1, 50)
    for d, left, right in ((dx, u0, u1), (dy, v0, v1)):
        assert (1-d)-F(2, 3)*(1-d)**2 > F(3, 10)
        assert slopes(d, left)[0] > 0 > slopes(d, right)[1]
    s, delta = 10**6, F(1, 10**6)
    assert F(2, s) + delta < (2-dx-dy)/9
    assert F(3, 40)*(v0-u1)**2 > F(1, s) + delta == 2*delta
    lower = (F(995, 1000)-u1-v1)*(u0/(1-u0)+v0/(1-v0))
    upper = v1 + delta/F(3, 5)
    assert lower > F(333, 1000) > F(328, 1000) > upper
    print(f"Continuous example: gain divided by delta exceeds {float(lower-upper):.6f}.")


if __name__ == "__main__":
    sports()
    limiting_gain()
    regular()
    print("All overlap checks passed.")
