"""Check the worked examples and bounds in Robust Hiring Subsidies.

Run with python code/checks.py from the project root. No network access or
external solver is required. Assertions check computations, not theorems.
"""
import itertools
import numpy as np
from scipy.optimize import linprog
from economies import (X23, Z23, U23, circuit, curve, equilibrium,
                       flow_for_split, mixture, trails)


def compare(x, y, tol=1e-8):
    np.testing.assert_allclose(x, y, atol=tol, rtol=0)


def worked_examples():
    x = np.array([[.49, .01], [.50, .49]])
    s, t = 1-x.sum(1), 1-x.sum(0)
    Z = np.array([[2., 2.], [6., 2.]])
    y, s1, t1 = equilibrium(x, s, t, Z)
    currents = circuit(x, s, t, y, s1, t1, Z)
    compare(y, [[.36652, .03266], [.63285, .36652]], 5e-6)
    compare(currents[1, 0], -.11411, 5e-6)
    print("Two-by-two employment and signed current", y.sum(), currents[1, 0])

    assert len(list(trails(Z23, True))) == 18
    assert len(list(trails(Z23, False))) == 30
    assert not any(a < 0 for p, a in trails(Z23, True))
    bad = [p for p, a in trails(Z23, False) if a < 0]
    assert len(bad) == 2
    assert all({(0, 0), (1, 1)} <= set(p[::2]) for p in bad)
    print("Negative trails (one-based)",
          [[(i+1, j+1) for i, j in p] for p in bad])
    u, v = U23, Z23-U23
    compare([-u[0,0], v[1,0]-v[0,0], u[1,0]-u[1,1],
             v[0,1]-v[1,1], u[0,1]-u[0,2], -v[0,2]], 1/6)
    f = flow_for_split(X23, Z23, U23)
    compare(f, 1)
    print("Conditional infimum", X23.sum()-f)
    for h in (.01, .1, .5):
        table = X23.copy()
        table[0, 0] = h
        compare(flow_for_split(table, Z23, U23), h)
    A = curve()
    compare(A[-1, 1:5], [2.99652, 3.93199, 6.97538, 5.14258], 5e-6)
    print("Figure 2 at t=1", A[-1, :5])
    print("Maximum absolute mixture residual on the grid", A[:, -1].max())
    for eps, target in [(.05, 5.14258), (.01, 5.02810), (.002, 5.00559)]:
        y, _, err = mixture(eps)
        compare(y.sum(), target, 5e-6)
        print("Mixture share, total, residual", eps, y.sum(), err)


def fine_example():
    # Coarse types are ordered as in (c,a;b,0). Split category 2 on each side.
    # Use fine order (2A,1,2B) for workers and (2A,1,2B) for positions.
    cat = np.array([1, 0, 1])
    Z = np.array([[1., 1.], [1., 0.]])[np.ix_(cat, cat)]
    z = [(0,0), (1,0), (1,1), (2,1), (2,2)]
    assert sum((-1)**i*Z[e] for i,e in enumerate(z)) == -1
    # Both logit markets in Section 4.2 have exactly the same reported data.
    P = np.eye(2)[cat]
    base = np.array([[.5,.01,.01],[.5,.5,.01],[.01,.5,.5]])
    l = np.array([.5,.01,.01])
    r = l[::-1].copy()
    Y = P.T@base@P
    compare(Y, [[.50,.51],[.51,1.02]])
    compare(P.T@l, [.01,.51])
    compare(P.T@r, [.01,.51])
    compare(Y.sum(), 2.54)
    for c, targets in [(1., [2.5711, 2.5097]), (2., [2.5469, 2.5454])]:
        pay = np.array([[c,1.],[1.,0.]])
        fine = equilibrium(base, l, r, P@pay@P.T)[0].sum()
        coarse = equilibrium(Y, P.T@l, P.T@r, pay)[0].sum()
        compare([coarse, fine], targets, 5e-5)
        print("Joint payment, coarse and fine employment", c, coarse, fine)
    # Appendix C. A second fine table with fixed reported data.
    path = np.zeros((3,3))
    for e in z:
        path[e] = .5
    sl, sr = 1-path.sum(1), 1-path.sum(0)
    X, l, r = P.T@path@P, P.T@sl, P.T@sr
    # Add separate types for all remaining pair and unmatched masses.
    i = np.r_[cat, [0, 0, 1, 1, 0, 1]]
    j = np.r_[cat, [0, 1, 0, 1, 0, 1]]
    L, R = np.eye(2)[i], np.eye(2)[j]
    Y = np.zeros((9,9))
    Y[:3, :3] = path
    Y[3:7, 3:7] = np.diag((2-X).ravel())
    s, t = np.r_[sl, np.zeros(4), 1-l], np.r_[sr, np.zeros(4), 1-r]
    S = L@np.array([[1., 1.], [1., 0.]])@R.T
    dl, dr = L@L.sum(0), R@R.sum(0)
    qlim = 1/(1+np.exp(1/6))-.5
    for a in [1e-2,1e-4,1e-6]:
        x = (1-a)*Y + a*2/np.outer(dl, dr)
        u, v = (1-a)*s+a/dl, (1-a)*t+a/dr
        compare(L.T@x@R, 2.)
        compare(L.T@u, 1.)
        compare(R.T@v, 1.)
        y = equilibrium(x, u, v, S)[0]
        print("Fine logit example, epsilon and change in employment", a, y.sum()-x.sum())
    compare(y.sum()-x.sum(), qlim, 4e-5)
    assert y.sum() < x.sum()


def cost(x, z):
    # Solve the transport primal and additive-cover dual separately.
    m, n = x.shape
    G = np.vstack((np.kron(np.eye(m), np.ones((1,n))),
                   np.kron(np.ones((1,m)), np.eye(n))))
    b = np.r_[x.sum(1), x.sum(0)]
    a = linprog(-z.ravel(), A_eq=G, b_eq=b, method="highs")
    d = linprog(b, A_ub=-G.T, b_ub=-z.ravel(), method="highs")
    assert a.success and d.success
    compare(-a.fun, d.fun)
    compare((G.T@d.x-z.ravel())*a.x, 0.)
    return d.fun


def policies():
    for a,b,c in itertools.product(range(5),repeat=3):
        z = np.array([[c,a],[b,0.]])
        assert all(v>=0 for _,v in trails(z, False)) == (max(a,b)<=c<=a+b)
        x = np.array([[1+a, 2+b],[3+c, 1+a+b]], dtype=float)
        extra = (max(c-a-b,0)*min(x[1,0],x[0,1]) +
                 max(a+b-c,0)*min(x[0,0],x[1,1]))
        compare(cost(x,z), (x*z).sum()+extra)
    print("Checked 125 two-by-two schedules and costs.")


def reforms():
    # Logit market observed under a cap of one payment (Section 4.4).
    x = np.array([[.50, .49], [.49, .01]])
    s = np.array([.01, .50])
    cap = np.array([[1., 1.], [1., 0.]])
    lift = np.array([[1., 0.], [0., 0.]])
    stacked = equilibrium(x, s, s, lift)[0].sum()
    none = equilibrium(x, s, s, -cap)[0].sum()
    compare([none, x.sum(), stacked], [1.419, 1.490, 1.433], 5e-4)
    print("No subsidy, cap, both bonuses", none, x.sum(), stacked)


def jobs_at_risk():
    # Compare the bound in Section 5.3 with conditional losses in fine tables.
    rng = np.random.default_rng(1)
    cat = np.array([0, 0, 1, 1])
    P = np.eye(2)[cat]
    for _ in range(300):
        z = rng.integers(0, 4, (2, 2)).astype(float)
        x = rng.exponential(1., (4, 4))**2+1e-3
        zf = P@z@P.T
        u = zf*rng.uniform(0., 1., (4, 4))+rng.normal(0., 1., (4, 4))
        y = P.T@x@P
        assert flow_for_split(x, zf, u) <= cost(y, z)-(y*z).sum()+1e-7
    # The cap in the reported table of Section 4.2 attains the bound.
    # Types 0, 1, 2 form the path, and 3, 4 absorb the remaining hires.
    c = np.array([1, 0, 1, 0, 1])
    y = np.array([[.50, .51], [.51, 1.02]])
    cap = np.array([[1., 1.], [1., 0.]])
    L = np.eye(2)[c]
    x = np.zeros((5, 5))
    x[0,0] = x[1,1] = x[2,2] = .5
    x[3,4] = x[4,3] = .51
    x[4,4] = .02
    x = (1-1e-6)*x+1e-6*L@(y/np.outer(L.sum(0), L.sum(0)))@L.T
    compare(L.T@x@L, y)
    zf, g = L@cap@L.T, 1/6
    u = zf/2
    u[0,0] = -g
    u[1,0] = 1-(zf[0,0]-u[0,0]+g)
    u[1,1] = u[1,0]-g
    u[2,1] = 1-(zf[1,1]-u[1,1]+g)
    u[2,2] = u[2,1]-g
    risk = cost(y, cap)-(y*cap).sum()
    compare(risk, .5)
    compare(flow_for_split(x, zf, u), risk, 1e-5)
    print("Jobs at risk under the cap", risk)


def loss_bound():
    rng = np.random.default_rng(62171)
    for _ in range(40):
        x = rng.uniform(.01,2.,(3,3))
        l,r = rng.uniform(.01,2.,(2,3))
        z = rng.uniform(0.,6.,x.shape)
        y,ll,rr = equilibrium(x,l,r,z)
        circuit(x,l,r,y,ll,rr,z)
        upper = max(np.tanh(max(-a,0)/(4*len(p)))/len(p)
                    for p,a in trails(z,True))
        assert (x.sum()-y.sum())/(x.sum()+y.sum()) <= upper+1e-9
    # Approach the extremal ratio at a payment cap of six.
    ratio = (np.e+2)/(2*np.e+1)
    p = np.e/(1+np.e)
    for M in [1e1,1e2,1e3,1e4]:
        d = 1/M**2
        x = np.array([[p-d,d], [1-p,p-d]])
        s = np.array([M-p,d])
        y,_,_ = equilibrium(x,s,s[::-1],np.array([[0.,0.],[6.,0.]]))
        assert y.sum()/x.sum() >= ratio-1e-9
    compare(y.sum()/x.sum(), ratio, 4e-5)
    print("Capped bonus, approximate and limiting ratios", y.sum()/x.sum(), ratio)


if __name__ == "__main__":
    worked_examples()
    fine_example()
    policies()
    reforms()
    jobs_at_risk()
    loss_bound()
    print("All numerical checks passed.")

