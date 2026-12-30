"""Independent numerical checks for Robust Bundling. Run with python code/checks.py.

These are finite tests. The proofs in the manuscript establish the general results.
No data or functions from the figure generator are used.
"""
from fractions import Fraction as F
from itertools import product
from math import exp, log, sqrt, isclose

import numpy as np
from scipy.integrate import quad, cumulative_trapezoid
from scipy.optimize import brentq, linprog, minimize_scalar
from scipy.sparse import coo_matrix


def targets():
    # Direct maximization of the integrated lower quantile for two endpoints.
    out = []
    for name, Q, revenue, benchmark in [
            ("regular", lambda u: u/(1-u), 1, .216216595501873),
            ("MHR", lambda u: -log(1-u), exp(-1), .424672204146444)]:
        def objective(t):
            return (1-t) * quad(Q, 0, t, epsabs=1e-13)[0] / (t*revenue)
        t = minimize_scalar(lambda t: -objective(t), bounds=(.01,.99),
                            method="bounded", options={"xatol": 1e-13}).x
        c = objective(t)
        print(f"{name}: t={t:.8f}  lambda={c/(1-t):.8f}  c={c:.12f}")
        assert abs(c-benchmark)<1e-11
        assert abs(c-(1-t)**2 * Q(t)/revenue)<1e-7
        out.append(c)
    return out


def partitions(n):
    """Enumerate partitions as lists of disjoint bit masks."""
    if n==0:
        yield ()
    else:
        bit=1 << (n-1)
        for p in partitions(n-1):
            yield p+(bit,)
            for i in range(len(p)):
                yield p[:i]+(p[i] | bit,)+p[i+1:]


def enumerate_schedules(c_values):
    rng=np.random.default_rng(1023)
    total=0
    for n in range(1,8):
        parts=list(partitions(n))
        assert len(parts)==[1,2,5,15,52,203,877][n-1]
        for _ in range(4):
            r=sorted(rng.integers(1,21,n).tolist(),reverse=True)
            for c in (0.,*c_values,.5):
                groups=[[r[i] for i in range(n) if (s>>i)&1] for s in range(1<<n)]
                w=[max(max(v,default=0),c*sum(v)) for v in groups]
                best=np.zeros(n+1)
                for p in parts:
                    best[len(p)]=max(best[len(p)],sum(w[s] for s in p))
                W=np.maximum.accumulate(best)
                closed=[sum(r[:j])+max(r[j],c*sum(r[j:])) for j in range(n)]
                assert np.allclose(W[1:],closed,rtol=0,atol=1e-11)
                total+=len(parts)
                for f in [0,.6,3,8,19,38]:
                    net=max(W-np.arange(n+1)*f)
                    x=max([0]+[sum(r[:k])-k*f for k in range(1,n+1)])
                    y=c*sum(r)-f+max((1-c)*sum(r[:k])-k*f for k in range(n))
                    assert abs(net-max(x,y))<1e-10
    print(f"Partition and cost formulas checked over {total:,} partition evaluations.")


def grid_test(s=3, M=10):
    """Solve transport LPs directly. Round each U[0,4] value up to a grid.

    The grid revenue is an upper bound on continuous guaranteed revenue.
    Conversely, every grid coupling can be lifted within its cells, losing at
    most 4*s/M in total value, hence at most 4*s/M in revenue. The pointwise
    test uses the tighter price-shift bound on worst-case sales.
    """
    xyz=np.array(list(product(range(1,M+1), repeat=s)),dtype=int).T
    idx=np.arange(M**s)
    row=(xyz-1+M*np.arange(s)[:,None]).ravel()
    A=coo_matrix((np.ones(len(row)),(row,np.tile(idx,s))),
                 shape=(M*s,M**s)).tocsr()
    totals=xyz.sum(axis=0)
    delta=4*s/M
    rev=[]
    for j in range(s,s*M+1):
        p=4*j/M
        lp=linprog((totals>=j).astype(float),A_eq=A,b_eq=np.full(M*s,1/M),
                   bounds=(0,None),method="highs")
        assert lp.success
        lo=max(0.,1-p/(2*s))
        hi=min(1.,max(0.,1-(p-delta)/(2*s)))
        assert lo-1e-8<=lp.fun<=hi+1e-8
        rev.append(p*lp.fun)
    assert s/2-1e-8<=max(rev)<=s/2+delta+1e-8
    print(f"Uniform channels: {s} goods, {M} grid points per good, "
          f"{len(rev)} transport LPs, rounded-up optimum={max(rev):.6f}.")


def channel_plans():
    """Check the three price regions in Section 2.1 with exact fractions."""
    for m, k, q, v, cap, plans in [
            (10, 10, F(1, 20), 18, 58, (15, 19)),
            (2, 1, F(1, 10), 9, 10, (2, F(12, 5)))]:
        # m general-interest and k niche channels in the mixed bundle.
        # Up to 2m(1-q) the quadratic bound peaks at p=m.
        cutoff = 2*m*(1-q)
        peak = F(m, 2)
        assert m <= cutoff < cap
        assert m*(1-F(m, 2*m)) == peak
        # Above the cutoff the same q households can like all niche channels.
        assert q*cap <= peak
        # Above the cap use disjoint niche audiences, or place the one
        # niche audience at the bottom of both general-interest marginals.
        if k > 1:
            assert k*q <= 1 and 4*m+v == cap
        else:
            assert max(4*m, v+4*q*m) <= cap
        assert q*v == F(9, 10)
        assert (k+peak, k*q*v+F(m+k, 2)) == plans
        print(f"{m+2*k} channels, {k+1} bundles: guarantees {float(plans[0]):.2f}"
              f" and {float(plans[1]):.2f}.")
    # Changing the marginals at fixed separate revenues, unrestricted case.
    assert 20+10*F(9, 10) == 29
    assert (10+1, 10*F(9, 10)+1) == (11, 10)


def specialist():
    # Use the particular coefficients in Appendix B and a dense cumulative
    # integral, as opposed to adaptive quadrature and scalar optimization.
    u=np.arange(200001)/200000
    top=3.6+14.4*(u-.75)
    profiles=[]
    for name,z,a,b,ref in [("A",0,2.4,1.6,2.3561182537894805),
                           ("B",.45,24/7,4/7,2.4288119541698667)]:
        Q=top.copy()
        Q[u<=z]=a*u[u<=z]
        active=(u>z)&(u<=.75)
        w=u[active]
        Q[active]=(.9-b*(.75-w)**2)/(1-w)
        profiles.append(Q)
        income=(1-u)*Q
        assert np.min(np.diff(Q))>0 and np.min(np.diff(Q,n=2))>-1e-12
        assert np.max(np.diff(income,n=2))<1e-12
        k=np.argmax(income)
        assert u[k]==.75 and isclose(Q[k],3.6) and isclose(income[k],.9)
        h=np.zeros_like(u)
        h[1:]=(1-u[1:])*cumulative_trapezoid(Q,u)/u[1:]
        standard=2*u*(1-u)
        values=[0.]
        for mask in range(1,16):
            n_std=(mask & 7).bit_count()
            sp=(mask>>3)&1
            x=n_std*standard+sp*h
            values.append(max(1. if n_std else .9,x.max()))
        alternatives=sorted(((sum(values[i] for i in p),p)
                             for p in partitions(4) if len(p)<=2),reverse=True)
        best,plan=alternatives[0]
        val=values[1]+values[14]
        assert abs(val-ref)<1e-8
        assert (name=="A" and plan==(7,8)) or (name=="B" and 8 not in plan)
        assert abs(best-max(2.40,ref))<1e-8
        print(f"Market {name}: general-interest channel alone={val:.9f}, "
              f"golf channel alone=2.400000000, optimum={best:.9f}.")
    assert np.array_equal(profiles[0][u>=.75],profiles[1][u>=.75])
    assert 2*2*.90>.95+2.55+.04>3.2+.04


# Auxiliary law for the two endpoint classes: survival, its inverse, target, share.
AUX={"regular":(1., lambda y: 1/(1+y), lambda q: 1/q-1, .6838026238, .216216595501873),
     "MHR":(0., lambda y: np.exp(-y), lambda q: -np.log(q), .5693970959, .424672204146444)}


def share(t, q, name):
    """C(t,q) in Section 4.3, by quadrature of its definition (q<1)."""
    inv=AUX[name][2]
    z=inv(q)
    kink=[1-q] if 0<1-q<t else None
    return (1-t)/(t*q)*quad(lambda u: min(inv(1-u)/z,1),0,t,points=kink,limit=200)[0]


def kappa(q, name):
    """Closed form in the proposition on prices and sales rates."""
    _,_,inv,target,c=AUX[name]
    z=inv(q)
    if q<=1-target:
        return c*(1 if name=="regular" else exp(-1))/(z*q)
    A=log(1+z)/z if name=="regular" else (1-exp(-z))/z
    return (1-sqrt(1-A))**2/q


def smallest_maximum(values, n, sweeps=60):
    """Rearrange n copies of a sample to make the largest row sum small."""
    rng=np.random.default_rng(7)
    X=np.array([rng.permutation(values) for _ in range(n)]).T
    descending=np.sort(values)[::-1]
    for _ in range(sweeps):
        for j in range(n):
            X[np.argsort(X.sum(axis=1)-X[:,j]),j]=descending
    return X.sum(axis=1).max()


def sales_records():
    # Closed form against direct maximization over a grid of targets.
    grid=np.linspace(.01,.99,981)
    for name,qs in [("regular",(.01,.1,.25,.32,.5,.75,.9)),("MHR",(exp(-1),.4,.44,.5,.75,.9))]:
        _,_,_,target,c=AUX[name]
        for q in qs:
            best=max(share(t,q,name) for t in grid)
            assert abs(best-kappa(q,name))<2e-5
            assert share(target,q,name)>=c-1e-9
    assert abs(kappa(.5,"regular")-.3979)<5e-5 and abs(kappa(.5,"MHR")-.4458)<5e-5
    assert abs(.1+.9*kappa(.5,"regular")-.4581)<5e-5
    assert abs(.1+.9*kappa(.5,"MHR")-.5012)<5e-5

    # Marginals from the appendix that approach the bound on lower means.
    for name,z in [("regular",1.),("regular",3.),("MHR",log(2))]:
        beta,G=AUX[name][:2]
        for d in (.1,.01):
            m=1/(1+beta*z)
            k=(1-d*m/2)/(z-d/2)
            y=np.linspace(0,60,600001)
            slope=np.where(y<=z-d,k,np.where(y<=z,k+(m-k)*(y-z+d)/d,
                           m*np.exp(-(np.maximum(y,z)-z)/d)))
            g=cumulative_trapezoid(slope,y,initial=0)
            virtual=g-(1+beta*y)*slope
            assert abs(y[np.argmax(g*G(y))]-z)<1e-3
            assert np.min(np.diff(virtual)-(1-beta)*np.diff(g))>-1e-9
            assert np.max(np.abs(g-np.minimum(y/z,1)))<=1.05*d

    # Numerical evidence, not a proof, that the bundle guarantee is close to exact.
    for name in AUX:
        inv=AUX[name][2]
        for n in (3,5):
            upper=0
            for t in np.linspace(.35,.7,36):
                u=t*(np.arange(1000)+.5)/1000
                upper=max(upper,(1-t)*smallest_maximum(np.minimum(inv(1-u)/inv(.5),1),n))
            gap=upper/(.5*n)-kappa(.5,name)
            assert abs(gap)<2e-3
            print(f"Sales records, {name}, {n} goods: share={kappa(.5,name):.6f}, "
                  f"rearrangement gap={gap:.6f}")

    # Four channels. Guarantees from regularity, prices, and sales rates.
    std=np.array([share(t,.5,"regular") for t in grid])
    sp=.9*np.array([share(t,.25,"regular") for t in grid])
    alone_sp=.9+max(1,np.max(3*std))
    alone_std=1+max(1,np.max(2*std+sp))
    assert abs(alone_sp-2.094)<5e-4 and abs(alone_std-2.042)<5e-4
    print(f"Four channels from records: golf channel alone={alone_sp:.6f}, "
          f"general-interest channel alone={alone_std:.6f}.")


def random_price():
    # Best interval for the log-uniform price of a bundle of uniform goods.
    x=brentq(lambda x: log(1/x)+1-1/(2*x),.05,.4)
    best=minimize_scalar(lambda x: -4*(.5-x)/log(1/x),bounds=(.01,.49),
                         method="bounded",options={"xatol":1e-12})
    assert abs(-best.fun-4*x)<1e-10 and abs(4*x-.7467)<5e-5
    assert round(80*x, 2) == 14.93 and round(9+80*x, 2) == 23.93
    # Expected payment by quadrature for several bundle values, b=1.
    for v in (.1,.3,.7,1.):
        paid=quad(lambda p: 1/log(1/x),x,v)[0] if v>x else 0
        assert abs(paid-max(v-x,0)/log(1/x))<1e-12
    print(f"Random price: x={x:.8f}, share of separate revenue={4*x:.8f}.")


def ranking():
    # J uniform goods and J truncated auxiliary goods, all with revenue one.
    for name,J,cutoffs in [("regular",5,(1e2,1e4,1e6)),("MHR",3,(5,10,20))]:
        _,G,inv,_,c=AUX[name]
        for H in cutoffs:
            mass=1-G(H)
            Q=lambda u: inv(1-u*mass)
            rho=-minimize_scalar(lambda u: -(1-u)*Q(u),bounds=(1e-9,1-1e-9),
                                 method="bounded",options={"xatol":1e-12}).fun
            cH=-minimize_scalar(lambda t: -(1-t)/t*quad(Q,0,t)[0],bounds=(.05,.95),
                                method="bounded").fun/rho
            ratio=(J+max(1,cH*J))/(1.5*J)
        assert abs(ratio-2*(1+c)/3)<2e-3
        print(f"Ranking by revenue, {name}: ratio={ratio:.6f}, "
              f"limit={2*(1+c)/3:.6f}, lower bound={2*c:.6f}.")


if __name__=="__main__":
    channel_plans()
    enumerate_schedules(targets())
    grid_test(2,16)
    grid_test(3,12)
    grid_test(4,6)
    specialist()
    sales_records()
    random_price()
    ranking()
    print("All checks passed.")
