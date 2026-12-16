"""Frontier with both sides informed in Figure 3(b) (Example 1, Q, V ~ U[1,3]).

For each ceiling s on secure seller profit in [27, 48] (units of 1/24), the
script maximizes total surplus W over matchings with K <= s. Each matching is
discretized as conditional survival functions of V given Q on an n-point grid,
and the problem is a linear program (SciPy/HiGHS). It solves n = 48 and n = 96,
Richardson-extrapolates (2 W_96 - W_48), and substitutes the exact endpoints
W = 99.80 at s = 27 (Extension E3) and W = 104 at s = 48 (PAM).
The buyer frontier is b = W(s) - s, from 72.80 at s = 27 to 56 at s = 48.

It also prints the envelope values Val_alpha = max_s [W(s) - alpha s] for the
thin lines b + (1 - alpha) s = Val_alpha drawn in Figure 3(b).

Output: frontier.csv next to this script. Run from code/:  python frontier.py  (~40 s)
"""
from pathlib import Path
import numpy as np
import scipy
from scipy import sparse as sp
from scipy.optimize import linprog
from math import log

def solve(n):
    w = 2/n
    q = 1+w*(np.arange(n)+.5)
    v = q-w/2
    eye = sp.eye(n,format='csr')
    eq = sp.hstack([sp.kron(np.ones((1,n)),eye),sp.csr_matrix((n,n))],format='csr')
    desc = sp.diags([-np.ones(n-1),np.ones(n-1)], [0,1],shape=(n-1,n))
    ub = sp.bmat([[sp.kron(eye,desc),None],
                  [sp.kron(eye,sp.diags(v)), -sp.kron(eye,np.ones((n,1)))],
                  [None,sp.csr_matrix(np.ones((1,n))/n)]],format='csr')
    objective = np.r_[-np.outer(q, np.r_[q[0],np.full(n-1,w)]).ravel()/n,np.zeros(n)]
    def row(s):
        result=linprog(objective,A_ub=ub,b_ub=np.r_[np.zeros(ub.shape[0]-1),s/24],
                    A_eq=eq,b_eq=n-np.arange(n),bounds=[(0,1)]*(n*n)+[(0,3)]*n,
                    method='highs-ipm')
        assert result.success, result.message
        x=result.x[:n*n].reshape(n,n)
        assert np.max(np.abs(x.mean(0)-(1-np.arange(n)/n)))<1e-6
        assert np.max(x*v,axis=1).mean()<=s/24+1e-6
        return -result.fun*24
    return np.array([row(s) for s in levels])

levels=np.r_[27,27.25,27.5,28,28.5,np.arange(29,49,1.0)]
if __name__=='__main__':
    folder=Path(__file__).resolve().parent
    print('numpy',np.__version__,'scipy',scipy.__version__)
    a,b=solve(48),solve(96)
    W=2*b-a
    exact=24*(10/3-875/192*log(5/2)+9/64*log(3/2)+9/2*log(3))
    print('Endpoint errors before substitution',W[0]-exact,W[-1]-104)
    W[0], W[-1]=exact,104
    W=np.minimum(W,104)  # extrapolation can overshoot 104 near s=48
    np.savetxt(folder/'frontier.csv',np.c_[levels,a,b,W,W-levels],delimiter=',',
               header='S,W48,W96,W_extrapolated_with_exact_endpoints,B',fmt='%.8f')
    print(np.c_[levels,W,W-levels])
    for alpha in (.25,.5,.75):
        val=W-alpha*levels
        i=val.argmax()
        print(f'alpha={alpha}: Val_alpha={val[i]:.3f} (tangent near s={levels[i]})')

