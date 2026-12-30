"""Numerical economies for Robust Hiring Subsidies. All amounts are in joint surplus."""
import numpy as np
from scipy.optimize import root, least_squares
from scipy.special import softmax

def equilibrium(x, left, right, Z):
    """Choo-Siow from a positive table and the change in joint surplus."""
    m,n = x.shape
    def state(log_ratio):
        a,b=log_ratio[:m],log_ratio[m:]
        return x*np.exp((Z+a[:,None]+b)/2),left*np.exp(a),right*np.exp(b)
    def errors(log_ratio):
        y,l,r=state(log_ratio)
        return np.r_[(y-x).sum(1)+l-left,(y-x).sum(0)+r-right]
    sol=root(errors,np.zeros(m+n),tol=1e-12)
    assert max(abs(errors(sol.x)))<1e-10
    return state(sol.x)

def trails(z, simple):
    """Yield worker-to-job paths (simple=True) or trails (False), with sums."""
    def extend(v,seen,edges,value):
        if v[0]=='R':
            yield edges,value
        for e in np.ndindex(z.shape):
            i,j=e
            if v!=('L',i) and v!=('R',j): continue
            w=('R',j) if v[0]=='L' else ('L',i)
            if e in edges or (simple and w in seen): continue
            yield from extend(w,seen|{w},edges+(e,),value+(-1)**len(edges)*z[e])
    for i in range(len(z)):
        yield from extend(('L',i),{('L',i)},tuple(),0)

def circuit(x,l,r,y,ll,rr,Z):
    """Return auxiliary currents and check the finite-change identity."""
    def lm(a,b):
        delta=np.log(b/a)
        return np.divide(b-a,delta,out=a.copy(),where=(delta!=0))
    m,n=x.shape
    B=np.zeros((m+n,x.size))
    for k,(i,j) in enumerate(np.ndindex(x.shape)):
        B[i,k]=1
        B[m+j,k]=-1
    c=lm(x,y).ravel()
    d=2*lm(np.r_[l,r],np.r_[ll,rr])
    h=np.linalg.solve((B*c)@B.T+np.diag(d),d*np.r_[np.ones(m),np.zeros(n)])
    current=c*(B.T@h)
    assert abs((y-x).sum()-current@Z.ravel()/2)<1e-10
    return current.reshape(x.shape)

def flow_for_split(x,Z,u):
    """Conditional loss, at a specified split, solved by a linear program."""
    from scipy.optimize import linprog
    v=Z-u
    m,n=x.shape
    N=2*x.size
    source,sink=N,N+1
    arcs=[]
    for i,j in np.ndindex(x.shape):
        L=i*n+j
        R=L+x.size
        arcs.extend([(R,L,x[i,j]),(L,R,None)])
        if v[i,j]<0: arcs.append((source,R,None))
        if u[i,j]<0: arcs.append((L,sink,None))
        for c in range(n):
            if u[i,c]>u[i,j]: arcs.append((L,i*n+c,None))
        for a in range(m):
            if v[a,j]>v[i,j]: arcs.append((a*n+j+x.size,R,None))
    M=np.zeros((N+2,len(arcs)))
    for j,(head,tail,bound) in enumerate(arcs):
        M[head,j]=1
        M[tail,j]=-1
    res=linprog(-M[source],A_eq=M[:N],b_eq=np.zeros(N),bounds=[(0,cap) for _,_,cap in arcs],method='highs')
    assert res.success
    return -res.fun

# Table with two worker types and three job types (1-based labels in paper).
Z23 = np.array([[1.,2.,1.],[2.,1.,1.]])
U23 = np.array([[-1.,8.,7.],[4.,3.,0.]])/6
X23 = np.ones_like(Z23)
# Order is 0,...,K-1 for partners and -1 for the outside option.
WORKERS = [[(0,-1),(1,1),(2,1),(-1,-1)],[(0,0),(1,0),(2,2),(-1,-1)]]
JOBS = [[(0,1),(1,1),(-1,-1)],[(0,0),(1,0),(-1,-1)],[(0,-1),(1,1),(-1,-1)]]

def build_side(types, eps):
    """Return a demand function calibrated at zero systematic utilities."""
    scale=eps/10
    groups=[]
    for pairs in types:
        count=len(pairs)
        A=np.full((count,count),-10.)
        for g,(i,j) in enumerate(pairs):
            A[g,i]=0.
            if i!=j:
                A[g,j]=-1/12
        P=softmax(A/scale,axis=1)
        w=np.linalg.solve(P.T,np.ones(count))
        assert w.min()>0 and abs(w.sum()-count)<1e-10
        groups.append((A,w))
    def demand(d):
        out=[]
        for row,(A,w) in zip(d,groups):
            b=np.append(row,0.)
            q=eps*len(b)*softmax(b)+(1-eps)*w@softmax((A+b)/scale,axis=1)
            out.append(q[:-1])
        return np.array(out)
    return demand

def mixture(eps, t=1., initial=None):
    """Equilibrium of the fixed mixture after adding t times Z23."""
    W=build_side(WORKERS,eps)
    J=build_side(JOBS,eps)
    assert np.max(abs(W(0*Z23)-X23))<1e-11
    assert np.max(abs(J(0*Z23.T)-X23.T))<1e-11
    def f(u):
        a=u.reshape(Z23.shape)
        return (W(a)-J((t*Z23-a).T).T).ravel()
    if initial is None:
        initial=t*U23
    s=root(f,initial.ravel(),tol=1e-11)
    err=np.max(abs(f(s.x)))
    if not err<1e-10:
        s=least_squares(f,initial.ravel(),ftol=1e-14,gtol=1e-14,xtol=1e-14,max_nfev=1800)
        err=np.max(abs(f(s.x)))
    if not err<1e-9:
        raise ArithmeticError((eps,t,err))
    u=s.x.reshape(Z23.shape)
    return W(u),u,err

def curve(eps=.05):
    ts=np.linspace(0.,1.,201)
    u=np.zeros_like(Z23)
    result=[]
    for t in ts:
        a=equilibrium(X23,np.ones(2),np.ones(3),t*Z23)[0]
        b,u,err=mixture(eps,t,u)
        result.append([t,a[Z23==2].sum(),b[Z23==2].sum(),a.sum(),b.sum(),err])
    return np.array(result)
