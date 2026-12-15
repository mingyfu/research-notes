"""Tables 1, 2 and S1 for the one-large-two-small version of Example 1.

Full information: the developer's revenue-maximizing menu by linear programming, ties broken for the firm.
Scores: concentrated grouping gives Y - R (Theorem 1); other groupings give an upper bound,
potential output less the largest of the single-service prices of separate values, the total, and large alone plus the small pair.
Run: python3 example1_large_small_table.py
"""
import math, itertools, numpy as np
from decimal import Decimal, ROUND_CEILING
from scipy.optimize import brentq, linprog, minimize_scalar
S=0.5; TC=0.2; SEN=0.25; ML,MS=1/3,1/2
A={'sen':4.0,'jun':1.0}
def mq(x): return TC+(1-TC)*x
def floorq(x):
    m=mq(x)
    if x<=1e-12: return TC
    if x>=1-1e-12: return 1.0
    if m<=TC*(1+math.log(1/TC)): return TC
    return brentq(lambda f: f*(1+math.log(1/f))-m, TC, 1.0)
def optimal_sorting(m):
    def firm(xs):
        xj=(m-SEN*xs)/(1-SEN)
        if xj<0 or xj>1: return -1e9
        return SEN*A['sen']*(mq(xs)-S*floorq(xs))+(1-SEN)*A['jun']*(mq(xj)-S*floorq(xj))
    xs=minimize_scalar(lambda x:-firm(x),bounds=(max(0,(m-.75)/.25),min(1,m/.25)),method='bounded',options={'xatol':1e-12}).x
    return xs,(m-SEN*xs)/(1-SEN)
def eff(m): return min(1,m/SEN),max(0,(m-SEN)/(1-SEN))
SORT={'Efficient':{'L':eff(ML),'S':eff(MS)},'Unsorted':{'L':(ML,ML),'S':(MS,MS)},
      'Partial':{'L':optimal_sorting(ML),'S':optimal_sorting(MS)}}
PAT=[(l,n) for l in (0,1) for n in (0,1,2)]
def glaw(xl,xs,g):
    if g=='Independent':
        b={2:xs**2,1:2*xs*(1-xs),0:(1-xs)**2}
        return {(l,n):(xl if l else 1-xl)*b[n] for l,n in PAT}
    if g=='Concentrated':
        out={p:0.0 for p in PAT}; cuts=sorted({0.0,xl,xs,1.0})
        for lo,hi in zip(cuts[:-1],cuts[1:]):
            u=.5*(lo+hi); out[(int(u<xl),2*int(u<xs))]+=hi-lo
        return out
    res=linprog([(2*l+n)**2 for l,n in PAT],A_eq=[[1]*6,[l for l,n in PAT],[n for l,n in PAT]],b_eq=[1,xl,2*xs],bounds=[(0,1)]*6,method='highs')
    return dict(zip(PAT,res.x))
def vectors(title,law):
    a=A[title]; vl=lambda s: S*2*a*(1 if s else TC); vs=lambda s: S*a*(1 if s else TC)
    V=[];P=[]
    for (l,n),p in law.items():
        if p<1e-12: continue
        if n==1:
            for sl in [(1,0),(0,1)]:
                V.append([vl(l),vs(sl[0]),vs(sl[1])]);P.append(p/2)
        else:
            V.append([vl(l),vs(n==2),vs(n==2)]);P.append(p)
    return np.array(V),np.array(P)
def dev_lp(X,P,*,deterministic=False):
    """developer's revenue-max mechanism vs posterior vectors X (K x 3) with probs P; favorable selection.
    returns revenue, expected served value"""
    K,k=X.shape; nv=K*(k+1)
    qi=lambda t,j:t*(k+1)+j; ti=lambda t:t*(k+1)+k
    rows=[];b=[]
    for t in range(K):
        for s in range(K):
            if s==t: continue
            r=np.zeros(nv)
            r[[qi(t,j) for j in range(k)]]-=X[t]; r[[qi(s,j) for j in range(k)]]+=X[t]
            r[ti(t)]+=1; r[ti(s)]-=1; rows.append(r); b.append(0)
        r=np.zeros(nv); r[[qi(t,j) for j in range(k)]]-=X[t]; r[ti(t)]+=1; rows.append(r); b.append(0)
    c=np.zeros(nv); c[[ti(t) for t in range(K)]]=-P
    bnd=[(0,1) if i%(k+1)<k else (None,None) for i in range(nv)]
    # Without lotteries each allocation is binary. Payments remain continuous.
    solver = dict(bounds=bnd, method='highs')
    if deterministic:
        solver.update(integrality=np.tile([1]*k + [0], K), options={'mip_rel_gap': 0.0})
    r1=linprog(c,A_ub=np.array(rows),b_ub=b,**solver)
    if not r1.success:
        raise RuntimeError(r1.message)
    R=-r1.fun
    c2=np.zeros(nv)
    for t in range(K): c2[[qi(t,j) for j in range(k)]]=-P[t]*X[t]
    r2=linprog(c2,A_ub=np.vstack([rows,c]),b_ub=b+[-R+1e-9*(1+abs(R))],**solver)
    if not r2.success:
        raise RuntimeError(r2.message)
    return R,-r2.fun
def firm_given(V,P,X,PX):
    """firm payoff per rep of a title: potential output - unserved value - payments"""
    Y=2*(P@V.sum(1)); R,served=dev_lp(X,PX); 
    return Y-((PX*X.sum(1)).sum()-served)-R, R, Y-((PX*X.sum(1)).sum()-served)
def r_dist(vals,probs):
    vals=np.array(vals,float);probs=np.array(probs,float);mean=vals@probs
    if np.ptp(vals)<1e-12: return mean
    ts=np.unique(np.concatenate([vals,np.linspace(0,vals.max(),801)]))
    def Em(r,b,t):
        if t<=r: return t
        return r+r*math.log(min(t,b)/r)
    def ok(r):
        try: b=brentq(lambda b: r*(1+math.log(b/r))-mean, r, 1e4)
        except ValueError: return False
        if b>vals.max()+1e-10: return False
        return all(Em(r,b,t)>=np.minimum(vals,t)@probs-1e-12 for t in ts)
    lo,hi=1e-9,mean
    for _ in range(50):
        mid=(lo+hi)/2
        if ok(mid): hi=mid
        else: lo=mid
    return hi
def agg(V,P,f):
    d={}
    for v,p in zip(V,P):
        key=round(f(v),10); d[key]=d.get(key,0)+p
    return list(d.keys()),list(d.values())
def upper(V,P):
    Y=2*(P@V.sum(1))
    sep=sum(r_dist(*agg(V,P,lambda v,j=j:v[j])) for j in range(3))
    bun=r_dist(*agg(V,P,lambda v:v.sum()))
    mix=r_dist(*agg(V,P,lambda v:v[0]))+r_dist(*agg(V,P,lambda v:v[1]+v[2]))
    return Y-max(sep,bun,mix), dict(sep=sep,bun=bun,mix=mix)
def upper_entry(value):
    """Round an upper bound upward, preserving exact thousandths."""
    return Decimal(str(value)).quantize(Decimal('0.001'), rounding=ROUND_CEILING)

# Central purchasing captures the base return only. Table 1 reports
# this benchmark and four selected rows of Table S1.
central = sum(w * A[t] * (mq(eff(ML)[j]) + mq(eff(MS)[j]))
              for j, (t, w) in enumerate((('sen', SEN), ('jun', 1-SEN))))
print(f"Centralized|-|-|{2*central:.3f}|{central:.3f}|{central:.3f}")
for s in ['Efficient','Partial','Unsorted']:
  for g in ['Spread evenly','Independent','Concentrated']:
    full={'firm':0,'pay':0,'out':0}; sc={'firm':0,'pay':0,'out':0,'ub':0}
    for title,w in [('sen',.25),('jun',.75)]:
        i=0 if title=='sen' else 1
        V,P=vectors(title,glaw(SORT[s]['L'][i],SORT[s]['S'][i],g))
        f,R,out=firm_given(V,P,V,P); full['firm']+=w*f; full['pay']+=w*R; full['out']+=w*out
        if (s,g,title)==('Partial','Independent','jun'):
            deterministic_revenue, _ = dev_lp(V,P,deterministic=True)
            lottery_revenue = R
        Y=2*(P@V.sum(1)); Rs=sum(r_dist(*agg(V,P,lambda v,j=j:v[j])) for j in range(3))
        ub,_=upper(V,P)
        sc['out']+=w*Y; sc['pay']+=w*Rs; sc['firm']+=w*(Y-Rs); sc['ub']+=w*ub
    print(f"{s}|{g}|Full|{full['out']:.3f}|{full['pay']:.3f}|{full['firm']:.3f}")
    if g=='Concentrated': print(f"{s}|{g}|Scores|{sc['out']:.3f}|{sc['pay']:.3f}|{sc['firm']:.3f}")
    else: print(f"{s}|{g}|Scores|-|-|<= {upper_entry(sc['ub'])}")

print(f'Partial independent juniors: lotteries {lottery_revenue:.6f}, deterministic {deterministic_revenue:.6f}')

def score_mass(x, scale, steps):
    """Posterior value divided by productivity, rounded down to a grid."""
    r = floorq(x)
    cap = min(1., r * math.exp(mq(x)/r - 1))
    t = np.arange(steps + 1) / steps
    tail = np.minimum(1., scale*r / np.maximum(t, scale*r))
    tail[t > scale*cap + 1e-14] = 0.
    return -np.diff(np.r_[tail, 0.])


def independent_bundle(sorting, steps=100000):
    """Independent tasks and independent single-service experiments by title."""
    from scipy.signal import fftconvolve
    lower = separate = error = 0.
    for j, title in enumerate(('sen', 'jun')):
        xl, xs = (SORT[sorting][k][j] for k in ('L', 'S'))
        large = score_mass(xl, 1., steps)
        small = score_mass(xs, .5, steps)
        mass = fftconvolve(large, fftconvolve(small, small))
        assert abs(mass.sum() - 1.) < 1e-10
        price = A[title]*np.arange(len(mass))/steps
        rev = np.max(price * np.cumsum(mass[::-1])[::-1])
        sep = A[title]*(floorq(xl) + floorq(xs))
        # Each of three values loses at most a/steps from rounding down.
        eps = 3*A[title]/steps
        w = SEN if j == 0 else 1-SEN
        lower += w*rev
        separate += w*sep
        error += w*eps
        print(f'{sorting} {title}: bundle [{rev:.6f}, {rev+eps:.6f}], separate {sep:.6f}')
    print(f'{sorting} total: bundle [{lower:.6f}, {lower+error:.6f}], '
          f'separate {separate:.6f}, gain {lower/separate-1:.3%} to {(lower+error)/separate-1:.3%}')


if __name__ == '__main__':
    for sorting in ('Efficient', 'Partial'):
        independent_bundle(sorting)
