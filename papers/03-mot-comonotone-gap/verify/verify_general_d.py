"""Checks of the results for any number of assets. Python 3.9+, NumPy and SciPy.

  python3 verify_general_d.py              exact checks and 100 sampled markets per dimension
  python3 verify_general_d.py --fuzz N     the same with N sampled markets per dimension
  python3 verify_general_d.py --full       2,000 markets in each of the dimensions 3 to 6

Exact part, in rational arithmetic. Linear programs for the two sharpness families, the unit
range lower bound and two diagnostic markets in dimensions 2 to 6 are certified by a primal
plan and a dual hedge of equal value. The three-path market and the rearrangement behind the
three-path theorem are checked at rational parameters.

Sampled part, in floating point. Every inequality in the chain from the pricing gap to the
volatility bound is tested, including the performance of the averaged mixture, and the known
values are compared with the solver. A failed check raises an exception, so the exit status
is nonzero. The proofs in the paper do not depend on this file.
"""
import os
for name in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS','VECLIB_MAXIMUM_THREADS'):
    os.environ[name]='1'
import argparse, itertools, math, multiprocessing as mp, random, warnings
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog, OptimizeWarning
from scipy.sparse import coo_matrix
warnings.filterwarnings('ignore', category=OptimizeWarning, message='Unrecognized options.*')

def require(ok,*msg):
    if not ok: raise ArithmeticError(msg)

def edges(n):return itertools.combinations(range(n),2)

def law(items):
    a={}
    for v,p in items:
        if p:a[v]=a.get(v,0)+p
    return tuple(zip(*sorted(a.items())))

def binary(rows,scale=1):
    x,p=law(rows)
    r=sum(a*b for a,b in zip(x,p))
    return tuple(scale*a for a in x),p,(0,scale),(1-r,r)

def spike(h,p,c):
    return (0,),(F(1),),*law([(-c*p,h*(1-p)),(0,1-h),(c*(1-p),h*p)])

def nested(d,n):
    # Nested high rows of mass n**-i and one rare spike.
    m=d-1
    h=[F(1)/n**(i+1) for i in range(m)]
    r=h[-1]/n
    return [binary([(0,1-b),(r/b,b)]) for b in h]+[spike(h[-1],F(1)/n,n)]

def blocks(counts,b,h,p,c):
    # Moving leaves, with counts[i] copies of leaf i and b copies of the last asset.
    # Leaves numbered from the bottom of the rank interval.
    m=len(counts)
    return [binary([(0,i*h),(p,h),(1,1-(i+1)*h)]) for i,k in enumerate(counts)
            for _ in range(k)]+[spike(h,p,c)]*b

def rankgrid(m):
    cut=sorted(set([0,1]+[z for a in m for z in list(itertools.accumulate(a[1]))[:-1]]))
    if all(isinstance(x,(F,int)) for a in m for x in a[1]):
        # For each rank interval take its right endpoint, with left quantiles.
        return np.array([[sum(b<u for b in itertools.accumulate(a[1])) for a in m]
                         for u in cut[1:]]), [b-a for a,b in zip(cut,cut[1:])]
    cut=np.unique(np.round(cut,13))
    mid=(np.array(cut[:-1],float)+np.array(cut[1:],float))/2
    return np.array([np.searchsorted(np.cumsum(np.array(a[1],float)),mid) for a in m]).T, [b-a for a,b in zip(cut,cut[1:])]

@lru_cache(maxsize=128)
def grid(shape):return np.indices(shape).reshape(len(shape),-1).T.copy()

def columns(m,up):
    # If x is a terminal endpoint, martingality forces y=x in that cell.
    choices=[]
    for x,_,y,_ in m:
        choices.append([([0] if a==y[0] else [len(y)-1] if a==y[-1] else list(range(len(y)))) for a in x])
    if not up:
        options=[np.array([(j,k) for j,z in enumerate(v) for k in z]) for v in choices]
        g=grid(tuple(map(len,options)))
        pairs=np.array([v[j] for v,j in zip(options,g.T)])
        a,t=pairs[:,:,0].T,pairs[:,:,1].T
        shape=tuple(len(v) for v in choices)
        return grid(shape),None,np.ravel_multi_index(a.T,shape),t
    rows,p=rankgrid(m)
    parts=[]
    for row in rows:
        opts=[v[j] for v,j in zip(choices,row)]
        g=grid(tuple(map(len,opts)))
        parts.append(np.array([np.array(v)[j] for v,j in zip(opts,g.T)]).T)
    return rows,p,np.repeat(np.arange(len(rows)),list(map(len,parts))),np.vstack(parts)

def certify(parts,rhs,c,sol):
    # All coefficients and RHS are original fractions. HiGHS only suggests
    # witnesses. Check primal equations, signs, every dual column and equality.
    # The reconstruction rounds to bounded denominators. It can fail for markets
    # with very small masses (for example the nested family with seven assets).
    # Such a failure raises an error. It never accepts an unproved value.
    for bound in (10000,1000000,100000000):
        mass=[F(float(u)).limit_denominator(bound) for u in sol.x]
        price=[F(float(-u)).limit_denominator(bound) for u in sol.eqlin.marginals]
        if min(mass)<0:continue
        lhs=[0]*len(rhs); hedge=[0]*len(c)
        for ix,jx,coef in parts:
            for i,j,v in zip(ix,jx,coef):
                if mass[j]:lhs[i]+=mass[j]*v
                if price[i]:hedge[j]+=price[i]*v
        if lhs!=rhs or any(a<b for a,b in zip(hedge,c)):continue
        obj=sum(u*v for u,v in zip(c,mass))
        if obj==sum(u*v for u,v in zip(rhs,price)):return obj
    raise ArithmeticError(('rational reconstruction',len(c)))

def solve(m,up,exact=False,detail=False):
    rows,p,a,t=columns(m,up)
    n=len(a); N=len(rows); d=len(m)
    cols=np.arange(n);parts=[];rhs=[]
    def add(ix,jx,coef,b):
        parts.append((ix+len(rhs),jx,coef))
        rhs.extend(b)
    one=np.ones(n,dtype=int) if not exact else [1]*n
    if up:add(a,cols,one,p)
    else:
        add(np.zeros(n,int),cols,one,[1])
        for i,(_,pr,_,_) in enumerate(m):
            j=rows[a,i];k=cols[j>0]
            if len(k):add(j[k]-1,k,[1]*len(k),pr[1:])
    Y=[]
    for i,(x,_,y,q) in enumerate(m):
        # Omitted endpoint masses follow from total mass and expectation.
        j=t[:,i]; k=cols[(j>0)&(j<len(y)-1)]
        if len(k):add(j[k]-1,k,[1]*len(k),q[1:-1])
        typ=object if exact else float
        b=np.asarray(y,typ)[j];Y.append(b)
        diff=b-np.asarray(x,typ)[rows[a,i]]
        k=cols[diff!=0]
        if len(k):
            ids,idx=np.unique(a[k],return_inverse=True)
            add(idx,k,diff[k] if exact else diff[k]/(y[-1]-y[0]),[0]*len(ids))
    cost=sum(Y[i]*Y[j] for i,j in edges(d))
    ix,jx,v=[np.concatenate(z) for z in zip(*parts)]
    A=coo_matrix((np.asarray(v,float),(ix,jx)),shape=(len(rhs),n)).tocsc()
    b=np.array(rhs,float);c=np.array(cost,float)
    unit=1. if exact else max(1.e-12,abs(c).max())
    for method,presolve in [('highs-ds',True),('highs-ds',False),('highs-ipm',True),('highs-ipm',False)]:
        s=linprog(-c/unit,A_eq=A,b_eq=b,method=method,options=dict(threads=1,presolve=presolve,
              primal_feasibility_tolerance=1.e-9,dual_feasibility_tolerance=1.e-9))
        if not s.success or max(abs(A@s.x-b))>1.e-8 or min(s.x)<-1.e-8:continue
        if max(A.T@s.eqlin.marginals+c/unit)>1.e-8 or abs(b@s.eqlin.marginals-s.fun)>1.e-8:continue
        if exact:
            try:value=certify(parts,rhs,cost,s)
            except ArithmeticError:
                if presolve:continue
                raise
        else:value=-unit*s.fun
        if not detail:return value
        K=[]
        for i,z in enumerate(m):
            l=len(z[2])
            K.append(np.bincount(a*l+t[:,i],weights=s.x,minlength=N*l).reshape(N,l)/np.array(p,float)[:,None])
        return value,{tuple(row):j for j,row in enumerate(rows)},K
    raise RuntimeError(s.message)

def exact_case(m,g,h,tag,prices=None):
    # prices, if given, are the stated values of V, the restricted V and the pair sum.
    v=solve(m,False,True);u=solve(m,True,True)
    W=0
    for i,j in edges(len(m)):
        pair=[m[i],m[j]]
        w=solve(pair,False,True)
        require(w==solve(pair,True,True),'pair',i,j)
        W+=w
    require(v-u==g and W-u==h,tag,v,u,W,g,h)
    require(prices is None or prices==(v,u,W),tag,'prices',prices,v,u,W)
    print('certified',len(m),tag,'V',v,'up',u,'Wsum',W,'G',g,'H',h,flush=True)

def moments(m):
    out=[]
    for x,p,y,q in m:
        a=sum(t*b for t,b in zip(x,p))
        require(sum(q)==sum(p)==1 and a==sum(t*b for t,b in zip(y,q)),'martingale mean')
        v=sum(t*t*b for t,b in zip(y,q))
        out.append((v-a*a,v-sum(t*t*b for t,b in zip(x,p))))
    return out

def limit_checks():
    for d in range(3,7):
        m=d-1;n=10**6;r=F(1,n**d);q=1-F(1,n)
        A=moments(nested(d,n))
        require(A[:-1]==[(r*(1-r),r*(1-r*n**i)) for i in range(1,m+1)])
        require(A[-1]==(n*n*r*q,)*2)
        h=F(1,m);p=F(1,2);s=h*p*(1-p)
        B=moments(blocks([1]*m,1,h,p,n))
        require([b for a,b in B]==[s]*m+[n*n*s])
        def denom(Z,index):return sum(math.sqrt(Z[i][index]*Z[j][index]) for i,j in edges(d))
        ratios=[float((m-1)*(n-1)*r*q)/denom(A,j) for j in [0,1]]+[float((m-1)*n*s)/denom(B,1)]
        require(all(0<(m-1)/m-x<1.e-5 for x in ratios))
        print('formula limits d',d,'nested H/Ssigma, H/Stau and moving-leaf G/Stau',
              *['%.7f'%x for x in ratios],flush=True)

def exact_tests():
    for d in range(2,7):
        m=d-1
        for n in (max(2,m),max(2,m)+1):
            r=F(1,n**d)
            L=sum(r*F(n)**(i-j) for i,j in itertools.combinations(range(1,m+1),2))
            V=L+(n-1)*r*(1+F(m-1,n))
            exact_case(nested(d,n),0,(m-1)*(n-1)*r*(1-F(1,n)),'nested n='+str(n),
                       (V,V,L+m*(n-1)*r))
        for h,p,c in [(F(1,m),F(1,2),5),(F(1,m+1),F(2,5),F(7,3))]:
            g=(m-1)*h*p*(1-p)*c
            L=sum((j-1)*(1-j*h+h*p) for j in range(1,m+1));V=L+m*h*p*(1-p)*c
            exact_case(blocks([1]*m,1,h,p,c),g,g,'moving-leaf',(V,L+h*p*(1-p)*c,V))
        if d>=3:
            k=(d+1)//4;b=d-2*k;g=F(k*b,8)
            exact_case(blocks([k,k],b,F(1,2),F(1,2),1),g,g,'unit range')

    # Two diagnostic cases outside the sharpness parameter regime.
    exact_case(nested(6,2),0,F(9,256),'nested n=2, outside the stated range')
    for d in range(3,7):
        h=F(1,d);p=F(1,3);q=1-p;r=h*p;m=d-1
        last=((0,),(1,),*law([(-p/m,m*h*q),(0,1-r-m*h*q),(q,r)]))
        exact_case([binary([(0,1-h),(p,h)])]*m+[last],0,0,'identical leaves')
    limit_checks()

def draw(d,seed):
    rng=np.random.default_rng(98311+100000*d+seed)
    t=seed%10;m=d-1
    if t==0:
        n=rng.uniform(m,8)
        return nested(d,n), (0.,(m-1)*(n-1)*n**(-d)*(1-1/n))
    if t==1:
        h=rng.uniform(.01,1/m);p=rng.uniform(.01,.99);c=10**rng.uniform(-1,3)
        return blocks([1]*m,1,h,p,c), ((m-1)*h*p*(1-p)*c,)*2
    if t==2:
        k=int(rng.integers(1,d//2+1)) if d%2 else int(rng.integers(1,d//2))
        b=d-2*k
        h=rng.uniform(.05,.5);p=rng.uniform(.04,.96);c=rng.uniform(.01,1)
        return blocks([k,k],b,h,p,c),(k*b*h*p*(1-p)*c,)*2
    if t==3:
        # Perturb all rank boundaries in a star and change leaf amplitudes.
        p=rng.uniform(.1,.9)
        z=[binary([(0,a),(rng.uniform(.01,.99),b-a),(1,1-b)],10**rng.uniform(-2,1))
           for a,b in [sorted(rng.uniform(.001,.999,2)) for _ in range(m)]]
        return z+[spike(rng.uniform(.02,.98),p,10**rng.uniform(-1,2))],None
    if t==4:
        # Random non-geometric nested layers with competing spikes.
        return [binary([(0,1-a),(b,a)],s) for a,b,s in
                zip(rng.uniform(.002,.99,m),rng.uniform(.004,.99,m),rng.uniform(.01,1,m))]+[
                    spike(rng.uniform(.002,.99),rng.uniform(.005,.995),rng.uniform(.2,1))],None
    z=[]
    for i in range(d):
        ny=2+int(i<2 or (t==5 and d<=4))
        if t==6 and i==0:ny=5
        y=np.sort(rng.uniform(.04,.96,ny));y[0]=0.;y[-1]=1.
        if t in (6,7,9):
            y=(y-rng.uniform(.05,.95))*10**rng.uniform(-2,2)
        nr=2
        if (i==0 and t==7) or (i==1 and t==8):nr=1
        if i==0 and t==9:nr=3
        if t==8 and i==d-1:
            z.append(binary([(0,.6),(1,.4)]));continue
        if t==7 and i==d-1:
            z.append(((0.,),(1.,),(0.,),(1.,)));continue
        mat=rng.uniform(.01,1,(nr,ny))
        if t==6:mat[rng.integers(nr)]*=1.e-4
        if t==9:mat=10**rng.uniform(-3,0,(nr,ny))
        if t==5 and i%2:mat[0,1:]=0
        mat/=mat.sum()
        pr=mat.sum(1);x=(mat@y)/pr
        x=np.clip(x,y[0],y[-1])
        if t==5 and i%2:x[0]=y[0]
        order=np.argsort(x)
        z.append((tuple(x[order]),tuple(pr[order]),tuple(y),tuple(mat.sum(0))))
    return z,None

def evaluate(d,seed,market=None):
    raw,expected=draw(d,seed) if market is None else market
    # Translate and apply ONE common scale. A unit interval becomes [0,1].
    scale=max(y[-1]-y[0] for _,_,y,_ in raw)
    m=[((np.array(x,float)-y[0])/scale,np.array(p,float),
        (np.array(y,float)-y[0])/scale,np.array(q,float)) for x,p,y,q in raw]
    v=solve(m,False);u=solve(m,True)
    r,p=rankgrid(m);p=np.array(p,float)
    X=np.array([a[0][k] for a,k in zip(m,r.T)])
    D=[np.diff(a[2]) for a in m]
    sig=[];tau=[]
    for x,b,y,q in m:
        sig.append(math.sqrt(max(0,q@y**2-(q@y)**2)))
        tau.append(math.sqrt(max(0,q@y**2-b@x**2)))
    S,T=[sum(a[i]*a[j] for i,j in edges(d)) for a in (sig,tau)]
    def M(f,g,i,j):
        return np.minimum(f[:,:,None],g[:,None,:])@D[j]@D[i]
    tol=2.e-7
    kernels={};W=B=0.;direct={}
    for i,j in edges(d):
        pair=[m[i],m[j]]
        w,look,K=solve(pair,True,detail=True)
        wf=solve(pair,False)
        require(abs(wf-w)<tol,'pair reduction',wf,w)
        ix=[look[a,b] for a,b in r[:,[i,j]]]
        for a,b,f in [(i,j,K[0]),(j,i,K[1])]:
            kernels[a,b]=np.cumsum(f[ix,::-1],1)[:,::-1][:,1:]
            require(np.max(p*abs(kernels[a,b]@D[a]-X[a]))<tol,'mean')
        direct[i,j]=M(kernels[i,j],kernels[j,i],i,j)
        base=p@(X[i]*X[j])
        require(abs(p@direct[i,j]-w)<tol and -tol<=w-base<=tau[i]*tau[j]+tol,'pair price')
        W+=w;B+=base
    bar=[sum(kernels[i,k] for k in range(d) if i!=k)/(d-1) for i in range(d)]
    mix=0.;loss=0.;tri={}
    for i,j in edges(d):
        z=M(bar[i],bar[j],i,j)
        base=X[i]*X[j]
        total=direct[i,j].copy()
        for k in range(d):
            if k==i or k==j:continue
            other=M(kernels[i,k],kernels[j,k],i,j)
            require(min(p*(other-base))>=-tol,'cov')
            total+=other
            key=tuple(sorted((i,j,k)))
            tri[key]=tri.get(key,0)+direct[i,j]-other
        require(min(p*(z-total/(d-1)))>=-tol,'concavity')
        mix+=p@z;loss+=p@(direct[i,j]-total/(d-1))
    for z in tri.values():
        require(max(p*(z-.25))<=tol,'triangle')
    a=(d-2)/(d-1)
    G,H=v-u,W-u
    checks=[0.,G,H,W-mix,loss,a*(W-B),a*T,a*S]
    require(min(np.diff(checks))>=-tol and loss<=d*(d-2)/24+tol,'order',checks)
    if expected is not None:
        # Relative test, so that markets with tiny gaps are not passed by default.
        want=np.array(expected)/scale**2
        require(max(abs(np.array([G,H])-want)-1.e-5*abs(want))<1.e-9,'formula',G,H,want)
    tri_max=max(float(np.max(z)) for z in tri.values())
    return [G/T if T>tol else 0,H/T if T>tol else 0,H/S if S>tol else 0,G,H,W-mix],tri_max

def worker(arg):
    try:return evaluate(*arg)[0]
    except Exception as e:raise RuntimeError(('d,seed',arg,str(e))) from e

def product_moment(P,Q):
    # Common quantile coupling of two laws given as (mass, value) in increasing order.
    out=0;P=[list(a) for a in P if a[0]];Q=[list(a) for a in Q if a[0]]
    while P and Q:
        w=min(P[0][0],Q[0][0]);out+=w*P[0][1]*Q[0][1]
        for law_ in (P,Q):
            law_[0][0]-=w
            if not law_[0][0]:law_.pop(0)
    require(not P and not Q,'masses differ')
    return out

def three_path_market(c):
    # Scaled three-path market: rational plans and hedges for V and the restricted value.
    H=F(1,2);Q=F(1,4)
    lo=(0,H,c*H);hi=(H,1,c*H);mid=(0,1,c*H)
    free=[(Q,(H,H,c*H),(0,0,0)),(Q,(H,H,c*H),(1,1,c)),(H,mid,mid)]
    up=[(Q,lo,(0,0,0)),(Q,lo,(0,1,c)),(Q,hi,mid),(Q,hi,(1,1,c*H))]
    def audit(plan):
        marg=[{} for _ in range(6)];drift={};value=0
        for w,x,y in plan:
            for j,a in enumerate(x+y):marg[j][a]=marg[j].get(a,0)+w
            for j in range(3):drift[x,j]=drift.get((x,j),0)+w*(y[j]-x[j])
            value+=w*sum(y[i]*y[j] for i,j in edges(3))
        require(sum(w for w,_,_ in plan)==1 and not any(drift.values()),'plan')
        return marg,value
    a,v=audit(free);b,u=audit(up)
    require(a==b and v==Q+3*c/4 and u==v-c/8,'three-path values')
    for y in itertools.product(*a[3:]):
        pay=sum(y[i]*y[j] for i,j in edges(3));psi=c*H*(y[2]==c)
        require(pay<=min((1+c)*y[0]+y[2],(1+c)*y[0]+c*H*y[1]+psi,(1+c*H)*y[0]+y[2]+psi),'hedge')
    require((1+c)*Q+c*H==v and H*((1+c)*0+c*H*H)+H*((1+c*H)*H+c*H)+c*H*Q==u,'hedge price')
    var=[sum(w*z*z for z,w in m.items())-sum(w*z for z,w in m.items())**2 for m in a]
    require(var[3:]==[F(3,16),F(3,16),c*c/8],'terminal variance')
    require([y-x for x,y in zip(var,var[3:])]==[F(1,8),F(1,8),c*c/8],'increment variance')

def three_path_plan(rng):
    # The rearrangement of a branching row (conditional probability p) and a stationary
    # row at (a,b,c), a<p<=b<=c, p<c, in units of the coordinate lengths.
    N=rng.choice([2,3,5,12,40])
    p=F(rng.randint(1,N-1),N);a=p*F(rng.randint(0,N-1),N)
    c=p+(1-p)*F(rng.randint(1,N),N);b=p+(c-p)*F(rng.randint(0,N),N)
    L=[F(rng.randint(1,30),rng.randint(1,30)) for _ in range(3)]
    v=(a,b,c);k=(p-a)/(c-a)
    losses=[]
    for middle in ([k*c/b,k*(1-c)/(1-b)] if b<1 else [k]):
        rows=[[],[]]
        for x,beta in zip(v,(k,middle,k)):
            gamma=min(p,x)-x*beta;alpha=1-beta-gamma
            low=(alpha,beta,gamma);high=(1-p-alpha,1-beta,p-gamma)
            require(min(low+high)>=0,'negative mass')
            require(low[1]*x+low[2]==min(p,x) and high[1]*x+high[2]==max(p,x),'row mean')
            for row,w in zip(rows,(low,high)):row.append(list(zip(w,(0,x,1))))
        losses.append(sum(L[i]*L[j]*(p+v[i]*v[j]-sum(product_moment(r_[i],r_[j]) for r_ in rows))
                          for i,j in edges(3)))
    bound=L[1]*(p-a)*(c-b)/(c-a)*min(a*L[0]+c*L[2],(1-a)*L[0]+(1-c)*L[2])
    require(min(losses)==bound,'three-path loss',losses,bound)

def three_path_scalar(n):
    # The scalar inequality behind the constant 1/sqrt(6), in floating point.
    rng=np.random.default_rng(6)
    p=np.where(rng.random(n)<.5,rng.random(n),10**rng.uniform(-6,0,n)).clip(1e-6,1-1e-6)
    p=np.where(rng.random(n)<.5,p,1-p)
    d=p*rng.random(n);e=(1-p)*rng.random(n);d[::7]=p[::7];e[::5]=(1-p)[::5]
    a,c=p-d,p+e;T=p*(1-p);K=d*e/(d+e)
    A=rng.random(n)
    kink=(c-.5)/np.where(c>a,c-a,1)
    A[::3]=np.clip(kink[::3],0,1)
    C=1-A
    left=K*np.minimum(a*A+c*C,(1-a)*A+(1-c)*C)
    right=np.sqrt(T/6)*(np.sqrt(T+d*d/2)*A+np.sqrt(T+e*e/2)*C)
    require(np.all(left<=right*(1+1e-12)),'scalar inequality')
    return float(np.max(left/right))

def three_path_tests():
    for c in (F(1,5),F(1),F(7,4),F(100)):three_path_market(c)
    rng=random.Random(8)
    for _ in range(4000):three_path_plan(rng)
    print('three-path market at 4 scales and 4000 rational rearrangements certified,',
          'largest scalar ratio %.6f'%three_path_scalar(400000),flush=True)

def triangle_test():
    # The sharp market has conditional triangle difference exactly 1/4. This makes the
    # sampled triangle test sensitive to the constant for every sample size.
    m=blocks([1,1],1,F(1,2),F(1,2),1)
    row,top=evaluate(3,0,(m,(1/8,1/8)))
    require(abs(top-.25)<1.e-9 and abs(row[5]-1/8)<1.e-9,'sharp triangle',top,row)
    print('sharp triangle difference %.9f'%top,flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__,
                                   formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--fuzz',type=int,default=100,metavar='N',
                        help='sampled markets per dimension (default 100, 0 for none)')
    parser.add_argument('--full',action='store_true',help='2,000 sampled markets per dimension')
    parser.add_argument('--workers',type=int,default=min(6,os.cpu_count() or 1))
    args=parser.parse_args()
    count=2000 if args.full else args.fuzz
    if count<0 or args.workers<1:parser.error('counts must be positive')
    exact_tests()
    three_path_tests()
    triangle_test()
    if count:
        print('sampled maxima: G/Stau H/Stau H/Ssigma G H Wsum-mix (largest diameter one)',flush=True)
        with mp.get_context('spawn').Pool(args.workers) as pool:
            for d in range(3,7):
                R=np.array(list(pool.imap(worker,[(d,s) for s in range(count)],chunksize=6)))
                require(R.shape==(count,6) and np.isfinite(R).all(),'incomplete sample')
                print('d',d,'markets',len(R),'maxima',*['%.6f'%x for x in R.max(0)],flush=True)
        print('sampled markets',4*count,'all inequalities hold')
    print('general dimension checks passed',flush=True)

if __name__=='__main__':main()
