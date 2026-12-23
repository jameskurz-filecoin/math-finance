"""Numerical stress tests. Each market is generated from weighted (X,Y) paths."""
import itertools as it
import json
import sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, kron, vstack

def rank_rows(mus):
    cdf = [np.cumsum(p) for p in mus]
    cut = np.unique(np.clip(np.r_[0,1,np.concatenate(cdf)].round(13),0,1))
    # Coalesce coincident quantile breaks from different summation orders.
    cut=np.r_[cut[:-1][np.diff(cut)>1e-11],1.]
    cut[0]=0.
    return np.array([np.searchsorted(c, (cut[1:]+cut[:-1])/2) for c in cdf]).T, np.diff(cut)

def market(path):
    # path has a list of (mass, terminal scenario probabilities, terminal matrix)
    weights = np.array([w for w,p,y in path])
    means = np.array([p@y for w,p,y in path]).round(13)
    probs = np.concatenate([w*p for w,p,y in path])
    terminal = np.vstack([y for w,p,y in path])
    result=[]
    for a,b in zip(means.T,terminal.T):
        x,i=np.unique(a,return_inverse=True)
        y,j=np.unique(b,return_inverse=True)
        joint=np.zeros((len(x),len(y)))
        np.add.at(joint,(np.repeat(i,[len(p) for w,p,y in path]),j),probs)
        result.append((x,joint.sum(1),y,joint.sum(0),joint/joint.sum(1)[:,None]))
    return result

def solve(m,up,details=False):
    X,mu,Y,nu,_=zip(*m)
    if up:
        r,p=rank_rows(mu)
        A=eye(len(p))
    else:
        r=np.indices(list(map(len,X))).reshape(len(m),-1).T
        A=csr_matrix(np.vstack([(r[:,i]==np.arange(len(x))[:,None]) for i,x in enumerate(X)]))
        p=np.concatenate(mu)
    t=np.indices(list(map(len,Y))).reshape(len(m),-1).T
    x=np.column_stack([a[b] for a,b in zip(X,r.T)])
    y=np.column_stack([a[b] for a,b in zip(Y,t.T)])
    cost=sum(y[:,i]*y[:,j] for i,j in it.combinations(range(len(m)),2))
    B=csr_matrix(np.vstack([(t[:,i]==np.arange(len(a))[:,None]) for i,a in enumerate(Y)]))
    M=vstack([kron(A,np.ones((1,len(t)))),kron(np.ones((1,len(r))),B),
              *[kron(eye(len(r)),b[None,:])-kron(eye(len(r)).multiply(a),np.ones((1,len(t)))) for a,b in zip(x.T,y.T)]],format='csr')
    rhs=np.r_[p,np.concatenate(nu),np.zeros(x.size)]
    ans=linprog(-np.tile(cost,len(r)),A_eq=M,b_eq=rhs,method='highs',
                options=dict(primal_feasibility_tolerance=1e-9,dual_feasibility_tolerance=1e-9))
    if not ans.success: raise ValueError(ans.message)
    if details:return -ans.fun,r,p,t,y,ans.x.reshape(len(r),-1),-ans.eqlin.marginals
    return -ans.fun

def pair_extension(m,k,plan):
    val,r,p,t,y,joint,_=plan
    # Given the pair of initial coordinates retain the whole pair kernel.
    # Match its sum to asset k by common conditional quantiles.
    s=y.sum(1)
    order=s.argsort()
    cdf=np.cumsum(joint[:,order]/p[:,None],axis=1).clip(0,1)
    cdf[:,-1]=1
    z=m[k][2]
    third=np.cumsum(m[k][4],axis=1).clip(0,1)
    third[:,-1]=1
    ranks,w=rank_rows([p,m[k][1]])
    for (i,j),weight in zip(ranks,w):
        F=np.minimum(cdf[i,:,None],third[j,None,:])
        mass=np.diff(np.diff(np.pad(F,((1,0),(1,0))),axis=0),axis=1)
        val+=weight*(s[order]@mass@z)
    return val

def sample(seed):
    g=np.random.default_rng(seed)
    n=4+seed%7
    mode=seed//7%6
    if mode==0:
        # Distort the known example with extra branches, different spreads and skew.
        h=g.uniform(.27,.73)
        a=g.uniform(0,.24,3)
        b=1-g.uniform(0,.24,3)
        if seed%2:a*=0;b[:]=1
        v=g.uniform(.25,.75)
        d=np.tile([0.,1.,v],(n-2,1))
        d[:,2]=np.clip(v+g.normal(0,.12,n-2),0,1)
        return [(h,np.array([1-v,v]),np.array([a,b])),(1-h,g.dirichlet(np.ones(n-2)),d)]
    if mode==1:
        # Full cyclic orbit with 2 or 3 paths per row
        y=g.choice([0.,.5,1.],(2+seed%2,3))
        p=g.dirichlet(np.ones(len(y)))
        return [(1/3,p,np.roll(y,i,axis=1)) for i in range(3)]
    rows=g.integers(2,min(4,n//2)+1)
    sizes=1+g.multinomial(n-rows,np.ones(rows)/rows)
    weights=g.dirichlet(np.ones(rows)*1.3)
    levels=np.vstack([np.zeros(3),g.uniform(.02,.98,3),np.ones(3)])
    result=[]
    for w,l in zip(weights,sizes):
        p=g.dirichlet(np.ones(l)*1.5)
        if mode==2 and '--full' in sys.argv:y=g.uniform(size=(l,3))
        elif mode==2:
            # Sample arbitrary terminal levels with repeats to keep full LPs small.
            if not result: palette=g.uniform(size=(4,3))
            y=palette[g.integers(0,4,(l,3)),np.arange(3)]
        elif mode==3:y=g.choice([0.,.5,1.],(l,3))
        elif mode==4:
            y=np.tile(g.choice([0.,.5,1.],3),(l,1))
            if not result and l>1:y[0]=0;y[-1]=1
        else:y=levels[g.integers(0,3,(l,3)),np.arange(3)]
        result.append((w,p,np.sort(y,axis=0)))
    return result

def mix(m,plans):
    # r indexes intervals of the joint date-1 quantile partition.
    r,w=rank_rows([a[1] for a in m])
    kernels=[np.zeros((len(r),len(a[2]))) for a in m]
    for k,(_,pair,p,t,y,joint,_) in enumerate(plans):
        indices=[i for i in range(3) if i!=k]
        lookup={tuple(vals):j for j,vals in enumerate(pair)}
        idx=[lookup[tuple(vals)] for vals in r[:,indices]]
        for col,i in enumerate(indices):
            mask=t[:,col,None]==np.arange(len(m[i][2]))
            kernels[i]+=.5*((joint@mask)/p[:,None])[idx]
    tails=[]
    for i,(x,mu,y,nu,_) in enumerate(m):
        assert np.max(abs(kernels[i]@y-x[r[:,i]]))<1e-6
        assert np.max(abs(w@kernels[i]-nu))<1e-7
        tails.append(np.cumsum(kernels[i][:,::-1],axis=1)[:,::-1])
    def product(i,j):
        intervals=np.diff(np.r_[0,m[i][2]])[:,None]*np.diff(np.r_[0,m[j][2]])
        return (intervals*np.minimum(tails[i][:,:,None],tails[j][:,None,:])).sum((1,2))
    return w@sum(product(i,j) for i,j in it.combinations(range(3),2))

def test(seed):
    path=sample(seed)
    m=market(path)
    v=solve(m,False)
    u=solve(m,True)
    plans=[solve([a for i,a in enumerate(m) if i!=k],True,True) for k in range(3)]
    ext=[pair_extension(m,k,plans[k]) for k in range(3)]
    mixed=mix(m,plans)
    bound=sum(plan[0] for plan in plans)
    assert bound>=v-1e-7 and mixed<=u+1e-7 and bound-mixed<=.1250001
    assert v+1e-7>=u and u+1e-7>=max(ext)
    return dict(seed=seed,paths=sum(len(p) for w,p,y in path),V=v,up=u,gap=v-u,pairs=ext,loss=v-max(ext),mixed=mixed,pair_sum=bound)

if __name__=='__main__':
    import multiprocessing as mp
    with mp.get_context('spawn').Pool(5) as pool:
        for record in pool.imap(test,range(int(sys.argv[1])),chunksize=4):
            print(json.dumps(record),flush=True)
