"""Alternate a restricted dual and an unrestricted primal on a fixed rank chain."""
import json
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, eye, kron, vstack, hstack

def lp(c,M,rhs):
    res=linprog(-c,A_eq=M,b_eq=rhs,method="highs",
        options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not res.success:raise RuntimeError(res.message)
    return res

def rows(Z):
    return np.array(np.meshgrid(*Z,indexing='ij')).reshape(3,-1).T

def indicator(x,Z):
    return csr_matrix(np.vstack([x[:,i]==v for i,a in enumerate(Z) for v in a]),dtype=float)

def mart(x,y):
    return vstack([kron(eye(len(x)),b[None,:])-kron(eye(len(x)).multiply(a),np.ones((1,len(y)))) for a,b in zip(x.T,y.T)])

def run(seed):
    g=np.random.default_rng(seed+456)
    d=3+int(seed%5==4)
    X=[];Y=[]
    for i in range(3):
        if seed%5==0:
            X.append(np.array([0.,.5,1.]))
            Y.append(np.array([0.,.5,1.]))
        else:
            Y.append(np.r_[0.,np.sort(g.uniform(.04,.96,d-2)),1.])
            X.append(np.sort(g.choice(np.unique(np.r_[0,.5,1.,Y[-1],g.random(2)]),d,replace=False)))
    x,y=rows(X),rows(Y)
    chain=np.vstack([np.zeros(3,int),np.eye(3,dtype=int)[g.permutation(np.repeat(np.arange(3),d-1))]]).cumsum(0)
    z=np.column_stack([a[b] for a,b in zip(X,chain.T)])
    l,n,m=len(z),len(x),len(y)
    cost=y[:,0]*y[:,1]+y[:,2]*(y[:,0]+y[:,1])
    B=indicator(y,Y)
    fixed=vstack([kron(eye(l),np.ones((1,m))),kron(np.ones((1,l)),B),mart(z,y)],format='csr')
    free=vstack([hstack([kron(indicator(x,X),np.ones((1,m))),-indicator(z,X)]),
                  hstack([mart(x,y),csr_matrix((3*n,l))]),csr_matrix(np.r_[np.zeros(n*m),np.ones(l)][None])],format='csr')
    rhs=np.r_[np.zeros(free.shape[0]-1),1.]
    # Feasible initialization. Mix extremal scalar lotteries with given means.
    w=g.dirichlet(np.ones(l))
    nu=[]
    for i,a in enumerate(Y):
        p=np.zeros(d)
        for weight,u in zip(w,z[:,i]):
            b=g.choice(np.flatnonzero(a<=u));c=g.choice(np.flatnonzero(a>=u))
            h=(u-a[b])/(a[c]-a[b]) if c>b else 0
            p[b]+=weight*(1-h);p[c]+=weight*h
        nu.extend(p)
    history=[]
    for step in range(12):
        restricted=lp(np.tile(cost,l),fixed,np.r_[w,nu,np.zeros(3*l)])
        dual=-restricted.eqlin.marginals
        if step:
            gap=primal+restricted.fun
            history.append(float(gap))
            assert gap+1e-7>=predicted
            if gap<predicted+1e-8:break
        net=cost-B.T@dual[l:l+3*d]
        opt=lp(np.r_[np.tile(net,n),-dual[:l]],free,rhs)
        predicted=-opt.fun
        q=opt.x[:n*m].reshape(n,m).sum(0)
        w=opt.x[n*m:]
        nu=B@q
        primal=cost@q
    return dict(seed=seed,gap=max(history),history=history)

if __name__=='__main__':
    import multiprocessing as mp,sys
    with mp.get_context('spawn').Pool(4) as pool:
        for row in pool.imap(run,range(int(sys.argv[1])),chunksize=5):
            print(json.dumps(row),flush=True)
