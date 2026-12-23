"""Run with Python 3 + NumPy + SciPy. Rows of L point from debtor to creditor."""
from itertools import combinations
import numpy as np
from scipy.optimize import differential_evolution, linprog
rng = np.random.default_rng(412733)

def sample(n):
    L = np.zeros((n,n))
    for k in range(rng.integers(2,4*n)):
        v = rng.permutation(n)[:rng.integers(2,n+1)]
        L[v,np.roll(v,-1)] += 10**rng.uniform(-4,0)
    L = L[L.sum(1)>0][:,L.sum(1)>0]
    return L/L.sum()

def system(L,a,b):
    w = L.sum(1)
    Q = L.T/w
    H = np.zeros_like(L)
    for i in range(len(w)):
        A = Q[i:,i:]
        H[i,i:] = np.linalg.solve(np.eye(len(A))-b*A,A)[0]
    return np.eye(len(w))+a*H,(1-b)*(H@w)

def cost(L,a,b,force=False):
    A,h = system(L,a,b)
    s = np.linalg.solve(A,h)
    y = np.linalg.solve(A.T,np.ones(len(h)))
    if not force and min(s.min(),y.min()) >= 0:
        return s.sum(),False
    result = linprog(np.ones(len(h)),-A,-h,method='highs',
                     options={'primal_feasibility_tolerance':1e-10,
                              'dual_feasibility_tolerance':1e-10})
    assert result.success, result.message
    return result.fun,True

def score(L,a,b,force=False):
    p,u = cost(L,a,b,force)
    q,v = cost(L[::-1,::-1],a,b,force)
    return (p+q)*(1-b*b+a*b)/(1-b*b)-1,int(u)+int(v)

def random_tests():
    for n in (5,6,8,10):
        best = -1
        cnt = 0
        for t in range(10000):
            L = sample(n)
            a,b = rng.choice([1e-5,.001,.01,.1,.5,.9,.999,.99999,1.,rng.random()],2)
            if b == 1: b = .9999
            z,m = score(L,a,b)
            cnt += m
            best = max(best,z)
            assert z <= 1e-7, (n,t,a,b,z,L)
        print('random',n,best,'fallbacks',cnt,flush=True)

def adversarial():
    for n in (5,6):
        for family in ('cycles','mixed'):
            gen = np.random.default_rng(9000+10*n+int(family=='mixed'))
            basis = []
            def cycle(v):
                M = np.zeros((n,n))
                M[v,np.roll(v,-1)] = 1
                basis.append(M)
            cycle(gen.permutation(n))
            for k in range(2*n):
                cycle(gen.permutation(n)[:gen.integers(3,n+1)])
            if family == 'mixed':
                for pair in combinations(range(n),2):
                    cycle(list(pair))
            basis = np.array(basis)
            def network(x):
                L = (10**x) @ basis.reshape(len(x),-1)
                return L.reshape(n,n)/L.sum()
            for a,b in [(1,.01),(1,.9999),(.0001,.9999),(.9,.3),(.2,.95),(.5,.5)]:
                def objective(x):
                    return -score(network(x),a,b)[0]
                opt = differential_evolution(objective,[(-4,0)]*len(basis),
                      popsize=4,maxiter=24,tol=0,polish=False,seed=gen)
                check = score(network(opt.x),a,b,True)[0]
                print(n,family,a,b,opt.nfev,-opt.fun,check,flush=True)
                assert max(-opt.fun,check) <= 1e-7
                assert abs(opt.fun+check) < 1e-7

if __name__ == '__main__':
    adversarial()
    random_tests()
