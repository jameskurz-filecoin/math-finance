"""Exact certificates. Requires SymPy. Use --all to enumerate all permutations."""
import sys
from itertools import permutations
from sympy import Matrix, Rational as R, eye, ones, zeros, symbols, cancel

def certificate(L, a, b):
    n = L.rows
    u = ones(n,1)
    w = L*u
    assert L.T*u == w and all(x>0 for x in w)
    assert all(L[i,i]==0 for i in range(n)) and min(L)>=0
    Q = L.T*Matrix.diag(*[1/x for x in w])
    H = zeros(n)
    resolvents = []
    for i in range(n):
        J = Q[i:,i:]
        T = (eye(n-i)-b*J).inv()
        H[i,i:] = (J*T)[0,:]
        resolvents.append(T)
    A = eye(n)+a*H
    h = (1-b)*H*w
    s = A.upper_triangular_solve(h)
    y = A.T.lower_triangular_solve(u)
    assert min(s)>=0 and min(y)>=0 and A*s==h and A.T*y==u
    assert sum(s)==y.dot(h)
    # First weak descent via a first step and any excursion strictly above i.
    P = Q.T
    K = zeros(n)
    for i in range(n):
        K[i,:i+1] = P[i,:i+1]
        if i+1<n:
            U = (eye(n-i-1)-b*P[i+1:,i+1:]).inv()
            K[i,:i+1] += b*P[i,i+1:]*U*P[i+1:,:i+1]
    assert H.T*(eye(n)-b*K)==K
    f = (eye(n)-(b-a)*K).lower_triangular_solve(K*u)
    assert y==u-a*f and sum(s)==(1-b)*w.dot(f)
    for i,T in enumerate(resolvents):
        incoming = L[:i,i:].T*ones(i,1)
        p = T*(a*s[i:,:]+b*incoming)
        assert min(p)>=0 and min(w[i:,:]-p)>=0
        assert s[i]+incoming[0]+(Q[i:,i:]*p)[0]==w[i]
    return sum(s),list(s),list(y)

def example(n):
    L = zeros(n)
    cycles = [(11,[0,2,4,1,3]),(3,[0,1,2]),(7,[1,3,4]),(2,[0,3,2,1])]
    if n==6:
        cycles += [(17,[0,5,3,1]),(5,[2,5,4]),(1,[5,3])]
    for t,v in cycles:
        for i,j in zip(v,v[1:]+v[:1]):
            L[i,j] += t
    return L

def symbolic():
    a,b,d,e = symbols('a b d e')
    # For a=b+d, E=e and C at its derived upper bound.
    C = b*(1-(1+d)*e)/(1+b*d)
    assert cancel(1-d*(C+e)+C-(1+b-(b+d)*e)/(1+b*d))==0
    t = R(7,100)
    V = t**2/(1-t)**3 + R(5,8)*((1-t)**-3-1) - R(1,4)*((1-t)**-2-1)
    assert V==R(766129,6434856) and V<R(1,8)
    # Discounted alternating records, and the two-bank LP.
    assert cancel((1-b)*(1+b)/(1-b*(b-a))-(1-b**2)/(1-b**2+a*b))==0
    assert cancel((1-b)*(1+b)/(1-b**2)/(1+a*b/(1-b**2))-
                  (1-b**2)/(1-b**2+a*b))==0

if __name__ == '__main__':
    symbolic()
    for n in (5,6):
        L = example(n)
        for a,b in [(R(1,3),R(2,3)),(R(4,5),R(1,5)),(R(1,2),R(1,2)),
                    (1,0),(0,R(9,10)),(1,R(9999,10000))]:
            bound = sum(L)*(1-b*b)/(1-b*b+a*b)
            orders = permutations(range(n)) if '--all' in sys.argv else [tuple(range(n))]
            count = 0
            for p in orders:
                if p[0]>p[-1]: continue
                H = L.extract(p,p)
                f = certificate(H,a,b)
                r = certificate(H[::-1,::-1],a,b)
                assert f[0]+r[0]<=bound
                count += 1
                if count==1 and '--all' not in sys.argv:
                    print('n,a,b:',n,a,b,'\nforward:',f,'\nreverse:',r,'\nslack:',bound-f[0]-r[0])
            print('verified pairs',n,a,b,count,flush=True)
