"""Exact rational certificates and finite checks. Only the Python standard library."""
from fractions import Fraction as F
from itertools import combinations, product
from collections import defaultdict
from math import lcm

# Checks use explicit exceptions, never the assert statement, so that running
# with "python3 -O" cannot disable them.

h=F(1,2)
q=F(1,4)

def cost(y):
    return sum(a*b for a,b in combinations(y,2))

def audit(plan,up=False):
    if not sum(p for p,x,y in plan)==1:
        raise RuntimeError('plan does not have total mass one')
    rows=defaultdict(F)
    residual=defaultdict(F)
    margins=[defaultdict(F) for _ in range(6)]
    for p,x,y in plan:
        if not (p>0 and all(0<=v<=1 for v in x+y)):
            raise RuntimeError('plan has a nonpositive mass or a value outside [0,1]')
        rows[x]+=p
        for i,v in enumerate(x+y):
            margins[i][v]+=p
        for i in range(3):
            residual[x,i]+=p*(y[i]-x[i])
    if not all(r==0 for r in residual.values()):
        raise RuntimeError('martingale condition fails')
    if up:
        chain=sorted(rows)
        if not all(all(a<=b for a,b in zip(x,z)) for x,z in zip(chain,chain[1:])):
            raise RuntimeError('date-one support is not a chain')
    return margins,rows,sum(p*cost(y) for p,x,y in plan)

def sharp():
    lo,hi=(0,h,h),(h,1,h)
    free=[(q,(h,h,h),(0,0,0)),(q,(h,h,h),(1,1,1)),(h,(0,1,h),(0,1,h))]
    up=[(q,lo,(0,0,0)),(q,lo,(0,1,1)),(q,hi,(0,1,h)),(q,hi,(1,1,h))]
    m,_,v=audit(free)
    n,rows,u=audit(up,True)
    if not (m==n and rows=={lo:h,hi:h}):
        raise RuntimeError('sharp market: marginals or rows disagree')
    a={lo:q,hi:5*q}
    H={lo:(2,h,0),hi:(1+h,0,1)}
    def price(y):
        return h*(y[2]==1)
    checked=0
    for y in product(*m[3:]):
        if not cost(y)<=2*y[0]+y[2]:
            raise RuntimeError(f'unrestricted dual inequality fails at {y}')
        for x in rows:
            hedge=a[x]+price(y)+sum(k*(v-u) for k,u,v in zip(H[x],x,y))
            if not hedge>=cost(y):
                raise RuntimeError(f'restricted dual inequality fails at {x}, {y}')
            checked+=1
    if not checked==24:
        raise RuntimeError(f'expected 24 restricted dual inequalities, checked {checked}')
    if not sum(2*y*p for y,p in m[3].items())+sum(y*p for y,p in m[5].items())==v==1:
        raise RuntimeError('unrestricted primal and dual values are not both 1')
    if not sum(rows[x]*a[x] for x in rows)+h*m[5][1]==u==F(7,8):
        raise RuntimeError('restricted primal and dual values are not both 7/8')
    print('Unrestricted',v,'restricted',u,'gap',v-u,'restricted dual inequalities',checked)

def shortcut():
    # Pair coordinates 0,1. Permuting them with the third produces the other choices.
    low,high=(h,)*3,(F(3,5),)*3
    optimal=[(h,low,low),(F(1,5),high,(0,)*3),(F(3,10),high,(1,)*3)]
    alternate=[(F(1,5),low,(0,0,h)),(F(1,10),low,low),(F(1,5),low,(1,1,h)),
               (F(1,5),high,(h,h,0)),(F(1,5),high,(h,h,1)),(F(1,10),high,(1,1,1))]
    m,_,v=audit(optimal,True)
    n,_,u=audit(alternate,True)
    if not (m==n and all(m[3]==d for d in m[4:])):
        raise RuntimeError('shortcut example: marginals disagree')
    if not all(y[0]==y[1] for p,x,y in alternate):
        raise RuntimeError('shortcut example: chosen pair is not diagonal')
    if not all(len({*y})==1 for p,x,y in optimal):
        raise RuntimeError('shortcut example: optimizer is not diagonal')
    # Same joint law of (X_3,Y_3): the third scalar kernel is unchanged.
    third=[defaultdict(F),defaultdict(F)]
    for law,plan in zip(third,(optimal,alternate)):
        for p,x,y in plan:
            law[x[2],y[2]]+=p
    if not third[0]==third[1]:
        raise RuntimeError('shortcut example: third scalar kernel changed')
    for (_,x,y),(_,z,t) in combinations(alternate,2):
        if x==z and not (sum(y[:2])-sum(t[:2]))*(y[2]-t[2])>=0:
            raise RuntimeError('shortcut example: not a conditional quantile extension')
    if not (v==F(51,40) and u==F(43,40) and v-u==F(1,5)):
        raise RuntimeError('shortcut example: values are not 51/40 and 43/40')
    print('Pair shortcut loss',v-u)

def grid(n=8):
    # Extreme pairs of laws on 0, 1/n, ..., 1 with equal means.
    # Use integer weights with denominator D, so all min moments scale by n*D**2.
    D=lcm(*range(1,n+1))
    states=[(((i,D),),((i,D),)) for i in range(n+1)]
    for a,b,c in combinations(range(n+1),3):
        point=((b,D),)
        spread=((a,D*(c-b)//(c-a)),(c,D*(b-a)//(c-a)))
        states.extend([(point,spread),(spread,point)])
    def moment(P,Q):
        return sum(min(i,j)*p*r for i,p in P for j,r in Q)
    diff=[[moment(P,T)-moment(Q,S) for S,T in states] for P,Q in states]
    best=max(dij+djk-dik for row in diff for dij,other in zip(row,diff)
             for djk,dik in zip(other,row))
    result=F(best,n*D**2)
    if not (len(states)==177 and len(states)**3==5545233):
        raise RuntimeError(f'unexpected number of extreme pairs {len(states)}')
    if not result==q:
        raise RuntimeError(f'scalar maximum on the grid is {result}, not 1/4')
    print('Grid states',len(states),'ordered triples',len(states)**3,'max scalar difference',result)

if __name__=='__main__':
    sharp()
    shortcut()
    grid()
