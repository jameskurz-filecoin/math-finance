"""Continuous adversarial search in a four-path family. Both prices are LP optima."""
import json
import multiprocessing as mp
import numpy as np
from scipy.optimize import differential_evolution
from search import market, solve

def paths(seed,u):
    w,p,r,z,s,t=u
    # Half the starts force the third initial coordinate to be constant.
    if seed%2==0:
        z=p
    # Spread z into two distinct values with mean z unless the spread vanishes.
    delta=min(z/r,(1-z)/(1-r))*s
    a=z-r*delta
    b=z+(1-r)*delta
    # Allow the other two initial coordinates to move inward on some starts.
    e=t/4 if seed%4>=2 else 0.
    return [(w,np.array([1-p,p]),np.array([[0.,0.,0.],[1.,1.,1.]])),
            (1-w,np.array([1-r,r]),np.clip([[e,1-e,a],[e,1-e,b]],0.,1.))]

def run(seed):
    trials=[]
    def objective(u):
        m=market(paths(seed,u))
        gap=solve(m,False)-solve(m,True)
        trials.append(gap)
        return -gap
    fit=differential_evolution(objective,[(.1,.9)]*4+[(0.,1.)]*2,seed=seed,
                               popsize=6,maxiter=18,tol=0,polish=False)
    return dict(seed=seed,count=len(trials),violations=sum(bool(v>.1250001) for v in trials),
                gap=float(-fit.fun),point=fit.x.tolist())

if __name__=='__main__':
    with mp.get_context('spawn').Pool(4) as pool:
        for row in pool.imap(run,range(8)):
            print(json.dumps(row),flush=True)
