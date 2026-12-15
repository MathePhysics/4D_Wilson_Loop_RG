"""Finite equal-volume and refinement checks for the proof, with Python and NumPy."""
import numpy as np
from itertools import combinations
from collections import Counter
import random

def algebra():
    A=np.eye(4)
    A[2:,2:]=[[2,-1],[1,2]]
    inv=np.linalg.inv(A)
    rng=np.random.default_rng(34961)
    worst=0
    for _ in range(5000):
        p=rng.normal(size=4)
        k=inv.T@p
        wl,wt,wm=np.exp(rng.uniform(-.75,.75,3))
        q=np.zeros((4,4))
        for i,j in combinations(range(4),2):
            u=np.zeros(4)
            u[i],u[j]=-k[j],k[i]
            w=wl if j<2 else wt if i>1 else wm
            q+=w*np.outer(u,u)
        q=5*inv@q@inv.T
        ev=np.linalg.eigvalsh(q)
        a,b=k[:2]@k[:2],k[2:]@k[2:]
        expected=5*wm**3*(wl/wm*a+b)*(a+wt/wm*b)*(p@p)
        rel=abs(np.prod(ev[1:])/expected-1)
        assert np.linalg.norm(q@p)<1.e-10 and rel<1.e-11
        worst=max(worst,rel)
    print("Physical Hessian adjugate, 5000 trials. Worst relative error",worst)

def shapes():
    # Up to exponentially small tails at both ends; a check of signs only.
    v=np.linspace(-4.3,6,1500)
    def theta(t):
        return 1+2*np.exp(-t[:,None]*np.arange(1,151)**2).sum(axis=1)
    def pair(r,t,compressed):
        ans=[]
        for a,b in [(r,1.),(1.,t)]:
            w=np.array([a,a,b,b],float)
            d=np.full(4,2.)
            d[list(compressed)]=1
            th=[theta(z*np.exp(v)) for z in w/d**2]
            ans.append(np.prod(th,axis=0))
        return sum(ans)
    def tests(r,t):
        out=[]
        for left,right in [([0],[2]),([0,1],[0,2])]:
            val=pair(r,t,left)-pair(r,t,right)
            out.append((val[1:]+val[:-1]).sum()*(v[1]-v[0])/2)
        return out
    zs=(.6,.8,.95,1.,1.05,1.3,1.5)
    vals={}
    for r in zs:
        for t in zs:
            a,b=tests(r,t)
            vals[r,t]=(a,b)
            if r==t:
                assert abs(a)<1.e-8
                if r==1:
                    assert abs(b)<1.e-8
                else:
                    assert b>1.e-5
            else:
                assert a*(r-t)>1.e-5
    print("Equal-volume test pairs",len(vals),
          "isotropic residuals",vals[1,1],
          "smallest positive diagonal test",min(vals[r,r][1] for r in zs if r!=1))

def refine():
    rng=random.Random(822)
    # Twice the formal weights of symmetric readings, to keep coefficients integral.
    count=0
    for n in range(5,32):
        for j in range(20):
            verts=list(range(n))
            rng.shuffle(verts)
            edges={}
            for i,x in enumerate(verts):
                y=verts[i-1]
                e=min(x,y),max(x,y)
                p=[e[0]]+[(e,k) for k in range(rng.randrange(12))]+[e[1]]
                edges[e]=p
            def span(x,y):
                return edges[x,y] if x<y else edges[y,x][::-1]
            def charge(path,i):
                return path[i],frozenset([path[i-1],path[(i+1)%len(path)]])
            for seq in (verts,verts[::-1]):
                expected=Counter()
                total=[]
                for i,x in enumerate(seq):
                    a,b=seq[i-1],seq[(i+1)%n]
                    left,right=span(a,x),span(x,b)
                    total.extend(right[:-1])
                    expected[(x,frozenset([left[-2],right[1]]))]+=2
                    for branch in [left,right]:
                        for j in range(1,len(branch)-1):
                            expected[charge(branch,j)]+=1
                got=Counter()
                for i in range(len(total)):
                    got[charge(total,i)]+=2
                assert expected==got
                count+=1
    print("Refined cycles including reverse traversal",count)

if __name__=="__main__":
    algebra()
    shapes()
    refine()
