"""Finite tests for the reflection lemmas, including ordering and separation.
Python 3 + NumPy. Does not verify a continuum short-distance estimate.
"""
from collections import Counter
import numpy as np


def turn(p, backwards=False):
    # R=Q^2 with Q=(3+4i)/5
    x,y=p
    u=-24 if backwards else 24
    a,b=-7*x-u*y,u*x-7*y
    assert a%25==b%25==0
    return (a//25,b//25)

def reflect(p):
    x,y = turn(p)
    return (-x,y)

def convolve(A,B):
    C=Counter()
    for (x,y),a in A.items():
        for (u,v),b in B.items():
            C[x+u,y+v]+=a*b
    return C

def moved(A,f):
    B=Counter()
    for p,a in A.items():B[f(p)]+=a
    return B

def probabilities():
    total=0
    for n,m in [(1,1),(1,3),(2,1),(2,2),(3,1),(4,1)]:
        nu=Counter({(j*25**(2*n+2),0):1 for j in range(-m,m+1)})
        orbits={0:nu}
        for k in range(1,2*n+1):
            orbits[k]=moved(orbits[k-1],turn)
            orbits[-k]=moved(orbits[1-k],lambda p:turn(p,True))
        mu=Counter()
        for i in range(-n,n+1):
            v=Counter({(0,0):1})
            for k in range(i-n,i+n+1):
                if k!=0:v=convolve(v,orbits[k])
            mu+=convolve(v,nu)
        mass=(2*n+1)*(2*m+1)**(2*n+1)
        assert sum(mu.values())==mass
        assert moved(mu,lambda p:(-p[0],p[1]))==mu
        Emu=moved(mu,reflect)
        assert sum(abs(mu[p]-Emu[p]) for p in (mu.keys()|Emu.keys()))*(2*n+1)<=2*mass
        total+=len(mu)
    return total

def geometry():
    nb=0
    for L in (7,9,15,21,25,51):
        # b is a unit. Use two different compatible sizes.
        for diagonal in (True,False):
            T=2*L if diagonal else 2*L**2
            B=L if diagonal else 5*L
            P=T if diagonal else 5*T//L
            assert P//B==2
            # Also run one quotient with 2L cells in each rotating direction.
            for repeat in (1,L):
                PP=P*repeat
                occupied=set()
                for i in range(PP//B):
                    for j in range(PP//B):
                        def centre(r): return r*B if r%2==0 else (r+1)*B-2*(B//L)
                        x,y=centre(i),centre(j)
                        vx,vy=(-1)**i*53,(-1)**j*17
                        if diagonal:
                            # shift t by PP, w by PP
                            U,V=x+y,x-y
                            assert U%2==V%2==0
                            du,dv=vx+vy,vx-vy
                            size=PP
                            twist=PP
                            assert (du<0)==(dv<0)
                        else:
                            # A rotated period closes x at P/5 and winds through -7 times P/5 in y.
                            U,V=(3*x-4*y)//5,(4*x+3*y)//5
                            assert U%2==V%2==0
                            du,dv=3*vx-4*vy,4*vx+3*vy
                            size=PP//5
                            twist=-7*size
                        col,ix=divmod(U-(du<0),size)
                        iy=(V-(dv<0)-col*twist)%(2*PP if diagonal else 5*PP)
                        assert ix%2==(du<0) and iy%2==(dv<0)
                        assert (ix,iy) not in occupied
                        occupied.add((ix,iy))
                nb+=len(occupied)
    return nb

def odd_component():
    size=512
    ph=2*np.pi*np.arange(size)/size
    lap=2-2*np.cos(ph)
    checks=0
    for mass in (0.01,0.12,0.4):
        # Massive Gaussian on a 2D periodic grid. F=phi(1,0)-phi(-1,0).
        G=np.fft.ifft2(1/(mass**2+lap[:,None]+lap[None,:])).real
        F=2*G-np.roll(G,2,axis=0)-np.roll(G,-2,axis=0)
        for H in (3,5,8):
            for a in (4,6,8):
                for m in (1,2,5):
                    n=8
                    k=np.arange(n)
                    j=np.arange(-2*m,2*m+1)
                    c=(2*m+1-abs(j))/(2*m+1)**2
                    q=c@F[(a*j)[:,None],2*k*H]
                    p=q-F[0,2*k*H]/(2*m+1)
                    assert np.linalg.eigvalsh(-p[abs(k[:,None]-k[None,:])]).min()>-1e-12
                    assert q[1:].min()>-1e-12
                    assert q[1:].min()<=F[0,0]*(1/(n-1)+1/(2*m+1))+1e-12
                    checks+=1
    return checks
if __name__=="__main__":
    print("Non-colliding occupied cells",geometry())
    print("Distinct displacements over six finite convolutions",probabilities())
    print("Gaussian odd-component checks",odd_component())
