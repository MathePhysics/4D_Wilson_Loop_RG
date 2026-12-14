"""Finite algebra tests for the proof, with Python 3 and numpy. No continuum extrapolation."""
from fractions import Fraction
from itertools import product
from math import gcd, ceil, log, atan2, cos, pi
import numpy as np
from collections import defaultdict

def axes():
    # Order x,y,v,w, in units of q. Mirror each of four coordinates at a face.
    points=list(product((-50,50),(-50,50),(-100,100),(-100,100)))
    factors=[points]
    weight=Fraction(1,16)
    assert sum(map(len,factors))*weight==1
    for i,j,step,offset in [(0,2,100,20),(1,3,100,40),(0,1,20,4)]:
        others=[]
        for group in factors:
            labels=defaultdict(list)
            for x in group: labels[(x[i]+x[j])%(5*step)].append(x)
            assert len(labels)==4
            assert len({key%step for key in labels})==1
            for batch in labels.values():
                mirrored=[]
                for x in batch:
                    y=list(x)
                    y[i]-=offset
                    y[j]-=offset
                    mirrored.append(tuple(y))
                others.append(batch+mirrored)
        factors=others
        weight/=2
        assert sum(map(len,factors))*weight==1
    assert len(factors)==64
    for A,B in factors:
        assert (A[0]-B[0])%20==4
        # After time x the Gram period is 4e_x, with tangential periods divisible by 20.
        for axis in [(1,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,1)]:
            assert sum(a*b for a,b in zip(axis,(2,0,0,0)))%4==2
    assert 128*weight==1
    return len(factors)

def extended_gcd(a,b):
    if b==0:return abs(a), (1 if a>=0 else -1),0
    d,x,y=extended_gcd(b,a%b)
    return d,y,x-(a//b)*y

def arithmetic():
    count=0
    x,y,d=1,0,1
    for j in range(13):
        assert x*x+y*y==d*d and gcd(x,y)==1
        g,r,s=extended_gcd(x,-y)
        assert r*x-s*y==1
        tau=r*y+s*x
        assert (y-tau*x)%(d*d)==0 and (x+tau*y)%(d*d)==0
        if j==1:assert tau%25==18
        for L in (7,9,11,15,21,25,51,101,125,625):
            q=j+1
            e=0
            while L**e<5**q:e+=1
            T=2*L**(e+10)
            P=5**q*T//L**e
            B0=L**5
            B=B0*5**q
            b=B//(L*d)
            assert T<=P*L and P<=T and P%(2*B)==0 and b==5*L**4
            assert (P//d)%(2*b)==(d*P)%(2*b)==0
            assert (P//d)%(10*L**3)==(d*P)%(10*L**3)==0
            assert (P//d)*(d*P)==P*P
            assert 2*P//(d*b)==2*L*(P//B)
            count+=1
        x,y,d=3*x-4*y,4*x+3*y,5*d
    return count

def modes():
    alpha=atan2(4,3)
    count=0
    for j,n,m,phi in product(range(13),(0,1,2,5,10,37,96,189),(4,8,12,16,36),(0,pi/2,1.3)):
        raw=defaultdict(float)
        for k in range(-n,n+1):
            c=cos(m*k*alpha-phi)/(2*(2*n+1))
            raw[0,j+k]+=c
            raw[1,j-k]+=c
        even=defaultdict(float)
        for (u,h),c in raw.items():
            assert abs(c-raw[1-u,2*j-h])<1e-14
            even[u,h]+=c/2
            even[1-u,-h]+=c/2
        assert sum(map(abs,even.values()))<=abs(cos(m*j*alpha))+2*j/(2*n+1)+2e-13
        count+=1
    return count

def matrices():
    # Random real inserted transfer kernels with no positivity assumption on the insertions.
    rng=np.random.default_rng(6254)
    count1=count2=0
    for d in (3,5,7,9):
        for trial in range(30):
            C=rng.normal(size=(d,d))
            eig,V=np.linalg.eigh(C.T@C+np.eye(d))
            eig/=eig.max()
            def H(s):return (V*eig**s)@V.T
            w,r0=5,6
            T=31+(trial%4)
            G=rng.normal(size=(d,d))
            before=abs(np.trace(G@H(T-w)))/np.trace(H(T))
            # Exponential cost w*(log Z(T')/T' - log Z(T)/T).
            alt=np.trace(np.linalg.matrix_power(G.T@G,r0//2))
            after=(alt/np.trace(H(r0*w)))**(1/r0)*np.exp(
                 np.log(np.trace(H(r0*w)))/r0-w*np.log(np.trace(H(T)))/T)
            assert before<=after*(1+1e-12)
            count1+=1
            # Integer twist by a cyclic shift and 8 half slabs of length 5/2.
            # Source inside each slab, at a site. Test the exact trace bound, plus
            # equality of the paired numerator with the reflected Schatten power.
            r=8
            U=np.roll(np.eye(d),1,axis=0)
            product_matrix=U.copy()
            upper=1.
            for l in range(r):
                M=np.diag(rng.normal(size=d))
                t=(-1)**l*0.7
                A=H(1)@(np.eye(d)+t*M)@H(1.5)
                if l%2:A=A.T
                product_matrix=product_matrix@A
                gram=H(1)@(np.eye(d)+t*M)@H(3)@(np.eye(d)+t*M)@H(1)
                pair=np.trace(np.linalg.matrix_power(gram,r//2))
                norm=np.linalg.svd(A,compute_uv=False)
                assert np.isclose(pair,sum(norm**r),atol=2e-12,rtol=4e-12)
                upper*=pair**(1/r)
            assert abs(np.trace(product_matrix))<=upper*(1+1e-11)
            count2+=1
    return count1,count2

if __name__=="__main__":
    print("Final diagonal pairs",axes())
    print("Period and shortening tests",arithmetic())
    print("Real harmonic lists",modes())
    print("Shortening and shifted trace tests",matrices())
