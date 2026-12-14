"""Numerical checks of two local identities and a cluster expansion."""
import numpy as np
from itertools import product
from scipy.linalg import expm,logm
pauli = np.array([[[0,1],[1,0]],[[0,-1j],[1j,0]],[[1,0],[0,-1]]],complex)
T=pauli[0]
L=29
lam=L**-3
def avg(u):
    return expm(lam*logm(u))
def directional(u,B,e):
    return avg(expm(1j*e*B)@u)@avg(u).conj().T
for theta in (.005,.01,.02):
    U=expm(1j*theta*pauli[2])
    reflected=U.conj().T@T@U-T
    assert np.isclose(np.linalg.norm(reflected,2),2*np.sin(theta))
    step=5.e-5
    def column(B):
        v=(directional(U,B,step)-directional(U,B,-step))/(2j*step*lam)
        return np.einsum("itr,rt->i",pauli,v).real/2
    measured=np.linalg.det(np.array([column(B) for B in pauli]))
    exact=(np.sin(lam*theta)/(lam*np.sin(theta)))**2
    print('angle',theta,'curl norm before 0 after',np.linalg.norm(reflected,2),
         'scaled Jacobian observed',measured,'predicted',exact)
    assert abs(measured-exact)<1.e-7 and measured>1
# Unsplit ratio, legacy product and expansion over all touched vacuum clusters
rng=np.random.default_rng(77)
for m in range(1,6):
    logits=.02*(rng.normal(size=7)+1j*rng.normal(size=7))
    n=rng.integers(0,2,size=(7,m)).sum(axis=1)
    target=np.exp(-logits[n>0].sum())
    separate=np.exp(-logits@n)*np.exp(logits@np.maximum(n-1,0))
    w=np.expm1(-logits[n>0])
    expanded=sum(np.prod(w[np.array(bits,dtype=bool)]) for bits in product(range(2),repeat=len(w)))
    assert np.allclose([separate,expanded],target,atol=1.e-12,rtol=0.)
    print('marks',m,'discrepancy',max(abs(expanded-target),abs(separate-target)))
