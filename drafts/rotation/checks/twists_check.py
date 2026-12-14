"""Finite complex colours: tree determinant versus compressed period covariance."""
import numpy as np
from itertools import product
from scipy.linalg import cholesky, cho_solve, null_space

def scalar_d(p):
    return np.expm1(1j*p)

def check(N, alpha, m):
    points=np.array(list(product(range(N), repeat=4)))
    indices={tuple(p):j for j,p in enumerate(points)}
    V=len(points)
    omitted=set()
    for x in points[1:]:
        axis=np.nonzero(x)[0][-1]
        q=x.copy(); q[axis]-=1
        omitted.add(4*indices[tuple(q)]+axis)
    for axis in range(4):
        q=np.zeros(4,dtype=int); q[axis]=N-1
        omitted.add(4*indices[tuple(q)]+axis)
    retained=sorted(set(range(4*V))-omitted)
    assert len(retained)==3*V-3
    p=((2*np.pi*points+alpha)/N+np.pi)%(2*np.pi)-np.pi
    d=scalar_d(p)
    lam=(abs(d)**2).sum(axis=1)
    nonzero=lam>0.
    phi=np.zeros_like(p)
    for shift in product(range(-(m//2),m//2+1),repeat=4):
        q=p+2*np.pi*np.array(shift)
        qabs=np.sinc(q/(2*np.pi))/np.sinc(q/(2*np.pi*m))
        u=np.prod(qabs,axis=1)
        delta=((2*m*np.sin(q/(2*m)))**2).sum(axis=1)
        phi[nonzero]+=u[nonzero,None]**2*qabs[nonzero]**2/delta[nonzero,None]
    T=np.zeros_like(phi); T[nonzero]=1./phi[nonzero]
    D=(T*abs(d)**2).sum(axis=1)
    log_ratio=(np.log(T[nonzero]).sum(axis=1)-np.log(D[nonzero])).sum()
    symbol=np.array([np.diag(t).astype(complex) for t in T])
    v=T[nonzero]*d[nonzero]
    symbol[nonzero]-=v[:,:,None]*v[:,None,:].conj()/D[nonzero,None,None]
    F=np.exp(1j*(points@p.T)) / np.sqrt(V)
    Q=np.einsum("xp,pij,yp->xiyj", F, symbol, F.conj(), optimize=True).reshape(4*V,4*V)
    QY=Q[np.ix_(retained,retained)]
    factor=cholesky(QY)
    observed=2*np.log(np.diag(factor).real).sum()
    zeta=scalar_d(alpha)
    cost_error=0.
    if np.linalg.norm(zeta)==0.:
        predicted=log_ratio-4*np.log(N)
    else:
        E=null_space(zeta.conj()[None,:])
        coefs=np.exp(1j*p[:,:,None]*np.arange(N)).sum(axis=-1)
        s=(abs(coefs)**2*phi).sum(axis=0)/V
        covariance=E.conj().T@np.diag(s)@E
        predicted=log_ratio+2*np.log(np.linalg.norm(zeta))+np.linalg.slogdet(covariance)[1]
        # Check the three constrained minima by imposing arbitrary constant
        # seam amplitudes in the three directions perpendicular to zeta.
        J=((points==N-1)[:,:,None]*E[None,:,:]).reshape(4*V,3)
        QJ=Q@J
        cross=QJ[retained]
        reduced=J.conj().T@QJ-cross.conj().T@cho_solve((factor,False),cross)
        cost_error=np.linalg.norm(reduced-np.linalg.inv(covariance))
        assert cost_error<1.e-8, (cost_error,reduced,covariance)
    error=abs(observed-predicted)
    assert error<1e-8, (observed,predicted,error)
    return error,cost_error
if __name__=="__main__":
    rng=np.random.default_rng(413)
    for N in [3,4]:
        for m in [1,3]:
            twists=[[0.,0.,0.,0.],[.2,0.,0.,0.],[0.,np.pi,0.,np.pi],
                    [1.e-5,-2.e-5,0.,1.e-5],rng.uniform(-np.pi,np.pi,4)]
            errors=[check(N,np.array(alpha),m) for alpha in twists]
            e1,e2=np.max(errors,axis=0)
            print(f"N={N}, block ratio={m}, max log determinant error={e1:.3g}, max seam cost error={e2:.3g}")
