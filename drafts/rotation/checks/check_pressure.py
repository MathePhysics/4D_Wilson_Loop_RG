"""Check one colour of the flat Wilson Hessian on a four-dimensional torus."""
from itertools import product,combinations
import numpy as np
from scipy.sparse import coo_matrix
from scipy.linalg import cholesky

for n in [3,4,5]:
    pts=list(product(range(n),repeat=4))
    index={p:i for i,p in enumerate(pts)}
    def edge(p,d):
        return 4*index[p]+d
    def move(p,d):
        q=list(p);q[d]=(q[d]+1)%n
        return tuple(q)
    omitted=set()
    for p in pts[1:]:
        d=max(i for i in range(4) if p[i])
        q=list(p);q[d]-=1
        omitted.add(edge(tuple(q),d))
    for d in range(4):
        q=[0]*4;q[d]=n-1
        omitted.add(edge(tuple(q),d))
    rem=sorted(set(range(4*n**4))-omitted)
    assert len(rem)==3*n**4-3
    r,c,w=[],[],[]
    for p in pts:
        for i,j in combinations(range(4),2):
            r.extend([len(r)//4]*4)
            c.extend([edge(p,i),edge(move(p,i),j),edge(move(p,j),i),edge(p,j)])
            w.extend([1.,1.,-1.,-1.])
    curl=coo_matrix((w,(r,c)),shape=(6*n**4,4*n**4)).tocsr()[:,rem]
    hessian=(curl.T@curl).toarray()
    logdet=2*np.log(np.diag(cholesky(hessian))).sum()
    lam=4*(np.sin(np.pi*np.array(pts[1:])/n)**2).sum(axis=1)
    exact=2*np.log(lam).sum()-4*np.log(n)
    err=abs(logdet-exact)
    assert err<1e-8
    print(f'N={n}  rank={len(rem)}  log determinant error={err:.3g}')
print('Fourier quadrature of the extensive-subtracted log determinant')
for n in [6,12,24,48,96]:
    s=4*np.sin(np.pi*np.arange(n)/n)**2
    p=s[:,None,None]+s[None,:,None]+s[None,None,:]
    total=0.
    for j in range(n):
        tmp=p+s[j]
        if not j: tmp[0,0,0]=1.
        total+=np.log(tmp).sum()
    value=2*total-4*np.log(n)
    if n>6:
        print(f'N={n}, logdet(N) - 16 logdet(N/2) = {value-16*last:.7f}')
    last=value
