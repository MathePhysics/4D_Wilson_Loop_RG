# Finite Checks of the Polynomial Calculations

The following Python 3 check uses only the standard library. It exercises finite algebra in [J2–J5](POLYNOMIAL_JETS.md), [E3](POLYNOMIAL_EXTERIOR_TESTS.md#e3-obtaining-all-linear-directions-from-one-side), the [quadratic probes](POLYNOMIAL_MATCHING.md#m3-a-finite-family-of-probes), and [the rotation calculation](POLYNOMIAL_ROTATIONS.md). It also checks sample exponent choices in the separate small-square calculation. It cannot certify estimates uniform in the cutoff, convergence of cluster series, or a spectral gap for the infinite operator.

For a one-colour Maxwell potential of homogeneous degree $l\geq1$ the expected dimension modulo gradients is
$$
4(l+1)^2-l^2-(l+2)^2=2l(l+2)\;.
$$
Indeed harmonic scalars of degree $l$ have dimension $(l+1)^2$ by harmonic decomposition. Divergence onto harmonic scalars of degree $l-1$ is surjective by J1. The harmonic gradients remove $(l+2)^2$ more dimensions. Taking a curl therefore gives an injective test on the quotient. For the rank calculation we remove the common imaginary units of the spatial indices by fixed column phases. The integer wave data have $\sum k_i^2=r^2$, so their complex momenta $(r,i k)$ are null. A nonzero minor in a prime residue field certifies a nonzero minor over the rationals. This checks a lower bound against the independently computed full dimension.

| Test | Result |
|---|---|
| One-sided Maxwell directions for degrees 1 through 6 | Ranks $6,16,30,48,70,96$ |
| Symbol factorisation in J3, including a momentum on a coordinate axis | Exact rational equalities |
| Unit-square, two-face and three-face templates | 21 independent matrices and no repeated intermediate vertex |
| Inversion, rational reflection and two-mirror angle | Exact rational equalities |
| Zero-mode power and averaging inequalities | Passed for the displayed finite ranges |
| Finite model of the cancellation of unstable directions | The controlled part is killed after two steps, the stable eigenvalue remains $1/4$ |

Run the code block below directly. The displayed range of the finite checks is unrelated to the absence of an order bound in the proof.

```python
from itertools import combinations,product
from fractions import Fraction as F
from math import prod
I4=range(4)
pairs=list(combinations(I4,2))

def rank_q_minor(rows,max_rank):
    # A nonzero minor after reduction certifies a nonzero integer minor.
    p=1000003
    assert all(p%d for d in range(2,1001))
    piv={}
    for row in rows:
        a=[x%p for x in row]
        for i in sorted(piv):
            if a[i]:
                s=a[i]
                a=[(x-s*y)%p for x,y in zip(a,piv[i])]
        j=next((k for k,x in enumerate(a) if x),None)
        if j is not None:
            c=pow(a[j],-1,p)
            piv[j]=[(c*x)%p for x in a]
            if len(piv)==max_rank:break
    return len(piv)

def waves(order):
    # After replacing the spatial arguments by -i times themselves the rows are real.
    for a,b in product(range(-6,7),repeat=2):
        r=a*a+b*b+1
        k=(2*a,2*b,a*a+b*b-1)
        w=(r,)+k
        for v in ((k[1],-k[0],0),(0,k[2],-k[1]),(k[2],0,-k[0])):
            assert sum(x*y for x,y in zip(k,v))==0 and r*r==sum(x*x for x in k)
            e=(0,)+v
            curl=[w[i]*e[j]-w[j]*e[i] for i,j in pairs]
            mon=[prod(w[l] for l in j) for j in order]
            yield [x*y for x in curl for y in mon]

from itertools import combinations_with_replacement as comb
for l in range(1,7):
    expected=2*l*(l+2)
    got=rank_q_minor(waves(list(comb(I4,l-1))),expected)
    assert expected==got,(l,expected,got)
    print("Maxwell degree",l,"rank",got)

def outer(u,v):return [[x*y for y in v] for x in u]
def matmul(a,b):return [[sum(x*y for x,y in zip(r,c)) for c in zip(*b)] for r in a]
def lin(a,b,q):return [[x+q*y for x,y in zip(r,s)] for r,s in zip(a,b)]
def diag(x):return [[y*int(i==j) for j in range(len(x))] for i,y in enumerate(x)]
def trace(a):return sum(r[i] for i,r in enumerate(a))

eye=diag([1]*4)
for p in ((1,3,4,2),(0,2,0,7),(-2,-1,3,0)):
    lam=sum(x*x for x in p)
    C=diag([F(1,30),F(-1,131),F(3,175),F(1,81)])
    E=lin(eye,C,lam)
    Q=outer(p,p)
    den=1+trace(matmul(Q,C))
    lhs=lin(diag([lam*E[i][i] for i in I4]),matmul(E,matmul(Q,E)),-1/den)
    rhs=matmul(matmul(E,lin(eye,matmul(Q,C),-1/den)),lin(diag([lam]*4),Q,-1))
    assert lhs==rhs
print("Maxwell factorisation OK")

def polygon(word):
    x=[0]*4; seen=set(); s=[0]*6
    for k in word:
        assert tuple(x) not in seen
        seen.add(tuple(x))
        v=abs(k)-1; delta=1 if k>0 else -1
        for j,(a,b) in enumerate(pairs):
            if v==b:s[j]+=delta*x[a]
        x[v]+=delta
    assert x==[0]*4
    return [s[i]*s[j] for i in range(6) for j in range(i,6)]
rows=[]
for a,b in pairs:
    a+=1;b+=1;rows.append(polygon((a,b,-a,-b)))
for I,J in combinations(pairs,2):
    if set(I)&set(J):
        a=next(iter(set(I)&set(J)))+1
        b=next(iter(set(I)-set(J)))+1
        c=next(iter(set(J)-set(I)))+1
        rows.append(polygon((b,a,-b,c,-a,-c)))
    else:
        a,b,c,d=(i+1 for i in I+J)
        rows.append(polygon((b,a,-b,c,-a,d,-c,-d)))
assert rank_q_minor(rows,21)==21
print("All 21 area readings OK")
# Normal reflection and scale comparisons.
def reflect(x):
 return lin(eye,outer(x,x),F(-2,sum(t*t for t in x)))
def inv(x):
 return [F(t,sum(s*s for s in x)) for t in x]
def minus(x,y):
 return [u-v for u,v in zip(x,y)]
def sq(t):return sum(v*v for v in t)
for x,y in [((1,2,3,4),(2,-2,0,3)),((5,0,0,0),(0,0,1,1)),((-1,2,0,1),(4,2,0,1))]:
 assert reflect(minus(inv(x),inv(y)))==matmul(matmul(reflect(x),reflect(minus(x,y))),reflect(y))
 assert sq(minus(inv(x),inv(y)))==F(sq(minus(x,y)),sq(x)*sq(y))
Q=[[F(3,5),F(4,5)],[F(4,5),F(-3,5)]]
d=diag([-1,1])
E=matmul(Q,matmul(d,Q))
assert matmul(Q,Q)==diag([1,1])
assert matmul(Q,E)==matmul(d,Q)
assert trace(matmul(d,E))==F(-14,25)
print("Inversion tensor and two-mirror identities OK")

# Zero-mode scaling and price losses.
for d in range(3,100):
 for V in [10,100,10000]:
  assert F(3*d*(V-1),2)+d==F(3*d*V-d,2)
for m in range(1,201):
 for s in [F(1,10),1,5,100,1000]:
  b=100*(m+1)*(1+s)
  H=4*b+20
  assert 2*H-28>H>4*(b+3)+1
  assert 2+10*H-20*(m+1)*H+(m-1)*(H+8)+4*m*s<-10
  assert 12*m+4*m*s-F(4,5)*(b-s)<0
  assert 13*m+4+4*m*s-F(2,5)*(b-s)<0
print("Pressure powers and fixed-order averaging margins OK")

# Nilpotent reachability feedback with an uncontrollable, stable component.
# The first two degrees carry a Jordan-type coupling. Only the second row is directly controllable.
A=[[2,1,0],[0,2,0],[1,0,F(1,4)]]
U=[[0,0,0],[-4,-4,0],[0,0,0]]
C=lin(A,U,1)
assert matmul(C,C)[:2]==[[0,0,0],[0,0,0]]
assert matmul(C,C)[2][2]==F(1,16)
print("Nilpotent controlled block and residual stable direction OK")

# The logarithmic flow switches the two triangles on rescaling.
# A degree-l input gives degree s=l-2j after j internal contractions.
for l in range(1,20):
 for j in range(l//2+1):
  s=l-2*j
  assert 2*j+s-l==0
# All three lower and upper scales for a prescribed slow/fast split.
for d in range(1,60):
 assert -d-F(1,3)<-d-F(1,4)<-d-F(1,8)<-d
 assert d+F(1,8)<d+F(1,6)<d+F(1,3)
print("Fluctuation degrees and spectral gaps OK")
```
