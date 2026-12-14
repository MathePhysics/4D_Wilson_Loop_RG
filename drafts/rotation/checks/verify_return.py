"""Exact finite checks of the reflection averages and slab periods."""
from collections import Counter
from fractions import Fraction as F
import itertools
import math


def Q(z):
    x,y=z
    return (3*x+4*y)/F(5),(4*x-3*y)/F(5)
def A(z):
    x,y=z
    return 2*x-y,x+2*y
def d(z): return (-z[0],z[1])
def E(z): return Q(d(Q(z)))
def R(z): return d(E(z))

def rotations():
    for x,y in [(1,0),(0,1)]:
        assert Q(A((x,y))) == A((x,-y))
        assert R((x,y)) == ((-7*x+24*y)/F(25),(-24*x-7*y)/F(25))
        assert E(E((x,y)))==(x,y)
    for n,m in [(1,3),(2,2),(3,1)]:
        v={0:(25**(2*n),0)}
        for j in range(1,2*n+1):
            x,y=R(v[j-1])
            assert x.denominator==y.denominator==1
            v[j]=int(x),int(y)
            v[-j]=int(x),-int(y)
        total=Counter()
        for k in range(-n,n+1):
            part=Counter({(0,0):1})
            assert k-n<=0<=k+n
            for j in range(k-n,k+n+1):
                a,b=v[j]
                q=Counter()
                for (x,y),w in part.items():
                    for i in range(-m,m+1):
                        q[x+i*a,y+i*b]+=w
                part=q
            total.update(part)
        assert Counter({d(z):w for z,w in total.items()})==total
        moved=Counter({E(z):w for z,w in total.items()})
        mass=(2*n+1)*(2*m+1)**(2*n+1)
        assert sum(total.values())==mass
        l1=F(sum(abs(total[z]-moved[z]) for z in total.keys()|moved.keys()),mass)
        assert l1<=F(2,2*n+1)
        print('P10 n,m',n,m,'atoms',len(total),'L1',l1,'upper bound',F(2,2*n+1))


def det(a):
    if not a: return 1
    return sum((-1)**i*v*det([b[:i]+b[i+1:] for b in a[1:]]) for i,v in enumerate(a[0]))

def slabs():
    # Coordinates (x,y,v,w) in units of q. Each group is one occupied torus.
    groups=[list(itertools.product((-50,50),(-50,50),(-100,100),(-100,100)))]
    power=F(1,16)
    for (i,j),length,width,offset in [((0,2),500,100,20), ((1,3),500,100,40),
                                      ((0,1),100,20,4)]:
        new=[]
        for g in groups:
            assert len({(z[i]+z[j])%width for z in g})==1
            base=(g[0][i]+g[0][j]-offset)%width
            cells={}
            for z in g:
                r=(z[i]+z[j]-base)%length
                assert r%width==offset
                reflected=list(z)
                reflected[i]-=offset
                reflected[j]-=offset
                cells.setdefault(r//width,[]).extend([z,tuple(reflected)])
            assert len(cells)==4
            new.extend(cells.values())
        groups=new
        power/=2
        assert sum(map(len,groups))*power==1
        print('V4 axes',i,j,'occupied',len(groups),'multiplicity',list(set(map(len,groups))),'power',power)
    for g in groups:
        assert len(g)==2 and len({z[0]%20 for z in g})==2
        assert len({z[0]%2 for z in g})==1 and abs(g[0][0]-g[1][0])==4
    power/=2
    assert sum(map(len,groups))*2*power==1
    # Tangential generators after each cut, units of q.
    before=[(100,0,100,0),(0,100,0,100),(500,0,-500,0),(0,500,0,-500)]
    def sub(v,w,k): return tuple(x-k*y for x,y in zip(v,w))
    a,b,c,e=before
    tang=[sub(a,b,1),sub(c,a,5),sub(e,b,5)]
    assert all(v[0]+v[1]==0 for v in tang) and abs(det([a]+tang))==abs(det(before))
    u=(20,20,0,0)
    final=[(4,0,0,0),sub(tang[0],u,5)]+tang[1:]
    assert abs(det(final))*5==abs(det([u]+tang))
    assert all(v[0]==0 and all(t%20==0 for t in v) for v in final[1:])
    times=[(1,0,0,0),(1,1,0,0),(1,0,1,0),(1,0,0,1)]
    assert abs(det(times))==1
    for t in times:
        assert math.gcd(*(sum(x*y for x,y in zip(t,z)) for z in final))==4
        assert t[0]*2==2
    print('V4 axial cut: occupied',sum(map(len,groups)), 'Gram power',power,'period basis',final)

if __name__ == '__main__':
    rotations()
    slabs()
