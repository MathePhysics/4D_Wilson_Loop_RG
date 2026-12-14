"""Finite consistency tests in the rotation argument. Python 3, standard library.
These checks do not prove an estimate uniform in scale or volume.
"""
from collections import Counter
from itertools import permutations, product, combinations
from fractions import Fraction as F
from random import Random
from math import gcd,lcm

gen=Random(134567)

def adj(a):
    return tuple(zip(*a))

def mul(a,b):
    return tuple(tuple(sum(u*v for u,v in zip(x,y)) for y in adj(b)) for x in a)

def dot(a,x):
    return tuple(sum(u*v for u,v in zip(row,x)) for row in a)

def diag(*xs):
    return tuple(tuple(z if i==j else 0 for j in range(len(xs))) for i,z in enumerate(xs))

def det(a):
    if not a: return 1
    return sum((-1)**j*t*det(tuple(row[:j]+row[j+1:] for row in a[1:]))
               for j,t in enumerate(a[0]))

def turn_tests():
    Q=((F(3,5),F(4,5)),(F(4,5),F(-3,5)))
    A=((2,-1),(1,2))
    H=diag(-1,1)
    E=mul(mul(Q,H),Q)
    R=mul(H,E)
    assert mul(Q,Q)==diag(1,1)
    assert mul(Q,A)==mul(A,diag(1,-1))
    assert mul(Q,E)==mul(H,Q)
    assert R==((F(-7,25),F(24,25)),(F(-24,25),F(-7,25)))
    assert mul(H,mul(R,H))==adj(R)
    count=0
    for m in range(1,21):
        periods=mul(Q,diag(5*m,5*m))
        assert abs(det(periods))==25*m*m
        assert gcd(*(int(z) for z in periods[0]))==m
        untwisted=mul(periods,((-1,4),(1,-3)))
        assert untwisted[0]==(m,0) and abs(untwisted[1][1])==25*m
        count+=1
    # a/a' = b(Qx)/b(x) in multiplicative notation.
    b=lambda x: sum(t**4 for t in x)
    a=lambda x: x[0]*x[1] + x[0]**2
    ap=lambda x: a(x)-b(dot(Q,x))+b(x)
    for x in product(range(-7,8),repeat=2):
        for j in range(18):
            y=dot(E,x)
            assert a(x)-a(y)-ap(x)+ap(y)==b(y)-b(x)
            x=dot(R,x)
            count+=1
    return count

def residue_tests():
    count=0
    for t in range(450):
        ns=[gen.randint(1,15) for _ in range(gen.randint(2,7))]
        d=lcm(*ns)
        alpha=gen.randrange(d)
        stops=[alpha%n+n*gen.randint(1,20) for n in ns]
        g=alpha+d*(max(stops)//d+1)
        K=1+g+gen.randint(2,10)*d
        assert all(g>f and (g-f)%n==(K-1-g)%n==0 for n,f in zip(ns,stops))
        for L in (65,67,81,125,133,271,1000000007):
            H=2*5**3*L**2
            assert H%250==0 and L%2==1
            count+=1
    return count

def line_tests():
    # Compare coefficients of independent straight logs and ordered turns.
    def charges(sides):
        d=Counter()
        for i,(axis,n) in enumerate(sides):
            nxt=sides[(i+1)%len(sides)][0]
            d['site',axis]+=n
            d['join',axis,axis]+=n-1
            d['join',axis,nxt]+=1
        return d
    count=0
    for axes in permutations(range(1,5),3):
        for signs in product([-1,1],repeat=3):
            a,b,c=(v*s for v,s in zip(axes,signs))
            base=[(a,8),(b,5),(c,11),(-a,8),(-b,5),(-c,11)]
            for L,Q,M in product((65,67,271),(1,4),(1,5,17)):
                s=L**Q
                t=charges([(v,n*M) for v,n in base])
                for v,n in base:
                    for k,u in charges([(v,28*M)]).items():
                        t[k]+=F((s-1)*n,28)*u
                assert t==charges([(v,s*n*M) for v,n in base])
                count+=1
    return count

def carriers():
    # Ties on a cyclic word of length 200, with all pieces in [0,70].
    # Each link has members and a contact set. Use each possible carrier.
    def groups(arcs,links,contacts,carrier):
        n=len(arcs)
        comp=[{i} for i in range(n)]
        def join(a,b):
            c=comp[a]|comp[b]
            for i in c: comp[i]=c
        def close():
            hull=[(min(arcs[i][0] for i in c),max(arcs[i][1] for i in c)) for c in comp]
            for i,j in combinations(range(n),2):
                (a,b),(c,d)=hull[i],hull[j]
                if max(a,c)<=min(b,d) and comp[i]!=comp[j]:
                    join(i,j)
                    return True
            return False
        for anchor,incident in zip(carrier,links):
            for i in incident: join(anchor,i)
        for i,j in contacts:
            join(i if i<n else carrier[i-n],j if j<n else carrier[j-n])
        while close(): pass
        return tuple(sorted({tuple(sorted(c)) for c in comp}))
    count=0
    for _ in range(600):
        n=gen.randrange(3,13)
        arcs=[]
        for i in range(n):
            a=gen.randrange(62)
            arcs.append((a,a+gen.randint(0,8)))
        links=[gen.sample(range(n),gen.randint(2,3)) for _ in range(gen.randint(1,5))]
        contacts=[gen.sample(range(n+len(links)),2) for _ in range(gen.randrange(5))]
        expected=None
        for choice in product(*links):
            value=groups(arcs,links,contacts,choice)
            assert expected is None or value==expected
            expected=value
            count+=1
    return count

if __name__=='__main__':
    for fn in (turn_tests,residue_tests,line_tests,carriers):
        print(fn.__name__,fn())
