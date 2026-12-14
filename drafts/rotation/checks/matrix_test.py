"""Independent finite test of the nilpotent repair of U 3335-3353.
Pauli expansion on each of five slots of an oriented Wilson word.
An incomplete word is stored BEFORE contraction, so tensor equality
is a stronger check than equality after joining. All arithmetic exact.
"""
from collections import defaultdict
from functools import reduce
from itertools import product
from math import factorial
from fractions import Fraction as Q
import random

rng=random.Random(5193)
n=5
I,X,Y,Z=((1,0,0,1),(0,1,1,0),(0,1,-1,0),(1,0,0,-1))
def times(A,B):
    a,b,c,d=A
    e,f,g,h=B
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)
assert times(X,Y)!=times(Y,X)
empty=(None,)*n
unit={empty:Q(1)}
def add(*fs):
    ans=defaultdict(int)
    for f in fs:
        for t,c in f.items(): ans[t]+=c
    return {t:c for t,c in ans.items() if c}
def scale(c,f): return {t:c*a for t,a in f.items() if c*a}
def mul(f,g):
    ans=defaultdict(int)
    for t,c in f.items():
        for u,d in g.items():
            if any(a and b for a,b in zip(t,u)): continue
            ans[tuple(a or b for a,b in zip(t,u))]+=c*d
    return {t:c for t,c in ans.items() if c}
def exp(f):
    assert not f.get(empty)
    ans=power=unit
    for j in range(1,n+1):
        power=mul(power,f)
        ans=add(ans,scale(Q(1,factorial(j)),power))
    return ans
def make(k):
    def term():
        slots=rng.sample(range(n),rng.choice((1,1,2)))
        return {tuple(rng.choice((I,X,Y,Z)) if j in slots else None
                      for j in range(n)):Q(rng.choice((-2,-1,1,2)))}
    return add(*(term() for _ in range(k)))
def partitions(b):
    if not b:
        yield ()
        return
    for ps in partitions(b[1:]):
        yield (b[:1],)+ps
        for j in range(len(ps)):
            yield ps[:j]+(b[:1]+ps[j],)+ps[j+1:]
def extract(coeff):
    return add(*(reduce(mul,(coeff[p] for p in ps),unit)
                 for ps in partitions((0,1,2))))
def project(f,order):
    value=0
    for t,c in f.items():
        if None not in t:
            A=reduce(times,[t[i] for i in order])
            value+=c*Q(A[0]+A[3],2)
    return value
count=zero=signals=ordering=0
for trial in range(36):
    marks={j:make(3) for j in range(3)}
    terms={p for ps in partitions((0,1,2)) for p in ps}
    coeff={p:add(make(4),scale(Q(0 if trial%3==0 else rng.randint(-1,2)),unit))
           for p in sorted(terms)}
    ordinary=make(5)
    before=mul(exp(ordinary), extract(coeff))
    corrected={p:mul(f,exp(scale(-1,add(*(marks[j] for j in p)))))
               for p,f in coeff.items()}
    after=mul(exp(add(ordinary,*marks.values())), extract(corrected))
    assert before==after
    count+=1
    zero+=not before.get(empty)
    a=project(before,range(n))
    assert a==project(after,range(n))
    signals+=bool(a)
    ordering+=a!=project(before,[1,0,2,3,4])
assert signals and ordering and zero
print('Full tensor equalities:',count)
print('Zero constant coefficients:',zero)
print('Nonzero normalized traces of complete word:',signals)
print('Trace sensitive to swapping first two slots:',ordering)
