"""Finite identities for the rotation note. Run with Python 3, standard library only."""
import itertools as it
from collections import defaultdict
from fractions import Fraction as F

def cycles(n):
    fresh = iter(it.count(n))
    count=0
    def vertex(cycle, j):
        return cycle[j], cycle[j-1], cycle[(j+1)%len(cycle)]
    def charge(d, v, i, j, weight):
        assert v!=i and i!=j and v!=j
        d[(v,min(i,j),max(i,j))] += weight
    def put(d,cycle,w):
        nonlocal count
        count+=1
        assert len(cycle)==len(set(cycle)) and len(cycle)>=5
        for j in range(len(cycle)):
            charge(d,*vertex(cycle,j),w)
    base=list(range(n))
    d=defaultdict(F)
    put(d,base,-1)
    aux=defaultdict(lambda:(next(fresh),next(fresh)))
    def four(v,i,j,k,l,t):
        assert len({v,i,j,k,l})==5
        x,xp,yp,y=[next(fresh) for _ in range(4)]
        b={p:next(fresh) for p in (i,j,k,l)}
        for s,r,a in ((i,j,1),(k,l,1),(i,l,-1),(k,j,-1)):
            put(d,[v,s,b[s],x,xp,yp,y,b[r],r],a*t)
    def defects(cycle,weight):
        for r in range(len(cycle)):
            v,i,j=vertex(cycle,r)
            a,b=aux[v]
            four(v,i,j,a,b,weight/2)
            four(v,i,j,b,a,weight/2)
    defects(base,F(1))
    for k in range(n):
        s,t=base[k-1],base[k]
        u,v=([next(fresh) for _ in range(3)] for _ in range(2))
        for loop,w in (([s,t]+u,F(1,2)),([s,t]+v,F(1,2)),([s]+u[::-1]+[t]+v,F(-1,2))):
            put(d,loop,w)
            defects(loop,-w)
    assert not any(d.values())
    return count-1,len(d)

def rounded(p,q):
    # chronological nearest-site jumps, tie up and reversal
    def a(x):return int((x+F(1,2))//1)
    def interp(t):return [a(x+(y-x)*t) for x,y in zip(p,q)]
    order=range(len(p)) if q>p else range(len(p)-1,-1,-1)
    times={F(0),F(1)}
    for x,y in zip(p,q):
        if x==y:continue
        for r in range(min(a(x),a(y))-1,max(a(x),a(y))+1):
            t=(r+F(1,2)-x)/(y-x)
            if 0<t<1:times.add(t)
    times=sorted(times)
    u=interp(0)
    word=[]
    def visit(t):
        v=interp(t)
        for i in order:
            if v[i]!=u[i]:
                assert abs(v[i]-u[i])==1
                word.append((i,v[i]-u[i]))
                u[i]=v[i]
    for s,t in zip(times,times[1:]):
        visit((s+t)/2)
        visit(t)
    return word
def test_words():
    tests=0
    points=list(it.product([F(-3,2),F(-1,2),F(0),F(1,2),F(3,2),F(2)], repeat=2))
    for p,q in it.product(points,repeat=2):
        a=rounded(p,q)
        assert a==[(i,-v) for i,v in reversed(rounded(q,p))]
        for t in (F(1,4),F(1,3),F(1,2),F(2,3),F(3,4)):
            x=tuple((1-t)*u+t*v for u,v in zip(p,q))
            assert a==rounded(p,x)+rounded(x,q)
            tests+=1
    assert ''.join('xy'[i] for i,v in rounded((0,0),(3,4)))=='yxyxyxy'
    return tests
if __name__=='__main__':
    a=[cycles(i) for i in [5,6,7,8,11,14,18,24,32,55,120]]
    print('Exact surgery on',len(a),'cycles with',sum(j for j,k in a),'local tests and',sum(k for j,k in a),'independent turn variables')
    print('Exact subdivisions incl. tied endpoints:',test_words())
