"""Local certificate and direct play tests for 0.41 : 0.13.
Python 3.10 or later. Run without -O. No external dependencies.
"""
from functools import cache
from itertools import chain
if not __debug__:
    raise RuntimeError('Assertions must be enabled.')
A={1,3,6,8,13}
B={5,10,15}
def score(n):
    if n in A:return 'A'
    if n in B:return 'B'+str(int(n==10))
    if n>=49:
        q=(n-(43 if n%2 else 48))//2
        return q,(q+n)%2
    if n in {4,7,11,14,17,18,21,24,27,28,31,34,38,41,48}:return 0,0
    if n in {2,9,12,16,19,22,23,26,29,33,36,43}:return 0,1
    if n==20:return -1,0
    if n in {25,35,45}:return 1,0
    if n in {30,40}:return 1,1
    if n in {32,42}:return 2,0
    if n in {37,47}:return 2,1
    if n==39:return 3,0
    if n==44:return 3,1
    if n==46:return 4,0
    raise ValueError(n)

def left(n):
    if n==2:yield ()
    for i in range(1,n-1):
        yield (i,n-1-i)
def right(n):
    return (n-2,) if n>2 else ()

def plain(x):
    return not any(h in A or h in B for h in x)
def value(x):
    assert plain(x)
    return sum(score(i)[0] for i in x),sum(score(i)[1] for i in x)%2

def local(n):
    r=right(n)
    clean=[value(x) for x in left(n) if plain(x)]
    if n in A:
        assert not clean
        assert r==() or r[0] in A or value(r)==(0,0)
        return
    if n in B:
        assert r[0] in A
        assert set(clean)=={(0,int(n==10))}
        return
    q,e=score(n)
    assert q>=-1 and (q<0)==(n==20) and e in (0,1)
    if not plain(r):
        assert r[0] in B and int(r[0]==10)==e and q==0
    for p in (0,1):
        t=min((q-a+2*(p^e^b) for a,b in clean),default=float('inf'))
        assert t>=1-2*p
        if q<0:assert t==1-2*p
        if (q>0 and p==0) or (e==1 and p==1):assert t<=q
        if plain(r):
            a,b=value(r)
            u=q-a+1-2*(p^e^b)
        else:
            u=2*p
        assert u<=2*p
        if q>0 or (q<0 and p==0): assert u==2*p
        if q==0 and p==1 and e==1:assert u>=1

def rule(x):
    if any(h in A for h in x):return False,False
    blocks=[h for h in x if h in B]
    if len(blocks)>1:return False,False
    q,p=value([h for h in x if h not in B])
    if blocks:
        return q>=2*(p^int(blocks[0]==10)),False
    return q>=1-2*p,q>=2*p

@cache
def wins(x,side):
    for j,h in enumerate(x):
        if j and x[j-1]==h:continue
        rest=x[:j]+x[j+1:]
        for repl in (left(h) if side==0 else [right(h)]):
            if not wins(tuple(sorted(rest+repl)),1-side):return True
    return False

def parts(n,i=1):
    if n==0:yield ()
    for j in range(i,n+1):
        for tail in parts(n-j,j):
            yield (j,)+tail

@cache
def with_up(x,u,side):
    # Additional component: 1 = up, -1 = down, 0 = absent.
    # The nonzero component can become star, represented by a size-two heap.
    if u:
        y=x if (u==1)==(side==0) else tuple(sorted(x+(2,)))
        if not wins(y,1-side):return True
    for i,h in enumerate(x):
        rest=x[:i]+x[i+1:]
        for repl in (left(h) if side==0 else [right(h)]):
            if not with_up(tuple(sorted(rest+repl)),u,1-side):return True
    return False

def main():
    for i in range(1,106):local(i)
    print('Local certificate passed for sizes 1 to 105.')
    for i in range(106,250):local(i)
    print('Additional local checks through 249 passed.')
    for side in (0,1):
        assert not with_up((20,),1,side)
        assert not with_up((25,),-1,side)
    print('Direct comparisons confirm size 20 = down, size 25 = up.')
    n=0
    for x in chain.from_iterable(parts(i) for i in range(36)):
        assert rule(x)==(wins(x,0),not wins(x,1)),x
        n+=1
    print(n,'positions through total size 35 checked by direct play.')
    for i in range(36,66):
        assert rule((i,))==(wins((i,),0),not wins((i,),1)),i
    print('Singletons through size 65 passed.')

if __name__=='__main__':
    main()
