"""Additional audit, stdlib only, no imports from the two primary proof paths.
Recompute each sharp constant from the matching polynomial by deletion of a
vertex. Sturm counts via exact rational polynomial division are independent
of the Bernstein tests. Read the stated candidates and proposed intervals,
not the old polynomial tables. This verifies the constants, not optimality.
"""
from pathlib import Path
from functools import lru_cache
from fractions import Fraction
from math import isqrt
from itertools import permutations
import re

SOURCE=Path(__file__).resolve().parents[1]/'research_screen'
S=10**36
def expect(ok,detail):
    if not ok:raise ArithmeticError(detail)


def lift(n,E,key):
    # Reconstruct the stated tree convention using unordered cuts.
    remaining=set(range(1,n)); chords=set(E)
    while remaining:
        edge=min(e for e in chords if len(set(e)&remaining)==1)
        remaining.difference_update(edge)
        chords.remove(edge)
    P=list(permutations((0,1,2)))
    expect(len(key)==len(chords),"encoding")
    perm=dict(zip(sorted(chords),[P[int(t)] for t in key]))
    lifted=[(i+n*a,j+n*b) for i,j in E for a,b in enumerate(perm.get((i,j),(0,1,2)))]
    return lifted


def matching(n,E):
    adj=[0]*n
    for i,j in E:
        expect(i!=j and not adj[i]>>j&1,"simple")
        adj[i]|=1<<j;adj[j]|=1<<i
    expect(len(E)==n*3//2 and all(v.bit_count()==3 for v in adj),"cubic")
    seen=1
    while True:
        nxt=seen
        for i in range(n):
            if seen>>i&1:nxt|=adj[i]
        if seen==nxt:break
        seen=nxt
    expect(seen==2**n-1,"connected")
    @lru_cache(None)
    def delete(V):
        if not V:return (1,)
        i=min((i for i in range(n) if V>>i&1),key=lambda i:(V&adj[i]).bit_count())
        T=V^(1<<i)
        a=list(delete(T))
        # Either i is unmatched, or it is matched to exactly one of its neighbours.
        for j in range(n):
            if T&adj[i]&(1<<j):
                for k,z in enumerate(delete(T^(1<<j)),1):
                    if k==len(a):a.append(0)
                    a[k]-=z
        return tuple(a)
    result=delete(2**n-1)
    delete.cache_clear()
    expect(result[:2]==(1,-len(E)),"empty and singleton counts")
    return result


def sturm(p):
    R=[list(map(Fraction,p)),[Fraction(i*x) for i,x in enumerate(p) if i]]
    while R[-1]:
        a=R[-2][:]
        b=R[-1]
        while len(a)>=len(b):
            y=a[-1]/b[-1]
            for j,t in enumerate(reversed(b),1):a[-j]-=t*y
            while a and a[-1]==0:a.pop()
        R.append([-t for t in a])
    return R[:-1]


def val(p,x):
    y=0
    for a in reversed(p):y=y*x+a
    return y


def variation(R,x):
    v=[val(p,x) for p in R]
    signs=[a>0 for a in v if a]
    return sum(a!=b for a,b in zip(signs,signs[1:]))


def isolate(p,a):
    R=sturm(p)
    lo,hi=Fraction(a,S),Fraction(a+1,S)
    expect(val(p,lo)>0>val(p,hi),"signs")
    v0=variation(R,Fraction(0))
    expect(v0==variation(R,lo)==1+variation(R,hi),"first positive root")
    if len(R[-1])>1:
        common=sturm(R[-1])
        expect(variation(common,lo)==variation(common,hi),"simple")
    return a


def lines(name):
    return (SOURCE/name).read_text('utf-8-sig').splitlines()


def main():
    claims={}
    for line in lines('small_proof.txt'):
        if line.startswith("roots "):
            _,n,k,key,a,b,t,_,_=line.split()
            claims[int(n),int(k)]=(key,int(a),int(b),int(t))
    for line in lines('cubic.txt'):
        if line.startswith("G "):
            k=int(line.split()[1])
            key=re.search(r" w ([0-5]{5}) ",line).group(1)
        if 'lower numerators' in line:a,b=map(int,line.split()[-2:])
        if 'truncated to 20' in line:
            claims[8,k]=(key,a,b,int(line.split()[-1].replace('.','')))
    expect(len(claims)==27,"candidate count")
    confirmed={}
    for s in lines("catalog.txt"):
        if s.startswith('order '):continue
        n,k,word,*rest=s.split()
        n,k=map(int,(n,k))
        E=[(int(i),int(j)) for i,j in zip(word[::2],word[1::2])]
        key,a,b,d=claims[n,k]
        isolate(matching(n,E),a)
        isolate(matching(3*n,lift(n,E,key)),b)
        lo=isqrt(b*10**40//(a+1))
        expect(d==lo and lo**2*(a+1)<b*10**40 and (lo+1)**2*a>(b+1)*10**40,"ratio bracket")
        confirmed[n,k]=lo
        print("n=%2d id=%2d code=%s  lower=%020d / 10^20"%(n,k,key,lo))
    expect(set(claims)==set(confirmed),"catalogue")
    order=sorted(confirmed,key=confirmed.get)
    expect(order[-1]==(10,4) and confirmed[10,4]>confirmed[order[-2]]+1,"maximal interval")
    print("PASS: all 54 matching roots and 27 constants. Unique largest bracket on (10,4).")


if __name__=='__main__':main()
