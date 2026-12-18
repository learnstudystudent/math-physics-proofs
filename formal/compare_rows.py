"""Exact audit of the small rows left after *published* high-power bounds.

Scope. The new file checks only the elementary finite part of the comparison.
For rising powers m>=4 the input from previous work is negativity for n>=23.
For ordinary powers m>=4 the input is negativity for n>=5. See AUDIT.md.
No third-party code, proofs or numeric tables are imported.
"""
from math import comb


def row(n,m,rising):
    return [comb(n+k if rising else n,k)**m for k in range(n+1)]


def multiply(f,g):
    h=[0]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        for j,b in enumerate(g):
            h[i+j]+=a*b
    return h


def delta(n,m,rising=True):
    a,b,c=[row(r,m,rising) for r in (n-1,n,n+1)]
    return [x-y for x,y in zip(multiply(a,c),multiply(b,b))]


def check(ok,info):
    if not ok: raise ArithmeticError(info)


def check_persistent(n,rising,start):
    x=n+1 if rising else n
    # The q^2 term is A^m + C^m + D^m - 2 B^m - E^m.
    A,B,C=([comb(n+j,2) for j in (1,2,3)] if rising
           else [comb(n+j,2) for j in (-1,0,1)])
    D,E=x*x-1,x*x
    check(all(0<=y<E for y in (A,C,D)),("bases",n,rising))
    gap=E**start-(A**start+C**start+D**start)
    check(gap>0 and -gap-2*B**start==delta(n,start,rising)[2],
          ("power comparison",n,start,rising))
    # Each y/E is <1, so their sum of powers decreases beyond start.
    return gap


def main():
    check(delta(7,5)[2]==-499140,"Zhou")
    check(delta(23,4)[2]==-2999950,"Patel")
    check(delta(8,3,False)[2]==-84,"Franel")
    check(delta(9,3,False)[2]==324,"Franel next row")
    print("Prior examples: -499140, -2999950, -84, 324.")
    positive=negative=coeffs=0
    for m,expected in zip(range(4,11),(23,7,5,4,4,4,4)):
        failures=[]
        for n in range(3,23):
            h=delta(n,m)
            check(len(h)==2*n+1 and h[0]==0,("support",m,n))
            if n<expected:
                check(min(h[1:])>0,("positive",m,n))
                positive+=1
                coeffs+=len(h)-1
            else:
                check(h[2]<0,("negative",m,n))
                failures.append(n)
                negative+=1
        print("m =",m,"failures among 3..22:",failures)
    check((positive,negative,coeffs)==(30,110,574),"finite count")
    gaps=[check_persistent(n,True,11) for n in range(3,23)]
    ordgaps=[check_persistent(n,False,4) for n in range(2,5)]
    print("Rising 140 rows: 30 strictly positive windows (574 coefficients), 110 failures.")
    print("Rising 20 base checks at m=11. Minimum margin",min(gaps))
    print("Ordinary base margins at m=4, n=2,3,4:",*ordgaps)
    print("PASS: exact finite audit. See AUDIT.md for analytic inputs and n=1,2.")


if __name__=="__main__":
    main()
