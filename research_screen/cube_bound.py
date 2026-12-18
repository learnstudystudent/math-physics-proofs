"""A proof by integer coefficients for the cube covering problem.

No floating-point calculation. The scaled field x = tanh(J) tan(theta)^2
is separated at x = t / d(R*tanh J), d(u) = 1+17/5*u+10u^2+10u^3.
For the base R=1, for the covers R=27/25. Linear comparison also covers
couplings with max(tanh J_e)/min(tanh J_e) up to a/b.
"""
from math import comb
from cube_covers import classes, polynomial, require

WITNESS=(0,0,0,0,3)
BASE=[5,17,50,50]
LIFT=[v*27**j*25**(3-j) for j,v in enumerate(BASE)]
P=10**36


def product(a,b):
    z=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            z[i+j]+=x*y
    return z


def dpower(n,D):
    f=[1]
    for _ in range(n): f=product(f,D)
    return f


def isolate(a,left,right):
    """Integer bisection rounded to an integer grid of mesh 1/P."""
    def sign_at(x):
        return sum(row[0]*(-x)**j*P**(len(a)-1-j) for j,row in enumerate(a))
    lo,hi=left*P//1000,right*P//1000
    require(sign_at(lo)>0>sign_at(hi),"root bracket")
    while hi-lo>1:
        mid=(lo+hi)//2
        if sign_at(mid)>0: lo=mid
        else: hi=mid
    require(sign_at(lo)>0>sign_at(hi),"strict endpoints")
    return lo,hi


def no_smaller_root(a,box):
    # [v^i] (1+v)^d P(0, x v/(1+v)), for x in box.
    # Highest coefficient vanishes at a root. All others must be positive.
    lo,hi=box
    d=len(a)-1
    for i in range(d):
        lb=sum(comb(d-j,i-j)*row[0]*(-(hi if j%2 else lo))**j*P**(d-j)
               for j,row in enumerate(a[:i+1]))
        require(lb>0,("first root",i))


def bands(a,box,i,sign,polynomial_data=None):
    """Lower bound coefficientwise for [v^i] of the cleared polynomial.
    sign=+1 for base, -1 for a cover. For the cover i=d only.
    Every coefficient is scaled by P^d, here P is the root grid denominator.
    """
    d=len(a)-1
    lo,hi=box
    D=polynomial_data if polynomial_data is not None else (BASE if sign>0 else LIFT)
    items=[product(row,dpower(d-j,D)) for j,row in enumerate(a[:i+1])]
    nb=max(map(len,items))
    lbs=[0]*nb
    for j,row in enumerate(items):
        require(min(row)>=0,"positive input polynomial")
        t=lo if sign*(-1)**j>0 else hi
        v=sign*comb(d-j,i-j)*(-D[0]*t)**j*P**(d-j)
        for k,c in enumerate(row):
            lbs[k]+=v*c
    return lbs


def transform(lbs,order):
    require(order>=len(lbs)-1,"wrong degree")
    return [sum(comb(order-j,k-j)*lbs[j] for j in range(min(k+1,len(lbs))))
            for k in range(order+1)]


def prove(a,box,i,sign,vanish,order,polynomial_data=None):
    lbs=bands(a,box,i,sign,polynomial_data)
    if vanish: lbs[0]=0
    co=transform(lbs,order)
    require(min(co[int(vanish):])>0,("failed",i,[j for j,v in enumerate(co) if v<=0][:8]))
    return len(co)-int(vanish)


def test():
    base=polynomial()
    cover=polynomial(WITNESS)
    aa=isolate(base,150,151)
    bb=isolate(cover,139,140)
    no_smaller_root(base,aa)
    no_smaller_root(cover,bb)
    require(bb[1]<aa[0],"separation")
    lower=96447398351936988974
    require(lower**2*aa[1]<10**40*bb[0] and (lower+1)**2*aa[0]>10**40*bb[1],"ratio bracket")
    require(43*bb[1]<40*aa[0] and 25*aa[1]<27*bb[0],"anisotropy range")
    print("separators",BASE,LIFT)
    print("PASS: 43/40 < a/b < 27/25")
    print("strict lower/upper bounds on tangent ratio supremum, denominator 10^20",lower,lower+1)
    print("root scale",P,"base",aa,"cover",bb)
    print("matching base",[(-1)**j*v[0] for j,v in enumerate(base)])
    print("matching cover",[(-1)**j*v[0] for j,v in enumerate(cover)])
    n=0
    for i in range(5):
        n+=prove(base,aa,i,1,i==4,20)
    print("base positive bounds",n)
    cl=classes()
    require(len(cl)==73 and cl[WITNESS]==24,"class count")
    print("orbits",len(cl),"labelled assignments",sum(cl.values()),"extremal orbit size",cl[WITNESS])
    for code in cl:
        n+=prove(polynomial(code),bb,12,-1,code==WITNESS,60)
    require(n==4556,"number of inequalities")
    print("total strictly positive integer lower bounds",n)
    print("PASS")


if __name__=="__main__":test()
