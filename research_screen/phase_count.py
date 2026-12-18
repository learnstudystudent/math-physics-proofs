"""Exact number of changes of the maximizing class, after phase_exclusion.py.

Check all possible ties between the two remaining candidates in a closed
unit square by Bernstein subdivision. At every such tie certify the
crossing direction. At specified rational endpoints check strict order
by polynomial signs. Only integers. No floating-point coefficients.
"""
from math import factorial,comb
from small_proof import homogeneous
from phase_exclusion import PARAMS, instance
from cubic_graphs import table
from audit_cubic import spin
from audit_small import dyadic,tree,edges
from phase_exclusion import graph10
from check_constants import require
import audit_switch

# Keys: base. Entries: lower u numerator (scale 10^14), two
# x separators (scale 10^22), +1 if first candidate wins on the left.
GRID={
    1:[(76646631680879,36724800804131359710,36724800804130358937,1)],
    15:[(46208504674425,88613583755604740670,88613583755597817031,1)],
    17:[(46410193687835,87192778497290706111,87192778497283897634,1)],
    12:[(13193672904589,795318472558261217320,795318472558222918323,-1),
        (89682547389183,17383570105897648770,17383570105897768598,1)]}
POWER={1:1,15:2,17:2,12:3}


def controls(f):
    # The common denominator m! n! remains implicit.
    m=len(f)-1;n=len(f[0])-1
    a=[factorial(i)*factorial(m-i) for i in range(m+1)]
    b=[factorial(j)*factorial(n-j) for j in range(n+1)]
    return [[x*a[i]*b[j] for j,x in enumerate(row)] for i,row in enumerate(f)]

def half(q):
    # de Casteljau at the midpoint; return both sets scaled by 2**(len(q)-1).
    m=len(q)-1;L=[];R=[]
    while q:
        L.append(q[0]<<(len(q)-1))
        R.append(q[-1]<<(len(q)-1))
        q=[x+y for x,y in zip(q,q[1:])]
    return L,R[::-1]

def tr(q):
    return list(zip(*q))

def split(q,axis):
    if axis==0:q=tr(q)
    a,b=zip(*(half(r) for r in q))
    if axis==0:return tr(a),tr(b)
    return a,b

def same_sign(q):
    return min(map(min,q))>0 or max(map(max,q))<0

def grad(q,axis):
    if axis==0:q=tr(q)
    vals=[y-x for row in q for x,y in zip(row,row[1:])]
    n=len(q[0])-1
    return min(vals)*n,max(vals)*n

def range_product(r,s):
    L=[x*y for x in r for y in s]
    return min(L),max(L)


def certificate(T,U,D,k,level=0,code=''):
    # Domains split first in u, then in the fractional x-coordinate y.
    # T, U and D are Bernstein control nets scaled by independent positive
    # integers. Opposite orientations are required in the two halves for 12.
    if same_sign(T) or same_sign(D) or same_sign(U):return [1,0,level]
    if k!=12 or level:
        Uy,Uz=grad(U,0),grad(U,1)
        Ty=grad(T,0)
        Dy,Dz=grad(D,0),grad(D,1)
        left=range_product(Uy,Dz)
        right=range_product(Uz,Dy)
        low=(right[0]-left[1] if k==12 and code.startswith("0") else left[0]-right[1])
        if Ty[1]<0 and Uy[1]<0 and low>0:
            print("oriented",code)
            return [1,1,level]
    require(level<24,("unresolved cell",code))
    axis=1-level%2
    a,b=[certificate(*r,k,level+1,code+str(i))
         for i,r in enumerate(zip(*(split(q,axis) for q in (T,U,D))))]
    return [a[0]+b[0],a[1]+b[1],max(a[2],b[2])]


def rational(f,p,q):
    d=len(f)-1
    return [sum(x*p**j*q**(3*d-j) for j,x in enumerate(row))*(-1)**i for i,row in enumerate(f)]
def sign_at(v,n,m):
    b=0
    for i,x in enumerate(reversed(v)):b=b*n+x*m**i
    return b

def pos(v,s,M):
    d=len(v)-1
    c=[x*s**i*M**(d-i) for i,x in enumerate(v)]
    return all(sum(comb(d-i,j-i)*c[i] for i in range(j+1))>0 for j in range(d+1))


def endpoint(f,g,u,sep,sign):
    v,w=[rational(r,u,10**14) for r in (f,g)]
    if sign<0:v,w=w,v
    M=10**22
    require(0<u<10**14 and 0<sep and sign in (1,-1),"separator inputs")
    require(pos(v,sep,M) and sign_at(w,sep,M)<0,("rational crossing test",u))


def candidates(k):
    a,b,h,C=PARAMS[k]
    rows=[]
    for key in [a,b]:
        n,es=instance(k,key)
        f=table(es)[0]
        code=tuple(map(int,key))
        if k==12:spin_edges=audit_switch.graph(code)
        else:
            t,r=tree(10,graph10(k).E)
            spin_edges=edges(t,r,code)
        require(f==spin(n,spin_edges)[0],"spin check")
        rows.append(f)
    return rows


def nets(k):
    f,g=candidates(k)
    a,b,h,C=PARAMS[k]
    d=len(g)-1
    T,U=[homogeneous(r,h,C,5*d) for r in (f,g)]
    require(T==dyadic(f,h,C) and U==dyadic(g,h,C),"two homogeneous conversions")
    require(max(U[-1])<0,"second root is inside the square")
    p=POWER[k]
    diff=[[x-y for x,y in zip(s,r)] for s,r in zip(T,U)]
    require(all(not any(r[-p:]) for r in diff),"factor at u=1")
    # The degree drop in z=u/(1-u) divides T-U by (1-u)^p.
    return T,U,[r[:-p] for r in diff]


def full():
    for k in PARAMS:
        print("Base",k)
        mats=nets(k)
        count=certificate(*map(controls,mats),k)
        print("leaves / oriented / max depth",*count)
        f,g=candidates(k)
        require(len(GRID[k])==1+(k==12),"number of intervals")
        for j,(u,s,t,sgn) in enumerate(GRID[k]):
            if k==12:
                require((u+1<5*10**13 and sgn==-1) if j==0 else (u>5*10**13 and sgn==1),
                        "one bracket in each half")
            else:require(sgn==1,"crossing direction")
            endpoint(f,g,u,s,sgn)
            endpoint(f,g,u+1,t,-sgn)
            print("grid",u,u+1,"separators",s,t,"left sign",sgn)
        print("PASS",k,"crossings",len(GRID[k]),flush=True)
    print("PASS: exactly 1, 1, 1 and 2 maximizing-class changes with phase_exclusion.py.")


if __name__=="__main__":
    full()
