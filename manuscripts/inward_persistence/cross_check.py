"""Independent checks of the inward-shift coefficient certificates.

Run python -B cross_check.py, optionally with --extended. Python 3.10+ and
SymPy are required. The direct test rows use raw binomial coefficients.
The Bernstein pass shares the input polynomials with the main certificates
but uses an affine change of variable and a separate conversion to the
Bernstein basis. This script checks the work. It is not a proof assistant.
"""

from argparse import ArgumentParser
from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from math import comb, factorial, isqrt, lcm, prod

import sympy as sp

import finite as f
import infinite as g
import sharp as sh
import threshold as th


def check(ok, context):
    if not ok:
        raise ArithmeticError(str(context))


def identities():
    """Derive the weighted identities before comparing to the implemented tail."""
    n, h, z, b, r = sp.symbols("n h z b r")
    i, j = h + z, h - z
    X, Y = n + i, n + j
    U = n**2 * (X**2 * (X+1)**2 + Y**2 * (Y+1)**2) - 2*(n+1)**2*X**2*Y**2
    V = X**2 * j**2 * (2*z+1) - i**2 * Y**2 * (2*z-1)
    L = 4*n*h + 2*h + 4*n**2 + 4*n
    low = (2*n*(2*h+2*n)*((n-2*h)*(2*h+2*n)+2*n-2*h)*(2*z)**2
           + 2*n*(4*h*n+2*h+4*n**2+5*n+1)*(2*z)**4)
    check(sp.expand(4*(2*h*U + L*V) - low) == 0, "low coefficients")
    quartic = sp.Poly(h*U + 2*(n+1)*(n+h)*V, z)
    check(quartic.degree() == 4 and not quartic.nth(1) and not quartic.nth(3),
          "even quartic")
    A, B, C = quartic.nth(4), quartic.nth(2), quartic.nth(0)
    J = (16*h**4 + 32*h**3*n + 10*h**2*n**2 + 4*h**3
         + (4*h**2-n**2)*(2*n**2+2*n+h))
    check(sp.expand(4*A*C - B**2 - 4*n**2*(2*n**2+2*n-2*h**2+h)*J) == 0,
          "quartic discriminant")
    check(sp.expand(J.subs(h,n/3) - n**3*(112*n-93)/81) == 0, "J at n/3")
    a = b-r
    D = (n+a-1)*(b+1)
    I = a*(n+b)*(n+b+1)*(n+b+2)
    O = D*(n+a)*(n+a+1)
    K = a*(b+1)*(a+b+3*n+1)-n**3+n
    check(sp.expand(I-O-(r+1)*K) == 0, "boundary factor")
    N = 2*h*n**2*K*(I+O) - 4*(n+1)*(n+h)*a**2*(n+b)**2*D**2
    M = A*r*(r+2)*(3*r**2+6*r-4)/240 + B*r*(r+2)/12 + C
    tail = sp.expand((240*(M*D**2+N)).subs(h,b-r/2))
    check(sp.expand(tail - f.ptail(n-b,b,r)) == 0, "finite.ptail")
    upper = 2*(n*b*(n+b+1)*(n+b+2)-(n+b)*(n+b-1)*(n+1)*(b+1))
    check(sp.expand(upper - (n+b)*(n+b+2) + (2*(n+b)+1)*(n-b)**2) == 0,
          "top coefficient")
    c = sp.Symbol("c")
    tail = sp.Poly(tail.subs(b,n-c), n, r, c)
    check(tail.degree(r) <= 7, "tail degree")
    print("PASS  Symbolic low, tail and top identities", flush=True)
    return {(22-2*i-2*j-k, 18-2*i-j-k, k): int(x)
            for (i,j,k), x in tail.terms()}


def leading_terms(amplitude):
    """Recover the first two limits by continuous moments and endpoint terms."""
    m, y, s, H = sp.symbols("m y s H")
    a0, a1 = (sum(v*m**j*y**k*s**l for (i,j,k,l), v in amplitude.items() if i == d)
              for d in (0,1))
    g0 = 1-m**2+(2*m**2-1)*y**2
    g1 = m*(1-3*m*m/2+(6*m*m-sp.Rational(13,2))*y**2+2*y**4)
    check(sp.expand(g0-a0) == 0, "constant kernel")
    check(sp.expand(a1-g1-3*m*(s**2-y**2)*g0/2) == 0, "linear kernel")
    moments = {0: H, 2: (H-1)/2, 4: (3*(H-1)/2-s**2)/2}

    def integrate(p):
        return sum(v*moments[d] for (d,), v in sp.Poly(p,y).terms())

    F = (1+H)/2-m**2
    P = H*(3*m*s**2/4-3*m/8-1/(4*s))-3*m**3/2+m**2*s-m*s**2+11*m/8-s/2+1/(4*s)
    check(sp.expand(integrate(a0)-F) == 0, "limit F")
    check(sp.expand(integrate(a1)+(a0.subs(y,s)-F)/(2*s)-P) == 0, "correction P")
    print("PASS  Continuous profile F and correction P", flush=True)


def check_moments(amplitude):
    """At e=1 and s=r/2 compare the moment formula with finite integer sums.

    Each side is polynomial in r of degree at most d after averaging. Checking
    d+1 values suffices. Homogeneity then restores all e.
    """
    max_degree = max(x[2] for x in amplitude) + 2*g.T
    bernoulli = g.bernoulli(max_degree+1)
    count = 0
    for d in range(0,max_degree+1,2):
        values = g.moment(d,bernoulli)
        den = lcm(*(x.denominator for x in values))
        coeffs = [int(x*den) for x in values]
        for r in range(d+1):
            # Both sides multiplied by 2**d * (r+1) * den.
            s = sum(v*r**(d-j)*2**j for j,v in enumerate(coeffs))
            raw = sum((2*j-r)**d for j in range(r+1))
            check(s*(r+1) == raw*den, ("moment",d,r))
            count += 1
    print("PASS  Grid moments through degree", max_degree, "at", count, "nodes",
          flush=True)


@lru_cache(None)
def basis(n, a, b):
    """Bernstein matrix without the project's rational variable substitution.

    First expand (a+(b-a)t)^i in powers t^k. Then the degree-n Bernstein
    coefficients of t^k are binom(j,k)/binom(n,k), 0 <= j <= n.
    """
    D = lcm(a.denominator,b.denominator)
    lo, dx = int(a*D), int((b-a)*D)
    fac = factorial(n)
    out = []
    for i in range(n+1):
        cc = [comb(i,k)*lo**(i-k)*dx**k*D**(n-i)*(fac//comb(n,k))
              for k in range(i+1)]
        row = []
        for j in range(n+1):
            v = sum(comb(j,k)*cc[k] for k in range(min(i,j)+1))
            if v:
                row.append((j,v))
        out.append(row)
    return out, D**n*fac


def independent_lower(p, den, box):
    degree = tuple(map(max,zip(*p)))
    check(len(box)==len(degree)==3 and min(map(min,p)) >= 0, "box")
    for axis, (n,(a,b)) in enumerate(zip(degree,box)):
        rows, factor = basis(n,a,b)
        den *= factor
        accum = defaultdict(int)
        for key,v in p.items():
            for j,x in rows[key[axis]]:
                accum[key[:axis]+(j,)+key[axis+1:]] += v*x
        p = accum
    # Unstored coefficients have value zero.
    smallest = min(p.values())
    if len(p)<prod(x+1 for x in degree):
        smallest = min(0,smallest)
    return Q(smallest,den)


def compare_bound(name, p, den, box, expected, scale=10**8):
    low = independent_lower(p,den,box)
    check(low == g.bernstein(p,den,box), ("Bernstein fraction",name))
    check((low==expected if scale==1 else low*scale//1==expected),
          ("reported lower bound",name))
    print("PASS  Bernstein", name, expected, "/", scale, flush=True)


def compose_horner(p,den,kappa,tau,delta):
    """Restrict p to a path by nested integer Horner evaluation."""
    _, nw, ns = map(max,zip(*p))
    variables = (sh.SS,sh.AL,sh.BE,kappa,tau,delta)
    D = lcm(*(x.denominator for x in variables))
    w = tuple(int(x*D) for x in (sh.AL,sh.BE,kappa))
    s = tuple(int(x*D) for x in (sh.SS,-tau,delta))
    rows = defaultdict(lambda: defaultdict(dict))
    for (i,j,k), a in p.items():
        rows[k][j][i] = a*D**(nw+ns-j-k)

    def eval_poly(values, variable):
        ans = {}
        for i in range(max(values),-1,-1):
            q = defaultdict(int,values.get(i,{}))
            for j, a in ans.items():
                for shift, b in enumerate(variable):
                    q[j+shift] += a*b
            ans = {k:x for k,x in q.items() if x}
        return ans

    by_s = {k:eval_poly(terms,w) for k,terms in rows.items()}
    curve = eval_poly(by_s,s)
    div = den*D**(nw+ns)
    original, d = sh.path(p,den,kappa,tau,delta)
    check(all(curve.get(i,0)*d == original.get(i,0)*div
              for i in set(curve)|set(original)), "path substitution")
    return curve,div


def certificates():
    far = identities()
    amplitude, _ = g.make_series()
    leading_terms(amplitude)
    check_moments(amplitude)
    p, _, d = g.average(amplitude)
    check(len(p)==2679 and tuple(map(max,zip(*p)))==(10,12,88), "average sizes")
    E, W = Q(1,64), Q(929,5000)
    L, S = Q("1.16"), Q("1.255")
    compare_bound("far",far,1,[(0,Q(1,4)),(0,1),(0,W)],Q(6670877,625000),1)
    local = [
        ("witness",-1,W,1,Q("1.202"),Q("1.210"),4691255),
        ("radial derivative",2,0,W,0,Q("1.256"),327903461),
        ("eventual",1,0,Q(".184"),0,S,3245597),
        ("inner",1,0,W,S,Q("1.4"),2661593),
        ("outer",1,0,W,Q("1.4"),2,1250280568),
    ]
    for name,kind,x0,x1,y0,y1,expected in local:
        if kind==2:
            poly = {k:(2-sum(k))*v for k,v in p.items()}
            den = 2*d
        else:
            poly = {k:kind*v for k,v in p.items()}
            den = d
        compare_bound(name,poly,den,[(0,E),(x0,x1),(y0,y1)],expected,10**10)

    def partial(poly, axis):
        ans = {}
        for key, v in poly.items():
            if key[axis]:
                index = tuple(m-int(a==axis) for a,m in enumerate(key))
                ans[index] = key[axis]*v
        return ans

    ds, dw = partial(p,2), partial(p,1)
    box = [(0,E),(0,W),(L,S)]
    compare_bound("-p_w",{k:-v for k,v in dw.items()},d,box,231999999)
    compare_bound("p_ss",partial(ds,2),d,box,467876005)
    compare_bound("p_w",dw,d,box,-293176586)
    compare_bound("left",p,d,[(0,E),(0,W),(0,L)],535911)
    paths = [
        ("upper",p,Q(".037"),Q("1.17"),0,2,1,452941),
        ("negative slope",ds,Q(".037"),Q("1.17"),0,1,-1,-389207),
        ("positive slope",ds,Q(".037"),Q("1.17"),0,1,1,-3927893),
        ("lower left",p,Q(".1131"),Q("1.42"),Q(3,8),2,-1,529827),
        ("lower right",p,Q(".1131"),Q(".92"),Q(3,8),2,-1,432607),
    ]
    for name,poly,cp,tau,delta,offset,sign,expected in paths:
        coeffs,den = compose_horner(poly,d,cp,tau,delta)
        q = {(i-offset,0,0):v*sign for i,v in coeffs.items() if i>=offset and v}
        compare_bound(name,q,den,[(0,E),(0,1),(0,1)],expected)


def raw_rows(n,b,limit):
    """Read the signed coefficients from three raw squared-binomial rows."""
    values = []
    for t in (-1,0,1):
        u, k = n+t, b+t
        x = comb(u+k,k)
        row = []
        for _ in range(limit+1):
            row.append(x*x)
            if k>0:
                x, rem = divmod(x*k,u+k)
                check(rem==0,"binomial product")
            else:
                x=0
            k -= 1
        values.append(row)
    return values


def difference(rows,r):
    low,center,high = rows
    return sum(low[j]*high[r-j]-center[j]*center[r-j] for j in range(r+1))


def exact_signs(rows, deficits):
    return "".join("+" if diff>0 else "-" if diff<0 else "0"
                   for r in deficits for diff in [difference(rows,r)])


def raw_tests():
    count = 0
    for n in range(2,85):
        for b in range(1,n):
            rows = raw_rows(n,b,2*b)
            signs = exact_signs(rows, range(2*b+1))
            check(signs[-1]=="0" and all(x=="+" for x in signs[b+1:-1]),
                  ("low degrees",n,b))
            passed = f.check_row(n,n-b)==2
            check(all(x=="+" for x in signs[:-1]) if passed else "-" in signs,
                  ("complete raw row",n,b))
            count += 1
    print("PASS  Raw convolutions of all supported degrees in",count,"small rows",
          flush=True)

    # Eight deficits per row bracketing each transition. The center approximation
    # merely chooses which coefficients to test. All signs use integer arithmetic.
    count = 0
    for c in range(1,22):
        result,_,_ = th.threshold(c)
        for b in (result-1,result,result+1):
            n=b+c
            r0=isqrt(2444**2*n)//1000-2
            deficits = range(r0-4,r0+4)
            signs = exact_signs(raw_rows(n,b,r0+3),deficits)
            check(("-" in signs)==(b<result), ("transition window",c,b,signs))
            count += len(signs)
    print("PASS  Raw transition-window coefficients",count,flush=True)


def scaled_values(n,b,r):
    """Falling-factorial cross-products with a common integer scale.

    For a row t, multiply all reversed coefficients by the square of
    falling(n+b+2*t,r) divided by the top coefficient. Equalize scales
    across the outer and central rows using their unsquared top ratio.
    This route uses neither fixed-point bounds nor a recurrence for
    consecutive summands of a convolution.
    """
    u = n+b
    p = n*b*(u+1)*(u+2)
    q = (n+1)*(b+1)*u*(u-1)
    values,den = [],[]
    for t in (-1,0,1):
        v = u+2*t
        den.append(prod(range(v-r+1,v+1)))
        x = den[-1]
        row = [x*x]
        for j in range(r):
            x,rem = divmod(x*(b+t-j),v-j)
            check(rem==0,("scaled row",n,b,t))
            row.append(x*x)
        values.append(row)
    left = (p*den[1]*den[1])**2
    right = (q*den[0]*den[2])**2

    def sign(k):
        l,a,h = values
        outer = sum(l[j]*h[k-j] for j in range(k+1))
        inner = sum(a[j]*a[k-j] for j in range(k+1))
        return int(left*outer>right*inner)-int(left*outer<right*inner)
    return sign


def bigger_tests(extended):
    samples = [(12,4169),(17,8399),(45,59181),(64,119826)]
    if extended:
        samples += [(100,292793),(149,650355),(150,659118),(175,897262)]
    for c,expected in samples:
        result,(lo,hi),report = th.threshold(c)
        check(expected==result, ("threshold",c))
        for b in range(lo-1,hi+1):
            n=b+c
            deficits = th.deficits(n,128)
            calc = scaled_values(n,b,max(deficits))
            signs = {k:calc(k) for k in deficits}
            check((min(signs.values())<0)==(b<result), ("scaled transition",c,b))
            if b==lo:
                check(all(signs.get(k)==v for k,v,_ in report),("reported sign",c))
        print("PASS  Scaled exact coefficients for c =",c,"T =",result,flush=True)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--extended",action="store_true",
                        help="also test c = 100, 149, 150, 175 by large integer products")
    args = parser.parse_args()
    certificates()
    raw_tests()
    bigger_tests(args.extended)
    print("PASS  All cross-checks completed.")
