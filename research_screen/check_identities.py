"""Exact algebra behind the screening note. Requires SymPy. Does not import proof data."""
import sympy as sp
import check_constants as values
import check_rows as rows

def require(condition, label):
    if not condition:
        raise ArithmeticError(label)

def ident(A,B,label):
    require(sp.cancel(A-B)==0,label)


def far_zone():
    n,i,j,a,b,c,r,h,z=sp.symbols('n i j a b c r h z')
    d=i+j
    X,Y=n+i,n+j
    T=n**2*(X**2*(X+1)**2+Y**2*(Y+1)**2)-2*(n+1)**2*X**2*Y**2
    G=X**2*j**2*(i-j+1)-i**2*Y**2*(i-j-1)
    U=2*n*d+d+4*n**2+4*n
    low=2*n*(d+2*n)*((n-d)*(d+2*n)+2*n-d)*(i-j)**2
    low+=2*n*(2*d*n+d+4*n**2+5*n+1)*(i-j)**4
    ident(4*(d*T+U*G),low,"untruncated sum")
    A=2*(8*h*n**2+8*h*n+h+8*n**3+10*n**2+2*n)
    B=-2*(8*h**3*n+2*h**3+10*h*h*n*n+4*h*h*n-h*n*n-2*n**4-2*n**3)
    C=2*h**3*(h+n)**2
    J=16*h**4+32*h**3*n+10*h**2*n**2+4*h**3+(4*h**2-n**2)*(2*n**2+2*n+h)
    left=(h*T+2*(n+1)*(n+h)*G).subs({i:h+z,j:h-z})
    ident(left,A*z**4+B*z**2+C,"quartic")
    ident(4*A*C-B*B,4*n*n*(2*n*n+2*n-2*h*h+h)*J,"quartic discriminant")
    D=(n+a-1)*(b+1)
    I=a*(n+b)*(n+b+1)*(n+b+2)
    O=D*(n+a)*(n+a+1)
    K=a*(b+1)*(a+b+3*n+1)-n**3+n
    ident(I-O,(b-a+1)*K,"endpoint factor")
    N=(a+b)*n**2*K*(I+O)-4*(n+1)*(n+(a+b)/2)*a*a*(n+b)**2*D**2
    P=sp.Poly(N.subs({a:n-c-r,b:n-c}),n,c,r)
    support=P.monoms()
    require(P.total_degree()<=10 and max(m[0] for m in support if sum(m)==10)<=8,"boundary degree")
    require(max(2*i+j+k for i,j,k in support)<=18,"boundary weight")
    mass=sum(abs(k) for k in P.coeffs())
    roots=sp.symbols('k')
    k=roots
    avg2=sp.summation((k-r/2)**2,(k,0,r))
    avg4=sp.summation((k-r/2)**4,(k,0,r))
    ident(avg2,(r+1)*r*(r+2)/12,"second moment")
    ident(avg4,(r+1)*r*(r+2)*(3*r*r+6*r-4)/240,"fourth moment")
    M=A*r*(r+2)*(3*r*r+6*r-4)/240+B*r*(r+2)/12+C
    poly=((D**2*M).subs({a:n-c-r,b:n-c,h:n-c-r/2})+P.as_expr())
    require(sp.degree(poly,r)<=7,"tail polynomial")
    ident(240*poly,rows.tail_poly(c,n-c,r),"implementation of the tail polynomial")
    ident(J.subs(h,n/3),112*n**4/81-31*n**3/27,"quartic positivity at n/3")
    w=sp.Symbol('w')
    for small_c,small_b,cut in [(1,7,2),(4,120,90),(20,11641,652)]:
        actual=rows.transformed_coefficients(small_c,small_b,cut)
        expr=sum(v*w**j for j,v in enumerate(actual))
        rhs=sp.factorial(7)*(1+w)**7*rows.tail_poly(small_c,small_b,(cut+small_b*w)/(1+w))
        ident(expr,rhs,"tail interpolation")
    print("PASS: sign polynomial used by the row checker and three homogenized instances.")
    print("PASS: centered discrete moments and degree-seven tail polynomial.")
    print("PASS: complete sum identity, truncated quartic, discriminant, endpoint factor.")
    print("Boundary numerator terms",len(support),"l1 norm",mass,"total degree",P.total_degree())
    print("Top n-coefficients",sp.Poly(P.as_expr(),n).all_coeffs()[:2])
    sn=n+b
    ident(2*(n*b*(sn+1)*(sn+2)-sn*(sn-1)*(n+1)*(b+1)),
          sn*(sn+2)-(2*sn+1)*(n-b)**2,"top sign")
    # For c^2 >= b+c, the difference is negative.
    print("PASS: leading-coefficient sign identity.")


def local_zone():
    e,x,s,m,y,H,V=sp.symbols("e x s m y H V")
    def quotient(p,q,degree):
        p,q=sp.Poly(p,e),sp.Poly(q,e)
        result=[]
        for j in range(degree+1):
            v=p.nth(j)-sum(result[j-i]*q.nth(i) for i in range(1,j+1))
            result.append(sp.expand(v/q.nth(0)))
        return result
    def product(f,g):
        return [sp.expand(sum(f[k]*g[j-k] for k in range(j+1))) for j in range(7)]
    L=quotient(1-x*e,(2-x*e)*(2-x*e-e**2),6)
    R=quotient((2-x*e+e**2)*(2-x*e+2*e**2),(1+e**2)*(1-x*e+e**2),6)
    prod=product([f.subs(x,m+y) for f in product(L,L)],
                 [f.subs(x,m-y) for f in product(R,R)])
    coeff=[sp.collect(sp.expand((f+f.subs(y,-y))/2),y) for f in prod]
    g0=1-m**2+(2*m**2-1)*y*y
    g1=m*(1-sp.Rational(3,2)*m*m+(6*m*m-sp.Rational(13,2))*y*y+2*y**4)
    g2=(-7*m**4+9*m**2-2)/4+(46*m**4-78*m**2+11)*y**2/4+(10*m**2-sp.Rational(11,4))*y**4+y**6/2
    for j,w in enumerate([1,0,0,0,g0,g1,g2]):
        ident(coeff[j],w,"pair expansion at "+str(j))
    # W(y+e)/W(y), where k runs from 0 to r, i=b-k, j=b-r+k.
    # For F(x)=log(2(1-e*x)/(2-e*x)), this log ratio is
    # 2(F(m+y)-F(m-y-e)). Compare with an antiderivative on the lattice.
    F=-sum((1-sp.Rational(1,2**k))*e**k*x**k/k for k in range(1,5))
    L1=3*m*(s*s-y*y)/2
    L2=(3-7*m*m)*(y*y-s*s)/4-sp.Rational(7,24)*(y**4-s**4)
    logW=s*s-y*y+e*L1+e**2*L2
    rem=sp.expand(logW.subs(y,y+e)-logW-2*(F.subs(x,m+y)-F.subs(x,m-y-e)))
    for i in range(4): ident(rem.coeff(e,i),0,"log weight "+str(i))
    def integrate(z):
        pol=sp.Poly(sp.expand(z).subs(y**2,V),V)
        require(y not in pol.as_expr().free_symbols,"even in y")
        M=[H]
        for k in range(1,pol.degree()+1):
            M.append(((2*k-1)*M[-1]-s**(2*k-2))/2)
        return sum(pol.nth(k)*M[k] for k in range(len(M)))
    f=(1+H)/2-m*m
    ident(integrate(g0),f,"leading profile")
    e1=g1+L1*g0
    p0=integrate(e1)+(g0.subs(y,s)-f)/(2*s)
    p=H*(3*m*s**2/4-3*m/8-1/(4*s))-3*m**3/2+m*m*s-m*s*s+11*m/8-s/2+1/(4*s)
    ident(p0,p,"first-order profile")
    e2=g2+L1*g1+(L2+L1**2/2)*g0
    deriv=(sp.diff(g0,y)-2*y*g0).subs(y,s)
    q=sp.factor(integrate(e2)+(e1.subs(y,s)-p)/(2*s)+deriv/(12*s))
    ident(p,values.profile_1(s,m,H),"P code")
    ident(q,values.profile_2(s,m,H),"Q code")
    pa,ps,K=values.derivatives(s,m,H)
    hp=(2*s-1/s)*H+1/s
    def delta(f):
        return sp.diff(f,m)+sp.diff(f,s)+hp*sp.diff(f,H)
    ident(sp.diff(p,m),pa,"P argument derivative")
    ident(delta(p),ps,"P spatial derivative")
    ident(delta(delta(f))/2,K,"curvature")
    print("PASS: executable formulas for P, Q, both derivatives and curvature.")
    print("PASS: pair coefficients through order six, log-ratios through order three.")
    print("PASS: moment reduction, leading and first correction profiles.")
    print("Second-order profile Q(s,m,H) =",q)
    return q


if __name__=="__main__":
    far_zone()
    local_zone()
