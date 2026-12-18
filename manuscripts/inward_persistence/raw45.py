"""An audit at c=45 from the unscaled integer binomial coefficients alone.

No import from the theorem or its numerical certificates. In the convolution,
i = b - t - j and i' = b + t - (r-j) for the two rows indexed by -t,t.
This checks the two signs at b = 59180. The theorem is used separately to
conclude that only these coefficients need checking and T(45) = 59181.
"""
from math import comb
from hashlib import sha256

def check(ok, detail):
    if not ok:
        raise ArithmeticError(detail)

def top_down(n,b,count):
    """Return C(n+b-j,b-j)^2 exactly, in decreasing order of degree."""
    a=comb(n+b,b)
    out=[]
    for j in range(count):
        out.append(a*a)
        a,rem=divmod(a*(b-j),n+b-j)
        check(rem==0,('ratio',j))
    check(a==comb(n+b-count,b-count),'direct check at lower end')
    return out

def fingerprint(value):
    # SHA256 is taken over one ASCII sign and the unsigned magnitude in the
    # shortest possible big-endian byte string. No giant strings are parsed.
    mag=abs(value)
    sign='-' if value<0 else '+'
    bits=mag.bit_length()
    digits=1+(bits-1)*30103//100000
    while mag>=10**digits: digits+=1
    while mag<10**(digits-1): digits-=1
    check(digits>=18 and 10**(digits-1)<=mag<10**digits,'digits')
    lead=mag//10**(digits-18)
    tail=mag%10**18
    digest=sha256(sign.encode('ascii')+mag.to_bytes((bits+7)//8,'big')).hexdigest()
    return f'{sign} digits={digits} first18={lead} last18={tail:018d} SHA256={digest}'

def direct():
    b=59180
    n=b+45
    a,m,z=[top_down(n+t,b+t,594) for t in (-1,0,1)]
    for r,sg in [(592,-1),(593,1)]:
        shifted=sum(a[j]*z[r-j] for j in range(r+1))
        middle=2*sum(m[j]*m[r-j] for j in range((r+1)//2))
        if r%2==0: middle+=m[r//2]**2
        diff=shifted-middle
        check(sg*diff>0,(r,sg))
        print(f'c=45 b={b} d={2*b-r} r={r} sign='+fingerprint(diff),flush=True)
    print('PASS  Both unscaled convolution signs at c=45.')

if __name__=='__main__':
    direct()
