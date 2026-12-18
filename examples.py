"""Small exact examples. No network, external packages, or imported proof code."""
from fractions import Fraction
from math import comb


def multiply(xs, ys):
    result = [0] * (len(xs) + len(ys) - 1)
    for i, x in enumerate(xs):
        for j, y in enumerate(ys):
            result[i + j] += x * y
    return result


def difference(b, m, *, shift=0, ordinary=False):
    def row(t):
        return [comb(t if ordinary else t + shift + k, k) ** m for k in range(t + 1)]
    a, mid, c = map(row, [b - 1, b, b + 1])
    return [x - y for x, y in zip(multiply(a, c), multiply(mid, mid), strict=True)]


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def examples():
    # Published examples of Qiping Zhou and Shivam Patel. See formal/AUDIT.md.
    for m, n, want in [(5, 7, -499140), (4, 23, -2999950)]:
        got = difference(n, m)[2]
        require(got == want, (m, n, got))
        print(f"Rising binomial  m={m}, n={n}, [q^2]={got}")
    for m, n in [(4, 23), (5, 7), (6, 5), (7, 4), (8, 4), (9, 4), (10, 4), (11, 3)]:
        require(all(min(difference(t, m)[1:]) > 0 for t in range(1, n)), (m, "pre-boundary"))
        require(difference(n, m)[2] < 0, (m, "first failure"))
    print("Rising binomial  first failure rows for m=4..11: 23, 7, 5, 4, 4, 4, 4, 3")
    for n, want in [(8, -84), (9, 324)]:
        got = difference(n, 3, ordinary=True)[2]
        require(got == want, ("Franel", n, got))
        print(f"Ordinary cube    n={n}, [q^2]={got}")
    before = difference(24, 2, shift=1)
    after = difference(25, 2, shift=1)
    x, y, z = before[37:40]
    require([i for i, v in enumerate(before) if v < 0] == [38], "negative list")
    require(x > 0 and z > 0 and y * y < 4 * x * z, "discriminant")
    require(min(after[1:]) > 0, "adjacent row")
    print("Inward shift     c=1, b=24 has one negative at degree 38, yet D(q)>0 for q>0.")
    print("Inward shift     c=1, b=25 has only positive nonconstant support coefficients.")
    # Bracket the two roots. Existence by sign change, uniqueness is in switch-note.tex.
    tests = [("winner switch", lambda q: q**6 - 3*q**4 + 1, 16968751402421),
             ("pair crossing", lambda q: 3*q**6 - 27*q**4 - 3*q**2 + 19, 30055093692001)]
    for label, poly, start in tests:
        den = 10**13
        lo, hi = Fraction(start, den), Fraction(start + 1, den)
        require(poly(lo) < 0 < poly(hi), label)
        print(f"Doubled triangle {label} between {start}/{den} and {start+1}/{den}")
    print("PASS  Finite examples only. See README.md for general statements and proofs.")


if __name__ == "__main__":
    examples()
