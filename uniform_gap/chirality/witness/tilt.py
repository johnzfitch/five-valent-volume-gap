"""Exact tilted spinor extension test. Arguments a,b,c are DOUBLED spins."""
from functools import cache
from math import comb, factorial as fac, gcd


@cache
def poly(n, s, x):
    """[t^x] (1-t)^s (1+t)^(n-s)."""
    return sum((-1)**t * comb(s, t) * comb(n-s, x-t)
               for t in range(max(0, x-n+s), min(x, s)+1))


def entries(a, b, c, r, h, tilt=None):
    """Gram for a single h line, degrees 0 through r. Scale independent of h."""
    assert 0 < a < b < c and (b-a)%2 == (c-b)%2 == 0 and 0 <= r <= a
    num, den = tilt if tilt is not None else (c-b, c)
    g = gcd(num, den)
    num, den = num//g, den//g
    terms = [[(-num)**p * den**(k-p) * comb(k, p) for p in range(k+1)]
             for k in range(r+1)]
    m = (a+b)//2 + h
    Q = [[0]*(r+1) for _ in range(r+1)]
    for i in range(max(0, m-a), min(m, b)+1):
        j = m-i
        u = i + (c-b)//2
        w = fac(u)*fac(c-u)*fac(i)*fac(b-i)*fac(j)*fac(a-j)
        tx = [poly(b, k, i) for k in range(r+1)]
        ty = [poly(a, k, j) for k in range(r+1)]
        t = [sum(coeff * tx[p] * ty[k-p] for p, coeff in enumerate(row))
             for k, row in enumerate(terms)]
        for k, tk in enumerate(t):
            wt = w*tk
            for l in range(k+1):
                Q[k][l] += wt*t[l]
    return [[Q[max(k,l)][min(k,l)] for l in range(r+1)] for k in range(r+1)]


def first_nonpositive(Z):
    """Index of first nonpositive LDL pivot, or None. Positive rescales only."""
    while Z:
        g = gcd(*(v for row in Z for v in row))
        if Z[0][0] <= 0:
            return len(Z)
        if g > 1:
            Z = [[x//g for x in row] for row in Z]
        a = Z[0][0]
        Z = [[a*x - row[0]*y for x, y in zip(row[1:], Z[0][1:])] for row in Z[1:]]
    return None


def test(a, b, c, r=None, shifts=None, tilt=None):
    """Strict pair-average contraction on both parities. Returns first failure."""
    if r is None:
        r = a
    X = entries(a, b, c, r, 0, tilt)
    if shifts is None:
        shifts = range(1, (a+b)//2+1)
    for h in shifts:
        Y = entries(a, b, c, r, h, tilt)
        for parity in (0, 1):
            ix = range(parity, r+1, 2)
            Z = [[X[i][j]-Y[i][j] for i in ix] for j in ix]
            fail = first_nonpositive(Z)
            if fail is not None:
                return (h, ix[-fail])
    return 'pass'


if __name__ == '__main__':
    for a in range(2, 21, 2):
        print(a, [test(a,a+2,a+2+2*m) for m in range(1,7)])
