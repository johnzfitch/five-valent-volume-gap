"""Exact finite part of the chirality theorem. Run with python -I -B shells.py.

Inputs a,b are DOUBLED spins, m=C-B is a physical difference.  The other
two spins and the magnetic weight have no imposed cutoff.  Arithmetic is
rational throughout.  python-flint is optional and much faster.
"""
from collections import Counter
from math import comb, lcm
from sys import argv

try:
    from flint import fmpq as Q
except ImportError:
    from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("The certificate needs assertions enabled.")


def monic(weights, degree):
    """Values on the doubled grid, squared norms and monic Jacobi links."""
    n = len(weights) - 1
    assert degree <= n and all(w > 0 for w in weights)
    polys = [[Q(1)] * (n + 1)]
    norms = [Q(sum(weights))]
    links = [Q(0)]
    for j in range(degree):
        p = [t*x for t, x in zip(range(-n, n+1, 2), polys[j])]
        if j:
            p = [x-links[j]*y for x, y in zip(p, polys[j-1])]
        polys.append(p)
        norms.append(sum(w*x*x for w, x in zip(weights, p)))
        assert norms[-1] > 0
        links.append(norms[-1] / norms[-2])
    return polys, norms, links


def candidate(r, diag, norm, h0, u, v, y_polys, y_weights):
    """Triangular recurrence in the reciprocal monic norm basis.

    Only the node equalities and the energy test below certify its output.
    """
    coeff = []
    for j in range(r % 2, r+1, 2):
        tails = [sum(coeff[i:]) for i in range(len(coeff)+1)]
        t = sum(x*y*w for x, y, w in zip(diag, y_polys[j], y_weights)) / norm
        coeff = [h0*t - v[j]*tails[0]] + [
            u[i]*tails[i-1] - v[j-i]*tails[i] for i in range(1, len(tails))]
    return coeff


def check_lift(a, b, m, x_weights):
    """Verify diagonal interpolation and the Q-energy upper bound on every shell."""
    start = (b-a)//2
    y_weights = [comb(a, j) for j in range(a+1)]
    diag_weights = [x_weights[start+j]*w for j, w in enumerate(y_weights)]
    P, h, u = monic(x_weights, a//2)
    Y, g, v = monic(y_weights, a)
    D, d, _ = monic(diag_weights, a)
    delta = m*(b+m+1)
    for r in range(a+1):
        z = candidate(r, D[r], d[r], h[0], u, v, Y, y_weights)
        # Actual multipliers of monic products for the monic diagonal.
        coeff = [t*d[r]/(h[i]*g[r-i]) for i, t in enumerate(z)]
        assert sum(coeff) == 1
        for j in range(a+1):
            assert D[r][j] == sum(t*P[i][j+start]*Y[r-i][j]
                                  for i, t in enumerate(coeff))
        cost = sum((m+i)*(m+i+1)*c*c*h[i]*g[r-i]
                   for i, c in enumerate(coeff)) / d[r]
        assert cost**4 <= delta**5 * m**2
        yield cost**4/(delta**5 * m**2)


def first_row(a, b, m, weights):
    """Check (R+1/4)/(2m+1) < 16/25 by clearing the denominators."""
    d = lcm(*range(1, b+1))**2
    inv = [0] + [d//(j*j) for j in range(1, b+1)]
    for k in range((b-a)//2, (b+a)//2 + 1):
        s = sum(t*inv[abs(i-k)] for i, t in enumerate(weights))
        if 25*(s + d*weights[k]) >= 64*(2*m+1)*d*weights[k]:
            return False
    return True


def check(maximum=40):
    count = Counter()
    high = Q(0)
    witness = None
    for a in range(1, maximum+1):
        # Remaining triples have A^2>B, C<3B, m>=3.
        for b in range(a+2, (a*a+1)//2, 2):
            x = list(range(-b, b+1, 2))
            weights = [1]*(b+1)
            center = 1
            for m in range(1, b):
                c = b + 2*m
                center *= c*c
                weights = [t*(c*c-i*i) for t, i in zip(weights, x)]
                if m < 3:
                    continue
                count["triples"] += 1
                gap = c*(c+2) - 2*a*(a+2) - 2*b*(b+2)
                if gap * (5*(b-a)-2) >= 4*c*c:
                    count["second moment"] += 1
                elif 2*center <= 3*m*weights[(b-a)//2]:
                    count["weight ratio"] += 1
                elif first_row(a, b, m, weights):
                    count["first row"] += 1
                else:
                    count["shell triples"] += 1
                    for r, value in enumerate(check_lift(a, b, m, weights)):
                        count["shells"] += 1
                        count["node identities"] += a+1
                        if value > high:
                            high = value
                            witness = (a, b, c, r)
        if a % 5 == 0:
            print("through doubled smallest spin", a, dict(sorted(count.items())), flush=True)
    assert count["triples"] == sum(count[k] for k in
        ("second moment", "weight ratio", "first row", "shell triples"))
    print("Exact checks passed through doubled smallest spin", maximum)
    print(dict(sorted(count.items())))
    if witness:
        k = 0
        while Q(k+1, 1000)**4 <= high:
            k += 1
        print("Largest normalized shell cost in [%d/1000, %d/1000)" % (k, k+1))
        print("First maximizing doubled triple and degree", witness)


if __name__ == "__main__":
    check(int(argv[1]) if len(argv)>1 else 40)

