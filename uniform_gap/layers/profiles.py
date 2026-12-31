"""Exact comparison at the five suggested scales. These are controls only.

All nodes and spin labels are doubled here, except for the physical gap m.
Use rational monic coefficients instead of square roots throughout. At every
degree the check of the diagonal identity is independent of both solvers.
"""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from shells import Q, monic, candidate


def ratios(a, b, m):
    # a and b denote twice the first two spins, not the transfer ratios.
    # The product law on the diagonal is constant. Compute vertical ratios
    # in reverse order by the one-variable monic norm identity.
    links = [Q(j*(a+1-j)) for j in range(a+2)]
    rows = []
    for k in range(m, 0, -1):
        s2 = b+2*k
        y = [Q(1)]
        for j in range(1, a+2):
            y.append(1-links[j]/(s2*s2*y[-1]))
        x = [1-Q(i*(b+1-i), s2*(2*i+2*k-1)) for i in range(a+2)]
        assert all(0 < t <= 1 for t in x+y)
        rows.append((x, y))
        links = [Q(0)]+[links[j]*y[j+1]/y[j-1] for j in range(1, a+1)]+[Q(0)]
    return rows[::-1]


def transfer(r, rows, wrong=False):
    # Divide the two auxiliary relations by the square roots of the
    # monic product norms. If i+j=r, use z_i in units sqrt(h_i*g_j*y_j/x_i).
    o = [Q(1)]+[Q(0)]*r
    for x, y in rows:
        z = [o[0]]
        for i in range(1, r+1):
            z.append(o[i]+(1-y[r-i+1])*z[i-1]/x[i-1])
        z.append(Q(0))
        o = [y[r-i]*z[i]/x[i]-(1-x[i+1])*z[i+1]/x[i+1] for i in range(r+1)]
    if wrong:
        o[0] += 1
        o[1] -= 1
    return o


def bracket(q):
    lo, hi = 0, 1000000
    assert 0 <= q < 1
    while hi-lo > 1:
        k = (lo+hi)//2
        if Q(k, 1000000)**4 <= q:
            lo = k
        else:
            hi = k
    return lo, hi


def compare(a, m=3):
    b = a+2
    xweights = [1]*(b+1)
    for k in range(1, m+1):
        xweights = [w*((b+2*k)**2-x*x)
                    for x, w in zip(range(-b,b+1,2), xweights)]
    yweights = [comb(a,i) for i in range(a+1)]
    diag = [w*xweights[i+1] for i,w in enumerate(yweights)]
    P, h, u = monic(xweights, a)
    Y, g, v = monic(yweights, a)
    F, d, _ = monic(diag, a)
    rows = ratios(a,b,m)
    delta = m*(b+m+1)
    maxima = [(Q(0),0),(Q(0),0)]
    for r in range(a+1):
        def diagonal(t):
            return all(F[r][j] == sum(c*P[i][j+1]*Y[r-i][j] for i,c in enumerate(t))
                       for j in range(a+1))
        if r == 2:
            bad = transfer(r, rows, wrong=True)
            assert sum(bad) == 1 and not diagonal(bad)
        z = candidate(r, F[r], d[r], h[0], u, v, Y, yweights)
        half = [c*d[r]/(h[i]*g[r-i]) for i,c in enumerate(z)]
        for k, t in enumerate([half, transfer(r, rows)]):
            assert sum(t) == 1 and diagonal(t)
            cost = sum((m+i)*(m+i+1)*c*c*h[i]*g[r-i]
                       for i,c in enumerate(t))/d[r]
            value = cost**4/(m*m*delta**5)
            assert value < 1
            if value > maxima[k][0]:
                maxima[k] = value,r
    print(a,b,b+2*m,*[(r,bracket(q)) for q,r in maxima],flush=True)


if __name__ == "__main__":
    print("Doubled spins; (degree, enclosing millionths) for triangular and transfer maxima")
    for a in [41,56,72,90,110]:
        compare(a)
    print("PASS. Every degree, both maps, every node; five wrong monic lifts rejected.")
