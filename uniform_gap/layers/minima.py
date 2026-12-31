"""Integer Gram solves for the three degree cutoffs. Inputs are physical spins."""
from math import comb, gcd, lcm
from pathlib import Path
import sys

from flint import fmpz_mat, fmpq_mat, fmpq as Q

sys.path.insert(0, str(Path(__file__).resolve().parent))
from profiles import monic, ratios, transfer

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")


def primitive(v):
    denominator = lcm(*(int(x.denominator) for x in v))
    a = [int(x*denominator) for x in v]
    d = gcd(*a)
    return [x//d for x in a], Q(denominator, d)


def solve(B, m=1):
    A = r = B-1
    a, b = 2*A, 2*B
    z = [comb(a, j) for j in range(a+1)]
    w = [1]*(b+1)
    for k in range(1, m+1):
        w = [u*((b+2*k)**2-x*x) for x, u in zip(range(-b, b+1, 2), w)]
    P, h, _ = monic(w, r)
    Y, v, _ = monic(z, r)
    F, d, _ = monic([x*y for x, y in zip(w[1:-1], z)], r)
    tr = transfer(r, ratios(a, b, m))
    assert all(sum(tr[i]*P[i][j+1]*Y[r-i][j] for i in range(r+1)) == F[r][j]
               for j in range(a+1))
    charge = [(i+m)*(i+m+1) for i in range(r+1)]
    e = sum(t*t*h[i]*charge[i]*v[r-i] for i, t in enumerate(tr))/d[r]/(b+1)

    # Primitive integer rows. The change of scale cancels in each projection.
    def rows(polys, norms):
        result = []
        for p, norm in zip(polys, norms):
            x, s = primitive(p)
            q = norm*s*s
            assert q.denominator == 1
            result.append((x, int(q)))
        return result

    P, Y = rows(P, h), rows(Y, v)
    f, scale = primitive(F[r])
    norm = d[r]*scale*scale
    # Same parity through degree r. These values determine the polynomial.
    nodes = list(range(a-r//2, a+1))
    f = fmpz_mat([[f[t]] for t in nodes])
    minima = []
    for L in [1, 2, r//2+1]:
        pairs = [(i, t-i) for t in range(r, r-2*L, -2) for i in range(t+1)]
        costs = [charge[i]*P[i][1]*Y[j][1] for i, j in pairs]
        common = lcm(*costs)
        X = fmpz_mat([[P[i][0][t+1]*Y[j][0][t] for i, j in pairs] for t in nodes])
        adj = fmpz_mat([[X[t,k]*(common//q) for t in range(len(nodes))]
                        for k, q in enumerate(costs)])
        gram = X*adj
        u = fmpq_mat(gram).solve(fmpq_mat(f))
        lam, scale_u = primitive(list(u.entries()))
        lam = fmpz_mat([[x] for x in lam])
        # The primal solution is adj*lam/scale_u. The dual is common*lam/scale_u.
        assert scale_u.denominator == 1
        scale_int = int(scale_u)
        c = adj*lam
        assert X*c == f*scale_int
        dual = X.transpose()*lam
        assert all(c[k,0]*q == common*dual[k,0] for k,q in enumerate(costs))
        val = sum(c[k,0]**2*q for k, q in enumerate(costs))
        assert val == (f.transpose()*lam)[0,0]*common*scale_int
        minima.append(Q(val,scale_int**2)/norm/(b+1))
    assert e >= minima[0] >= minima[1] >= minima[2] >= Q(m*(b+m+1), b+1)
    out = [int(x*10**8) for x in [e]+minima]
    assert all(t <= 10**8*x < t+1 for t,x in zip(out,[e]+minima))
    print(B, m, r, *out, flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--large"]:
        solve(321)
        raise SystemExit
    if sys.argv[1:]:
        raise SystemExit("Usage: python minima.py [--large]")
    print("A = B-1. Last four columns in hundred-millionths rounded down.")
    print("B m r transfer first first-two all")
    for b in [11,21,41,81,161]:
        solve(b)
    for gap in [2,3]:
        solve(41, gap)
    print("PASS. Primal feasibility, stationarity and exact objective equality.")
