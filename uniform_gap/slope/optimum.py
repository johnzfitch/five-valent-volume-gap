"""Exact finite comparisons for Section 9. No asymptotic relies on these.

At the maximizing degree of the transfer for each row of profiles.txt,
minimize once on the exact degree and once allowing lower degrees too.
All weights use doubled coordinates as in profiles.py. A dual vector
produces the primal coefficients. Verify all nodes and both objectives.
"""
from math import comb
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from profiles import ratios, transfer, bracket, monic, Q
from flint import fmpq_mat


def solve(a, r, m=3):
    b = a+2
    assert 0 <= r <= a
    w = [1]*(b+1)
    for k in range(1, m+1):
        w = [q*((b+2*k)**2-x*x) for x, q in zip(range(-b,b+1,2), w)]
    z = [comb(a,j) for j in range(a+1)]
    P, h, _ = monic(w, b)
    Y, g, _ = monic(z, r)
    F, d, _ = monic([q*w[j+1] for j,q in enumerate(z)], r)
    delta = m*(b+m+1)
    charge = [h[i]*(m+i)*(m+i+1) for i in range(b+1)]

    # The unrestricted optimum uses every horizontal degree and
    # arbitrary functions on the smaller grid. Check its Green diagonal.
    for j in range(a+1):
        assert delta*w[j+1]*sum(p[j+1]**2/q for p,q in zip(P,charge)) == 1

    # Variables multiply P_i Y_j in monic normalization. Use the last
    # floor(r/2)+1 nonnegative nodes to solve the dual system.
    sites = list(range(a-r//2,a+1))
    f = fmpq_mat([[F[r][j]] for j in sites])

    def optimal(degrees):
        pairs = [(i,t-i) for t in degrees for i in range(t+1)]
        W = [charge[i]*g[j] for i,j in pairs]
        X = fmpq_mat([[P[i][v+1]*Y[j][v] for i,j in pairs] for v in sites])
        adj = fmpq_mat([[X[t,k]/q for t in range(len(sites))]
                        for k,q in enumerate(W)])
        lam = (X*adj).solve(f)
        c = adj*lam
        # Stationarity, feasibility and matching primal/dual values.
        assert fmpq_mat([[q*c[k,0]] for k,q in enumerate(W)]) == X.transpose()*lam
        for v in range(a+1):
            assert sum(c[k,0]*P[i][v+1]*Y[j][v]
                       for k,(i,j) in enumerate(pairs)) == F[r][v]
        val = sum(q*c[k,0]**2 for k,q in enumerate(W))
        assert val == (f.transpose()*lam)[0,0]
        return val/d[r]

    coeff = transfer(r,ratios(a,b,m))
    via_transfer = sum(q*q*charge[i]*g[r-i] for i,q in enumerate(coeff))/d[r]
    exact_degree = optimal([r])
    cutoff = optimal(range(r,-1,-2))
    assert delta <= cutoff <= exact_degree <= via_transfer
    costs = [via_transfer,exact_degree,cutoff,Q(delta)]
    fractions = [bracket(v**4/(m*m*delta**5))[0] for v in costs]
    per_site = [int(v*1000000/(b+1)) for v in costs]
    assert all(n <= v*1000000/(b+1) < n+1 for n,v in zip(per_site,costs))
    print(a,r,fractions,per_site,flush=True)


if __name__ == "__main__":
    print("a=2A, r, fractions of allowance, costs divided by 2B+1")
    print("Millionths rounded down. Columns in both lists are transfer,"
          " exact degree, cutoff, unrestricted.")
    for point in [(41,20),(56,28),(72,37),(90,46),(110,56)]:
        solve(*point)
    print("PASS. All nodes, stationarity, dual values, Green diagonals.")
