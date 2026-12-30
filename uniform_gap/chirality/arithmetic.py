"""Exact tests of the two appendices. All labels are doubled.

The finite rank test at complex H uses gcds of maximal minors.  No root
sampling is needed.  Run from this directory with python -B arithmetic.py.
"""
from collections import Counter
from itertools import combinations_with_replacement
from random import Random
from flint import fmpz_mat, fmpq_poly
from magnetic import magnetic, basis

z = fmpq_poly([0, 1])    # z = 2 H
rng = Random(289)


def pairing(ns):
    a, b, c = ns
    if (b-c) % 2:
        if (a-b) % 2 == 0:
            a, b, c = c, a, b
        else:
            a, b, c = b, a, c
    return a, b, c


def interpolate(U, E, r):
    # Newton forward differences. Check at one extra argument.
    values = [(U*k+E).det() for k in range(r+1)]
    p = fmpq_poly([])
    term = fmpq_poly([1])
    for i in range(r+1):
        p += term*values[0]
        values = [v-u for u, v in zip(values, values[1:])]
        term = term*(z-i)/(i+1)
    assert p(-1) == (E-U).det()
    return p


def maximal_minors(U, E, r, total):
    # A common rank defect forces a root of all of these minors.
    # Random integral row/column combinations only find witnesses.
    # Exactness comes from the final constant gcd.
    n = U.nrows()
    divisor = fmpq_poly([])
    for step in range(12):
        L = fmpz_mat([[rng.randint(-5, 5) for _ in range(n)] for _ in range(r)])
        R = fmpz_mat([[rng.randint(-5, 5) for _ in range(r)] for _ in range(n)])
        p = interpolate(L*U*R, L*E*R, r)
        if p == 0:
            continue
        divisor = divisor.gcd(p)
        for i in range(-total, total+1, 2):
            while divisor(i) == 0:
                divisor = divisor // (z-i)
        if divisor.degree() == 0:
            return
    raise AssertionError("nonconstant remaining divisor")


def run():
    count = Counter()
    for ns in combinations_with_replacement(range(1, 13), 3):
        a, b, c = pairing(ns)
        total = a+b+c
        for t in range(-total, total+1, 2):
            U, K, L = magnetic((b, c, a), t)
            E = K-L*U+U*L  # 4i N
            n, r = U.nrows(), U.rank()
            square = (a-b) % 2 == 1 and c >= a+b+abs(t)
            assert (r == n) == square
            count["invertibility comparisons"] += 1
            if square:
                # Positive doubled H values, retaining multiplicities.
                p, h = (a, b) if a % 2 == 0 else (b, a)
                mult = Counter(c-a-b+2+2*i+4*j for i in range(p+1)
                               for j in range((h+1)//2))
                assert sum(mult.values())*2 == n
                for root, multiplicity in mult.items():
                    for sign in (1, -1):
                        assert (U*(sign*root)+E).rank() == n-multiplicity
                        count["eigenspace dimensions"] += 1
                count["invertible pencils"] += 1
            if max(ns) <= 4 and r > 0:
                # Check every higher minor vanishes by the degree bound.
                assert all((U*i+E).rank() <= r for i in range(r+2))
                maximal_minors(U, E, r, total)
                count["polynomial rank tests"] += 1
            if r == 0:
                assert E.rank() == 0
    ns = (2, 2, 1)
    U, K, L = magnetic(ns, 1)
    M = U*5+K-L*U+U*L
    states = list(basis(ns, 1))
    indices = [(0,2,0), (1,1,0), (2,0,0), (0,1,1), (1,0,1)]
    order = [states.index(tuple(j-i for j, i in zip(ns, v))) for v in indices]
    expect = [[-2,-3,0,2,0], [12,4,-4,4,4], [0,5,6,0,2],
              [-10,-3,0,-8,-6], [0,-3,-2,2,0]]
    assert [[M[i,j] for j in order] for i in order] == [
        [2*x for x in row] for row in expect]
    assert M.rank() == 3 and U.rank() == 4
    print("Exact pencil tests passed.")
    for key in sorted(count):
        print(key, count[key])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()

