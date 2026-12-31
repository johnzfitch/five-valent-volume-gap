"""Exact check of the links of Q in the paper, with rational numbers only.

Standard library. For every admissible list of five spins 1/2,...,5/2 the matrices
of 4T and Q are written down from the link formulas. Both are made rational by one
common diagonal similarity, and their commutator is zero exactly.
Written by a session of OpenAI's Codex.
"""
from fractions import Fraction as F
from itertools import product
from math import isqrt


def root(a):
    v = F(isqrt(a.numerator), isqrt(a.denominator))
    assert a == v*v
    return v


def cas(a):
    return a*(a+1)


def check(inp):
    J, s, t, v, w = [F(i, 2) for i in inp]
    a, b, m, n = s+t+1, v+w+1, abs(s-t), abs(v-w)
    grid = [(m+i, n+j) for i in range(int(a-m)) for j in range(int(b-n))
            if abs(m+i-n-j) <= J <= m+i+n+j]
    dim = len(grid)
    if dim < 2:
        return 0
    ids = {p: i for i, p in enumerate(grid)}

    def U(u):
        return cas(u)-cas(J)

    def D(d):
        return cas(J)-d*(d-1)

    def x(l, a, m):
        return (a*a-l*l)*(l*l-m*m)/(4*l*l-1) if l > m else F(0)
    K, Q, diag, edges = [], [], [], [[] for _ in grid]   # squares of the absolute links
    for i, (l, c) in enumerate(grid):
        u, d = l+c, l-c
        X, Y = x(l, a, m), x(c, b, n)
        diag.append((cas(l)-cas(s)-cas(t))*(cas(c)-cas(v)-cas(w))/4)
        if (l-1, c) in ids:
            K.append((ids[l-1, c], i, X*U(u)*D(d)))
        if (l, c-1) in ids:
            K.append((ids[l, c-1], i, Y*U(u)*D(-d)))
        if (l-1, c-1) in ids:
            Q.append((ids[l-1, c-1], i, X*Y*U(u)*U(u-1)/64))
        if (l-1, c+1) in ids:
            Q.append((ids[l-1, c+1], i, X*x(c+1, b, n)*D(d)*D(d-1)/64))
    for i, j, h in K+Q:
        assert h > 0
        edges[i].append((j, h))
        edges[j].append((i, h))
    scale = {}
    for i in range(dim):
        if i in scale:
            continue
        scale[i], queue = F(1), [i]
        while queue:
            u = queue.pop()
            for j, h in edges[u]:
                if j not in scale:
                    scale[j] = scale[u]*h
                    queue.append(j)

    def make(links, sign):
        A = [{} for _ in grid]
        for i, j, h in links:
            A[i][j] = root(h*scale[j]/scale[i])
            A[j][i] = sign*root(h*scale[i]/scale[j])
        return A

    def mul(A, B):
        C = {}
        for i, row in enumerate(A):
            for j, y in row.items():
                for k, z in B[j].items():
                    C[i, k] = C.get((i, k), 0)+y*z
        return {ij: x for ij, x in C.items() if x}
    R, H = make(K, -1), make(Q, 1)
    for i, y in enumerate(diag):
        H[i][i] = y
    assert mul(R, H) == mul(H, R), inp
    return dim


if __name__ == "__main__":
    dims = [check(case) for case in product(range(1, 6), repeat=5) if sum(case) % 2 == 0]
    print("[4T,Q] = 0 exactly on %d grids with at least two sites; the largest has %d sites." % (
        sum(d > 0 for d in dims), max(dims)))
