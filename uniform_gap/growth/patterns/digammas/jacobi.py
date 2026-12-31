"""Exact check of two integrals of Jacobi polynomials, with rational numbers only.

Standard library. For nu, mu = 0..4 and all pairs j < n <= 9 the polynomials are
integrated term by term against log x and against x^(-q), q = (1+nu)/2, with the
weight x^nu (1-x)^mu, and compared with the closed forms of the paper.
Written by a session of OpenAI's Codex.
"""
from fractions import Fraction as F
from itertools import product
from math import comb, factorial


def polynomial(n, v, m):
    return [(-1)**k*sum(comb(n+v, n-j)*comb(n+m, j)*comb(n-j, k-j)
                        for j in range(k+1)) for k in range(n+1)]


def beta(a, b):
    r = F(1, a)
    for k in range(1, b):
        r *= k/(a+k)
    return r


def check(v, m, n, j):
    p, b = polynomial(n, v, m), polynomial(j, v, m)
    moment = sum(-F(x*y*comb(m, t)*(-1)**t, (v+i+k+t+1)**2)
                 for i, x in enumerate(p) for k, y in enumerate(b) for t in range(m+1))
    assert moment == -F(factorial(j+v)*factorial(n+m),
                        factorial(j)*factorial(n+m+v)*(n-j)*(n+j+v+m+1))
    q = F(1+v, 2)
    power = sum(x*beta(1+v-q+i, m+1) for i, x in enumerate(p))
    target = beta(1+v-q, n+m+1)
    for i in range(n):
        target *= (q+i)/(i+1)
    assert power == target


if __name__ == "__main__":
    n = 0
    for v, m, i in product(range(5), range(5), range(1, 10)):
        for j in range(i):
            check(v, m, i, j)
            n += 1
    print("Both integrals agree exactly in %d cases." % n)
