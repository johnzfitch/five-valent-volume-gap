"""Theorem 1.3 of "An Infinite Family of Extra States": all exceptions with c = a+2, J = b-d and b >= a+3/2 for given odd g. Integers only.

S(u, v) = E (UV-PQ)^g with the shapes u, v, 3, v+g+3 is strictly increasing in u. So for each v there is at most one u with S = 0.
For v >= v_g we show S(4, v) > 0 > S(3, v), so there is no integral zero. For smaller v = 1/2, 1, ... the program looks for the zero u."""
import sys
from math import comb
if not __debug__: raise RuntimeError("Enable assertions.")
def rising(x, k, step):            # x(x+step)...: 2^k times the rising factorial if x is doubled and step = 2
    v = 1
    for i in range(k): v *= x+step*i
    return v
def S(g, u, w):                    # 2^g E(...)^g for the shapes u, v = w/2, 3, v+g+3
    a = [1]; b = [1]; c = [1]; e = [1]
    for i in range(g): a.append(a[-1]*(u+i)); b.append(b[-1]*(w+2*i)); c.append(c[-1]*(3+i)); e.append(e[-1]*(w+2*g+6+2*i))
    return sum((-1)**i*comb(g, i)*a[g-i]*b[g-i]*c[i]*e[i] for i in range(g+1))
def shifted(g, w0):                # the coefficients of S(4, v) in t, where w = w0+t
    values = [S(g, 4, w0+t) for t in range(g+1)]; diff = []
    while values: diff.append(values[0]); values = [y-x for x, y in zip(values, values[1:])]
    return diff                    # Newton's form: S = sum diff[k] binomial(t, k); all nonnegative means S >= diff[0] for t = 0, 1, 2, ...
def zeros(g):
    w0 = 1
    while True:
        D = shifted(g, w0)
        if D[0] > 0 and min(D) >= 0: break
        w0 = w0+max(1, w0//8)
    found = []
    for w in range(1, w0):
        lo, hi = 3, 4
        assert S(g, 3, w) < 0
        while S(g, hi, w) < 0: lo, hi = hi, 2*hi
        while hi-lo > 1:           # S(lo) < 0 <= S(hi)
            m = (lo+hi)//2
            if S(g, m, w) < 0: lo = m
            else: hi = m
        if S(g, hi, w) == 0: found.append((hi, w))
    return w0, found
if __name__ == "__main__":
    top = int(sys.argv[1]) if len(sys.argv) > 1 else 41
    for g in range(1, top+1, 2):
        w0, f = zeros(g)
        print("g = %d: nothing for v >= %s/2; exceptions (2d, 2v):" % (g, w0), f, flush=True)
        assert (g+6, 6) in f and (len(f) == 1 or g == 1)
    print("For odd g with 3 <= g <= %d there is exactly one exception." % top)
