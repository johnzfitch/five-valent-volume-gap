"""Theorem 1.1 and the table in Section 3.2 of "How the Levels Move When the Spins Change".
Two-sided counts of eigenvalues. Integers only, no floating point. All spins in the input are doubled."""
from math import isqrt
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions.")

def count(p, threshold, sign, bits=72, caps=None):
    """p = (a,b;c,d;j), a<=b, c<=d, doubled, pairs (a,b) and (c,d). Returns a one-sided count of the eigenvalues of 8T
    above the threshold, the number of sources after the first row (the rank), and the number of sites.
    sign=1: a lower bound for the count. sign=-1: an upper bound for the number of eigenvalues >= threshold.
    caps: optional largest labels of the two chains, doubled."""
    a, b, c, d, j = p
    assert a <= b and c <= d and sum(p) % 2 == 0 and sign in (-1, 1)
    scale = 1 << bits; R = F(threshold)*scale
    diagonal = -(((-sign)*R)//1)*sign+sign*5
    rows, sites, sources, first = [], {}, 0, 0
    def edge(s, u, v, r, z):
        num = ((u+v+2)**2-s*s)*(s*s-(v-u)**2)*r*(r+j+1)*z*(j+1-z); den = 4*(s*s-1)
        assert num > 0 and den > 0
        return isqrt((num*scale**2)//den)
    top_l, top_k = (a+b, c+d) if caps is None else caps
    for l in range(b-a, top_l+1, 2):
        for k in range(d-c, top_k+1, 2):
            r = (l+k-j)//2; z = (l-k+j)//2
            if r < 0 or z < 0 or z > j: continue
            if r % 2: sources += 1; first += int(l == b-a)
            i = len(rows); sites[l, k] = i; rows.append({i: diagonal})
            if (l-2, k) in sites: rows[sites[l-2, k]][i] = edge(l, a, b, r, z)
            if (l, k-2) in sites: rows[sites[l, k-2]][i] = edge(k, c, d, r, j-z)
    neg = 0
    for i, row in enumerate(rows):
        pivot = row.pop(i); assert pivot != 0
        neg += pivot < 0; cols = sorted(row)
        for h, u in enumerate(cols):
            other = rows[u]; t = row[u]
            other[u] += sign*(len(cols)-1-(sign*t*t//pivot))
            for v in cols[h+1:]: other[v] = other.get(v, 0)+((-t*row[v])//pivot)
    return neg, sources-first, len(rows)

def half(x): return str(x//2) if x % 2 == 0 else "%d/2" % x
if __name__ == "__main__":
    print("Theorem 1.1. Count at the larger spins: eigenvalues >= t, at most; rank. Count at the smaller spins: eigenvalues > t, at least; rank.")
    for p, t in (((36, 36, 47, 47, 70), '1637.6'), ((98, 126, 96, 128, 186), '5857'), ((90, 116, 88, 117, 175), '5307'),
                 ((130, 168, 128, 170, 242), '9200'), ((98, 124, 96, 125, 185), '5952')):
        n, r, size = count(p, t, -1); m, s, small = count(tuple(x-1 for x in p[:4])+p[4:], t, 1)
        assert n < r and m == s
        print(" ".join(half(x) for x in sorted(p[:4])), "J =", half(p[4]), " t =", t, " ", n, r, " ", m, s, "  sites", size, small, flush=True)
    print("Section 3.2. Pair sums plus one of the links, largest labels, interval for the least level, rank, sites.")
    for mx, my, u, v, t in ((36, 47, 35, 46, 1637), (37, 47, 35, 46, 1684), (36, 48, 35, 46, 1591), (37, 48, 35, 46, 1640), (37, 48, 35, 47, 1641),
                            (37, 48, 36, 46, 1632), (37, 48, 36, 47, 1637), (37, 47, 36, 46, 1679), (36, 48, 35, 47, 1595)):
        p = (mx-1, mx-1, my-1, my-1, 70); n, r, size = count(p, str(t), 1, caps=(2*u, 2*v)); m, s, _ = count(p, str(t+1), -1, caps=(2*u, 2*v))
        assert n == r == s and m == r-1
        print(mx, my, u, v, " (%d, %d)" % (t, t+1), r, size, flush=True)
