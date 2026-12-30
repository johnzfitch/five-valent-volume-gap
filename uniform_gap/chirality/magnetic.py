"""Magnetic-basis checks independent of the pair-chain implementation.

All spin and weight labels in the code are doubled.  In the monomial basis
z**k w**(n-k), the raising and lowering coefficients are n-k and k.
The generators are in a nonorthogonal basis.  We compare characteristic
polynomials, ranks, and nullspace images over the rationals.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement
from flint import fmpz_mat, fmpq_mat, fmpq_poly, fmpq as Q


def basis(ns, t):
    if len(ns) == 1:
        if -ns[0] <= t <= ns[0] and (ns[0]+t) % 2 == 0:
            yield ((ns[0]+t)//2,)
        return
    for i in range(ns[0]+1):
        for tail in basis(ns[1:], t+ns[0]-2*i):
            yield (i,)+tail


def eye(n):
    a = fmpq_mat(n, n)
    for i in range(n):
        a[i, i] = 1
    return a


def magnetic(ns, t):
    # U = 2i sum_{a<b} (J_a cross J_b)_z, K = 4i sum_{a<b<c} [abc].
    # The last return value is G_- G_+, only needed on three factors.
    states = list(basis(ns, t))
    n = len(states)
    rows = {x:i for i, x in enumerate(states)}
    U, K, L = (fmpz_mat(n, n) for _ in range(3))
    for col, x in enumerate(states):
        mag = [2*j-ns[k] for k, j in enumerate(x)]
        for i, j in combinations(range(len(ns)), 2):
            third = sum((-1 if i < k < j else 1)*m
                        for k, m in enumerate(mag) if k != i and k != j)
            for src, dst, sign in ((i, j, 1), (j, i, -1)):
                p = x[src]*(ns[dst]-x[dst])
                if not p:
                    continue
                z = list(x)
                z[src] -= 1
                z[dst] += 1
                row = rows[tuple(z)]
                U[row, col] += sign*p
                K[row, col] += sign*p*third
                L[row, col] += p
        L[col, col] = sum((s-j)*(j+1) for s, j in zip(ns, x))
    return U, K, L


def geometry(ns, t):
    # Theorem's nullity from the triangle alone.
    a, b, c = ns
    same = a % 2 == b % 2 == c % 2
    if (b-c) % 2:
        if (a-b) % 2 == 0:
            a, b, c = c, a, b
        else:
            a, b, c = b, a, c
    m = (c-b)//2
    cells = [(l, g) for l in range(m, (b+c)//2+1)
             for g in range((-t-a)//2, (a-t)//2+1) if abs(g) <= l]
    h = sum(l == m and (l+g) % 2 for l, g in cells) if same else 0
    return len(cells), sum((-1)**(l+g) for l, g in cells) + 2*h


def project(L, t, total, upper):
    # Spectral projection using the distinct possible G_- G_+ eigenvalues.
    n = L.nrows()
    I = eye(n)
    if upper >= total:
        return I
    vals = {g:(g-t)*(g+t+2)//4 for g in range(abs(t), total+1, 2)}
    out = fmpq_mat(n, n)
    for g, value in vals.items():
        if g > upper:
            continue
        term = I
        for k, other in vals.items():
            if k != g:
                term = term * (L - I*other) / (value-other)
        out += term
    assert out*out == out
    return out


def four_factor_polynomial(ns, s):
    # Difference of weights s and s+1 extracts spin s. On four factors
    # the sum of the cyclic triples is -T by closure.
    polys = []
    for u in (s, s+2):
        _, K, _ = magnetic(ns, u)
        polys.append(fmpq_poly(K.charpoly()))
    p, rem = divmod(*polys)
    assert rem == 0
    return p


def run():
    counts = Counter()
    X = fmpq_poly([0, 1])
    for ns in combinations_with_replacement(range(1, 10), 3):
        total = sum(ns)
        for t in range(-total, total+1, 2):
            U, K, L = magnetic(ns, t)
            n, h = geometry(ns, t)
            assert U.nrows() == n and U.rank() == n-h
            counts["nullities"] += 1
            if h:
                # P K P = 0 is equivalent to K(ker U) contained in im U.
                ker, dim = U.nullspace()
                assert h == dim
                assert fmpz_mat([a+b for a, b in zip(
                    U.tolist(), (K*ker).tolist())]).rank() == n-h
                counts["kernel compressions"] += 1
            if ns == (1, 2, 2) and abs(t) == 1:
                assert fmpq_poly(U.charpoly()) == X*(X**4+20*X**2+28)
                counts["extremal polynomials"] += 1
            if max(ns) > 4:
                continue
            U, K, L = (fmpq_mat(a) for a in (U, K, L))
            for s in sorted({max(1, t+1), (total+t)//2, total+2}):
                d = s-t
                if d <= 0 or s <= 0:
                    continue
                P = project(L, t, total, s+d)
                D = P*(U*Q(s+d+2, 2) + (K-L*U+U*L)/2)*P
                p = four_factor_polynomial(ns+(d,), s)
                assert p.degree() == P.rank()
                assert D.charpoly() == p*X**(n-p.degree())
                if s+d >= total and d >= max(ns):
                    assert n-D.rank() == h
                    counts["stable finite ranks"] += 1
                name = "truncated" if s+d < total else "full"
                counts[name+" four-factor polynomials"] += 1
    print("Exact magnetic tests passed.")
    for key in sorted(counts):
        print(key, counts[key])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    run()

