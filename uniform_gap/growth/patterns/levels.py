"""Five-spin matrices against the conjecture in conjecture.md. Floating point.

Needs NumPy and SciPy.  Common spin J=3 or 7/2, L=log((2B+1)/(J+1/2)^2) near
8 and 9.  For each of the first three positive levels sigma=q/(2(2B+1)):
  * a is read off from the growth of 1/sigma between the two sizes, without
    using the conjecture; r is the frequency with this a (if there are two,
    the nearer one);
  * a/sigma-L is extrapolated linearly in (sigma/a)^2;
  * the last column is the conjectured limit -C.
No error bound is given and no proof uses these numbers.
"""
from math import exp, log, pi
from multiprocessing import Pool
import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as sla
from scipy.special import digamma

# Offsets of the outer spins from B, doubled.
PATTERNS = ((0, 0, 0, 0), (-2, 0, 0, 4), (-3, 0, 0, 1), (-4, 0, 0, 0), (-1, 0, 1, 4),
            (-2, 0, 2, 2), (0, 0, 1, 3),
            (-1, 0, 0, 0), (-1, 0, 1, 1), (-2, 0, 0, 1), (0, 0, 0, 1), (-3, 0, 0, 2))


def block(J2, b2, c2, a2, d2):
    """8T between the two colours, pairs (b,c) and (a,d), doubled spins."""
    j, A, B, C, E = (x/2 for x in (J2, b2, c2, a2, d2))

    def link(l, p, q, k):
        x = (l*l-(p-q)**2)*((p+q+1)**2-l*l)*(l*l-(j-k)**2)*((j+k+1)**2-l*l)
        return 2*np.sqrt(np.maximum(x, 0)/(4*l*l-1))

    l0, l1, k0, k1 = abs(A-B), A+B, abs(C-E), C+E
    n = J2+1
    h = np.arange(-j, j+.25)
    l = np.repeat(np.arange(l0, l1+.25), len(h))
    k = l+np.tile(h, len(l)//len(h))
    ok = (k >= k0-1e-9) & (k <= k1+1e-9) & (l+k >= j-1e-9)
    l, k = l[ok], k[ok]
    key = np.round((l-l0)*4*n+(k-l+j)).astype(np.int64)
    o = np.argsort(key)
    l, k, key = l[o], k[o], key[o]
    colour = np.round(l+k-j).astype(int) % 2
    pos = np.empty(len(key), int)
    for c in (0, 1):
        pos[colour == c] = np.arange((colour == c).sum())
    rows, cols, vals = [], [], []
    for dl, dk in ((1, 0), (0, 1)):
        l2, k2 = l+dl, k+dk
        want = np.round((l2-l0)*4*n+(k2-l2+j)).astype(np.int64)
        good = (abs(l2-k2) <= j+1e-9) & (l2 <= l1+1e-9) & (k2 <= k1+1e-9)
        p = np.minimum(np.searchsorted(key, want), len(key)-1)
        good &= key[p] == want
        i = np.where(good)[0]
        t = p[i]
        x = link(l2[i], A, B, k2[i]) if dl else link(k2[i], C, E, l2[i])
        up = colour[i] == 1
        rows += [pos[t[up]], pos[i[~up]]]
        cols += [pos[i[up]], pos[t[~up]]]
        vals += [x[up], x[~up]]
    # The two chains enter 8T with opposite signs.  Every square of the grid has
    # two links of each chain, so the signs can be removed without changing |8T|.
    return sp.csc_matrix((np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                         shape=((colour == 0).sum(), (colour == 1).sum()))


def levels(job):
    J2, B2, o = job
    A = block(J2, *(B2+x for x in o))
    if A.shape[1] > A.shape[0]:
        A = A.T.tocsc()
    n, B = A.shape[1], B2/2
    shift = (.02*B)**2
    lu = sla.splu((A.T@A+shift*sp.identity(n)).tocsc(), permc_spec="MMD_AT_PLUS_A",
                  diag_pivot_thresh=0, options=dict(SymmetricMode=True))
    inv = sla.LinearOperator((n, n), matvec=lu.solve, dtype=float)
    w = sla.eigsh(inv, k=min(34, n-2), which="LM", return_eigenvectors=False)
    x = np.sort(np.sqrt(np.maximum(1/w-shift, 0)))
    # The matrix can have true zeros.  Rounding leaves them far below B/10.
    return job, x[x > .1*B][:3]/(2*(B2+1))


def psi(x):
    return float(digamma(1-x) if abs(x-round(x)) < 1e-12 and x < .5 else digamma(x))


def lost(r, D):
    """The conjectured C."""
    return sum(psi((1+r+d)/2)+psi((1-r+d)/2) for d in D)/2-2*psi(r)-2*psi(r+1)


def differences(o):
    a, b, c, d = (x/2 for x in o)
    return abs(a+b-c-d), abs(a+c-b-d), abs(a+d-b-c)


def waves(o):
    """All (a,r) with small r, by Theorem 1.1 of "Which End Is Free?"."""
    x = [s/2 for s in o]
    half = sum(o) % 2 == 1
    if half:
        i = [i for i in range(4) if sum((x[i]-y) % 1 != 0 for y in x) == 3][0]
        p0 = x.pop(i)
        shifts = [round(sum(x)-2*p-p0-.5) for p in x]
    out = []
    for m in range(8):
        r = m+.5 if half else m+1
        if half:
            free = sum(0 <= m < s or (m >= abs(s) and (m-s) % 2 == 0) for s in shifts)
        else:
            free = sum(r-d-1 >= 0 and (r-d-1) % 2 == 0 for d in differences(o))
        out += [(2*pi*r*(j+(.5 if free % 2 else 1)), r) for j in range(6)]
    return out


def main():
    jobs = []
    for o in PATTERNS:
        J2 = 7 if sum(o) % 2 else 6
        for L in (8, 9):
            jobs.append((J2, round(((J2+1)/2)**2*exp(L))-1, o))
    with Pool(4) as pool:
        found = dict(pool.imap_unordered(levels, jobs, chunksize=1))
    print("offsets          level   a/pi    r    a/sigma-L at L=8, 9   extrapolated   conjecture")
    for o in PATTERNS:
        pair = [x for x in jobs if x[2] == o]
        L = [log((x[1]+1)/((x[0]+1)/2)**2) for x in pair]
        for i in range(3):
            s = [found[x][i] for x in pair]
            slope = (L[1]-L[0])/(1/s[1]-1/s[0])
            best = min(abs(a-slope) for a, _ in waves(o))
            a, r = min(((a, r) for a, r in waves(o) if abs(a-slope) < best+1e-9),
                       key=lambda w: abs(w[0]/s[1]-L[1]+lost(w[1], differences(o))))
            e = [a/s[0]-L[0], a/s[1]-L[1]]
            u = [(s[0]/a)**2, (s[1]/a)**2]
            limit = (e[1]*u[0]-e[0]*u[1])/(u[0]-u[1])
            print("%-18s %d   %5.1f  %4.1f   %9.3f %9.3f   %9.3f     %9.3f"
                  % (" ".join("%g" % (x/2) for x in o), i+1, a/pi, r, *e, limit, -lost(r, differences(o))))


if __name__ == "__main__":
    main()
