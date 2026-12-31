"""The least gap for each small common spin, and one closed formula. Floating point.

Needs NumPy, SciPy and levels.py from the folder above.  Prints
  * the closed formula for the outer spins 1/2,1,1,J-1/2 and 1/2,1,1,J+1/2 next to
    the matrices: with d=2J+1 for the first and d=-(2J+1) for the second,
        q^2 = 40d^2-32d-152-8|3d+5| sqrt((d-2)^2+(d-3)^2);
  * for J=1/2,...,8 the outer spins x<=y<=z<=w with the least nonzero q, over all
    x,y,z up to 5 and every w that is possible with them.
No error bound is given.  A search is not a proof that no other spins are lower.
"""
from math import sqrt
from multiprocessing import Pool
from pathlib import Path
from runpy import run_path
import numpy as np

HERE = Path(__file__).resolve().parent
block = run_path(str(HERE.parent/"levels.py"))["block"]


def formula(d):
    return sqrt(40*d*d-32*d-152-8*abs(3*d+5)*sqrt((d-2)**2+(d-3)**2))


def least(job):
    """Least nonzero q; all spins doubled."""
    J2, o = job
    A = block(J2, *o)
    if min(A.shape) == 0:
        return None
    s = np.linalg.svd(A.toarray(), compute_uv=False)
    s = s[s > 1e-7*max(1, s[0])]
    return (float(s[-1]), o) if len(s) else None


def main(cap=10):
    print("  J      1/2,1,1,J-1/2: formula, matrix         1/2,1,1,J+1/2: formula, matrix")
    for J2 in (1, 2, 3, 4, 5, 6, 7, 10, 20, 41, 100):
        text = "%5.1f" % (J2/2)
        for s in (-1, 1):
            if J2+s < 2:
                text += "      not the family (w<1)        "
                continue
            text += "   %14.9f %14.9f" % (formula(-s*(J2+1)), least((J2, (1, 2, 2, J2+s)))[0])
        print(text)
    print("  J    least q   outer spins             formula with d=-(2J+1) for J<=1, d=2J+1 for J>1     second least")
    for J2 in range(1, 17):
        jobs = [(J2, (x, y, z, w)) for x in range(1, cap+1) for y in range(x, cap+1) for z in range(y, cap+1)
                for w in range(z, x+y+z+J2+1) if (J2+x+y+z+w) % 2 == 0]
        with Pool() as pool:
            found = sorted(r for r in pool.imap_unordered(least, jobs, 64) if r)
        name = lambda o: ",".join("%g" % (v/2) for v in o)
        print("%5.1f %10.6f  %-20s %10.6f %38s %.6f at %s"
              % (J2/2, found[0][0], name(found[0][1]), formula(-(J2+1) if J2 <= 2 else J2+1), "",
                 found[1][0], name(found[1][1])), flush=True)


if __name__ == "__main__":
    main()
