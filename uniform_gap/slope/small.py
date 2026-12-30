"""The small horizontal grids in the finite-spin corollary.

Run python -I -B small.py. The imported verifier is the exact one in
the companion paper, called on a different finite set of triples.
"""
from collections import Counter
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from shells import Q, check_lift, first_row


def check():
    count = Counter()
    high = Q(0)
    first = None
    for b in range(3, 43):
        w = [1]*(b+1)
        for m in range(1, b):
            c = b+2*m
            w = [z*(c*c-x*x) for z, x in zip(w, range(-b, b+1, 2))]
            if m < 2:
                continue
            for a in range(b-2, 0, -2):
                count["triples"] += 1
                if first_row(a, b, m, w):
                    count["first row"] += 1
                    continue
                assert m >= 3
                count["extensions"] += 1
                for r, fraction in enumerate(check_lift(a, b, m, w)):
                    count["degrees"] += 1
                    count["nodes"] += a+1
                    if fraction > high:
                        high, first = fraction, (a, b, c, r)
                assert r == a
        if b % 10 == 0:
            print("Through b =", b, dict(sorted(count.items())), flush=True)
    assert count["triples"] == count["first row"]+count["extensions"] == 11270
    assert high < 1
    k = 0
    while Q(k+1,1000)**4 <= high:
        k += 1
    print("Final", dict(sorted(count.items())))
    print("First maximizer (a,b,c,r)", first)
    print("Largest ratio in [%d/1000, %d/1000)" % (k,k+1))
    print("PASS")


if __name__ == "__main__":
    check()
