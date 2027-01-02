"""Section 7 of "How the Levels Move When the Spins Change". Floating point, no proof uses this program.
The numbers are twice the spins in all loops."""
import math, sys
from math import sqrt, log
import numpy as np
exec(open(__file__.replace("steps.py", "moves.py")).read().split("# 1. one level")[0])

top = int(sys.argv[1]) if len(sys.argv) > 1 else 12
n = bad = slow = 0; expo = least = 9; levels_seen = 0
for A in range(1, top+1):
    for B in range(A, top+1):
        for C in range(1, 2*top+1):
            for D in range(C, 2*top+1):
                for J in range(1, C+D-A-B+1):
                    if (A+B+C+D+J) % 2 or J > A+B+C+D: continue
                    q = lev(A/2, B/2, C/2, D/2, J/2)
                    if not len(q): continue
                    r = lev(A/2, B/2, C/2+1, D/2+1, J/2); assert len(q) == len(r)
                    n += 1; levels_seen += len(q); bad += (r <= q*(1+1e-10)).any()
                    x = np.log(r/q)/log((C+D+6)/(C+D+2)); i = int(x.argmin()); slow += x[i] < 1
                    if x[i] < expo: expo = x[i]; at = (A/2, B/2, C/2, D/2, J/2, i)
                    least = min(least, (r/q).min())
print("All A, B <= %g and C, D <= %g with C+D >= A+B+J: %d steps with levels, %d levels, %d exceptions, %d steps with an exponent below 1" % (top/2, top, n, levels_seen, bad, slow))
print("least quotient of two levels %.4f; least exponent log(q'/q)/log((M+2)/M), M = C+D+1: %.3f at" % (least, expo), at)

# random large spins close to the boundary of the range
import random
random.seed(11); n = bad = slow = 0; expo = 9
while n < 3000:
    A, B = random.randint(10, 60), random.randint(10, 60); J = random.randint(1, 60); s = A+B+J+2*random.choice((0, 0, 1, 2, 5)); n2 = random.randint(0, min(s-2, J+A+B))
    C, D = (s-n2)//2, (s-n2)//2+n2
    if (A+B+C+D+J) % 2 or C+D < A+B+J or C < 1: continue
    q = lev(A/2, B/2, C/2, D/2, J/2)
    if not len(q): continue
    r = lev(A/2, B/2, C/2+1, D/2+1, J/2); assert len(q) == len(r)
    n += 1; bad += (r <= q*(1+1e-10)).any(); x = np.log(r/q)/log((C+D+6)/(C+D+2)); i = int(x.argmin()); slow += x[i] < 1
    if x[i] < expo: expo = x[i]; at = (A/2, B/2, C/2, D/2, J/2, i)
print("random, A, B, J <= 30, C+D close to A+B+J: %d steps, %d exceptions, %d steps with an exponent below 1, least exponent %.3f at" % (n, bad, slow, expo), at)

# the vertices left by Proposition 1.5: four different spins larger than 7 with s3+s4 <= s1+s2+J+1
n = 0; best = {}
for a in range(15, 21):
    for e in range(1, 8):
        for f in range(e+1, 9):
            for g in range(f+1, 10):
                o = (a, a+e, a+f, a+g)
                for J in range(5, 41):
                    if (sum(o)+J) % 2 or f+g > e+J+2: continue
                    q = lev(*(x/2 for x in o), J/2); n += 1
                    if len(q) and q[0] < best.get(a, (9e9,))[0]: best[a] = q[0], [x/2 for x in o], J/2
print("four different spins with s1 <= 10, s4-s1 <= 9/2, 5/2 <= J <= 20 and s3+s4 <= s1+s2+J+1: %d vertices" % n)
for a in best: print("   s1 = %g: least level %.3f at" % (a/2, best[a][0]), *best[a][1:])

# raising all four outer spins by 1/2 at small spins, A <= B <= C <= D
n = bad = 0; least = 9; n2 = bad2 = 0; least2 = 9
for a in range(1, 13):
    for b in range(a, 13):
        for c in range(b, 13):
            for d in range(c, 13):
                for j in range(1, a+b+c+d+1):
                    if (a+b+c+d+j) % 2 or a == 1: continue
                    inside = j+d < a+b+c
                    if not inside and d > 8: continue
                    q = lev(a/2, b/2, c/2, d/2, j/2); p = lev((a-1)/2, (b-1)/2, (c-1)/2, (d-1)/2, j/2)
                    if not len(q) or not len(p): continue
                    if inside: n += 1; bad += q[0] <= p[0]; least = min(least, q[0]/p[0])
                    else: n2 += 1; bad2 += q[0] < p[0]*(1-1e-9); least2 = min(least2, q[0]/p[0])
print("all four outer spins raised by 1/2 to spins <= 6 with J+D < A+B+C: %d cases, the least level goes down in %d, least quotient %.3f" % (n, bad, least))
print("the same to spins <= 4 with J+D >= A+B+C: %d cases, the least level goes down in %d, least quotient %.3f" % (n2, bad2, least2))
print("for example (1,1,3/2,2;3/2): %.4f, and (1/2,1/2,1,3/2;3/2): %.4f" % (lev(1, 1, 1.5, 2, 1.5)[0], lev(.5, .5, 1, 1.5, 1.5)[0]))
