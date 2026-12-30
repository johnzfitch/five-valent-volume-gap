"""Independent exact check via direct products of two-variable spinor polynomials."""
from collections import defaultdict
from fractions import Fraction as F
from math import comb
from tilt import entries

a,b,c = 24,26,38
degrees = range(0,17,2)


def multiply(f, g):
    result = defaultdict(int)
    for (i, j), s in f.items():
        for (ii, jj), t in g.items():
            result[i+ii,j+jj] += s*t
    return result


def polynomial(k):
    # [19(1+x)(1-y)-6(1-x)(1+y)]^k (1+x)^(26-k)(1+y)^(24-k)
    f = {(i,j):comb(b-k,i)*comb(a-k,j) for i in range(b-k+1) for j in range(a-k+1)}
    for _ in range(k):
        f = multiply(f, {(0,0):13,(1,0):25,(0,1):-25,(1,1):-13})
    return f


polys = [polynomial(d) for d in degrees]


def gram(h):
    # u=i-B, v=A-j, u-v=h
    vectors = []
    for j in range(a+1):
        i = (a+b)//2+h-j
        if 0 <= i <= b:
            weight = F(comb(i+6,6)*comb(32-i,6), comb(b,i)**2*comb(a,j))
            vectors.append((weight, [p[i,j] for p in polys]))
    return [[sum(w*v[k]*v[l] for w,v in vectors) for k in range(9)] for l in range(9)]


X,Y,Z = gram(0),gram(1),gram(-1)
assert Y == Z
for h, H in enumerate((X,Y)):
    T = entries(a,b,c,16,h)
    scale = T[0][0]/H[0][0]
    assert all(T[2*i][2*j]==scale*H[i][j] for i in range(9) for j in range(9))
G = [[X[i][j]-Y[i][j] for j in range(9)] for i in range(9)]
M = [row.copy() for row in G]
for i in range(8):
    assert M[i][i]>0
    for j in range(i+1,9):
        coefficient = M[j][i]/M[i][i]
        M[j] = [s-coefficient*t for s,t in zip(M[j],M[i])]
assert M[8][8]<0
v = [0]*8+[1]
for i in reversed(range(8)):
    v[i] = -sum(M[i][j]*v[j] for j in range(i+1,9))/M[i][i]


def evaluate(H):
    return sum(H[i][j]*v[i]*v[j] for i in range(9) for j in range(9))


ratio = evaluate(Y)/evaluate(X)
assert ratio > F(10001,10000)
print("Doubled spins 24 26 38, M=11, parity even, through degree 16.")
print("Two exact Gram computations agree up to common scale.")
print("The last pivot is negative. Single-line squared norm at h=1 divided by h=0 is")
print(ratio)
print("Witness coefficients in order of ascending even degree")
for x in v: print(x)
