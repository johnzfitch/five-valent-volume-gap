"""Certify the complete order switch at B=16 for a fixed-sum move.

The inputs here are physical spins except j2=2*J and k2=2*k.
Uses python-flint. End-to-end signs by Arb interval enclosures of exact
algebraic numbers. The separators are rounded from exploratory SVDs.
"""
from math import factorial
from flint import fmpq as Q, arb, ctx

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

# Thousandths of q/(J sqrt(B)), increasing J starting at J=1/2.
SEPARATORS = [
    25381, 8889, 6540, 5520, 4957, 4610, 4384, 4235, 
    4108, 4014, 3964, 3952, 3970, 4012, 4073, 4146, 
    4229, 4318, 4410, 4506, 4603, 4700, 4799, 4898, 
    4997, 5096, 5195, 5294, 5393, 5492, 5590, 5688, 
    5786, 12336, 14429, 15879, 17037, 18023, 18889, 19669, 
    20382, 21044, 21665, 22258, 22829, 23386, 23932, 24472, 
    25005, 25534, 26060, 26583, 27103, 27622, 28139, 28654, 
    29169, 29682, 30194, 30705, 31216, 31725, 32235, 32743
]

def rat_gamma(r):
    """Gamma(1+r/2)/Gamma((1+r)/2), omitting sqrt(pi) for odd
    r or its reciprocal for even r. Powers cancel across each link."""
    assert r >= 0
    if r % 2:
        h = (r+1)//2
        return Q(factorial(2*h), 4**h*factorial(h)*factorial(h-1))
    h = r//2
    return Q(4**h*factorial(h)**2, factorial(2*h))


def grid(j2, split):
    # First pair equal. Second pair (15.5,17) or (15.5,16).
    a, b2, n2 = (34,65,1) if split else (33,67,3)
    weights = {}
    P, S = [], []
    for l in range(a):
        for k2 in range(n2, b2, 2):
            r = [2*l+k2-j2, 2*l+k2+j2+2, j2+2*l-k2, j2-2*l+k2]
            if min(r)<0:
                continue
            assert all(t % 2 == 0 for t in r)
            e = r[0]//2 % 2
            assert sum(t//2 % 2 for t in r) == 1 + 2*e
            d = Q(4)
            for t in r:
                d *= rat_gamma(t//2)
            weights[l,k2] = d
            (S if e else P).append((l,k2))
    assert S and all((l-1,k2) in weights for l,k2 in S)
    ids = {s:i for i,s in enumerate(S)}
    rows = []
    for l,k2 in P:
        row = []
        for p in ((l-1,k2),(l+1,k2),(l,k2-2),(l,k2+2)):
            if p not in ids:
                continue
            if p[0]!=l:
                t = max(p[0],l)
                L2 = Q((a*a-t*t)*t*t, 4*t*t-1)
                sign = 1
            else:
                t2 = max(p[1],k2)
                L2 = Q((b2*b2-t2*t2)*(t2*t2-n2*n2),16*(t2*t2-1))
                sign = -1
            row.append((ids[p],sign, 4*weights[l,k2]*weights[p]*L2))
        if row:
            rows.append(sorted(row))
    return len(S),rows


def below(grid_data, j2, separator):
    n,rows = grid_data
    width = max(row[-1][0]-row[0][0] for row in rows)
    # Test q^2 against (J sqrt(B) separator / 1000)^2.
    th = Q(2*j2*separator,1000)**2
    for bits in (128,256,512,1024,2048,4096):
        ctx.prec = bits
        H = [[-arb(th)]+[arb(0)]*width for _ in range(n)]
        for row in rows:
            r = [(i,s*arb(v).sqrt()) for i,s,v in row]
            for t,(i,x) in enumerate(r):
                for j,y in r[t:]:
                    H[i][j-i] += x*y
        for i,h in enumerate(H):
            if h[0]<0:
                return True,bits
            if not h[0]>0:
                break
            size = min(width+1,n-i)
            for u in range(1,size):
                v = h[u]/h[0]
                a = H[i+u]
                for k in range(u,size):
                    a[k-u] -= v*h[k]
        else:
            return False,bits
    raise ArithmeticError("Pivot sign unresolved")


if __name__ == "__main__":
    assert len(SEPARATORS)==64
    print("B=16. Separator is in thousandths of q/(J sqrt(B)).")
    print("J      separator     cheaper   source sizes (one/split)    bits")
    for i,t in enumerate(SEPARATORS):
        j2 = 2*i+1
        a,b = grid(j2,False),grid(j2,True)
        one,na = below(a,j2,t)
        two,nb = below(b,j2,t)
        assert one != two and two == (j2<=7)
        print(f"{j2/2:4.1f}   {t:9d}      {'one  ' if one else 'split'}      "
              f"{a[0]:3d}/{b[0]:3d}             {max(na,nb)}",flush=True)
    print("PASS. One switch on all 64 common spins with positive levels.")
