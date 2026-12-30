"""Exact calculation for the small example in Section 8."""
from fractions import Fraction as F
from math import comb


def E(u, v):
    return (1-2*F(9*u+101*v, 110)
            + F(25*u*u+275*u*v+1768*v*v-2772, 2068))


def transfer(r, u, v):
    # One quadratic transfer at s=5, in the reciprocal monic norm basis.
    X = [F(i*(9-i), 10*(2*i+1)) for i in range(4)]
    Y = [F(0)]
    for j in range(1, 4):
        Y.append(F(j*(7-j), 4*25)/(1-Y[-1]))
    aux = [F(0)]*(r+2)
    for i in range(r+1):
        aux[i] = (int(i == 0)+X[i]*aux[i-1])/(1-Y[r-i+1])
    c = [(1-X[i+1])*aux[i]-Y[r-i]*aux[i+1] for i in range(r+1)]
    P = [1, u, u*u-F(24, 5)]
    Q = [1, v, v*v-F(3, 2)]
    h = [1, F(24, 5), F(24, 5)*F(91*8, 4*35)]
    g = [1, F(3, 2), F(15, 4)]
    a = [c[i]/(h[i]*g[r-i]) for i in range(r+1)]
    return sum(a[i]*P[i]*Q[r-i] for i in range(r+1))/sum(a)


def cost(shift):
    return sum((25-(v+shift)**2)*comb(6, v+3)*E(v+shift, v)**2
               for v in range(-3, 4) if abs(v+shift) <= 4)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    for v in range(-3, 4):
        assert E(v, v) == 1-2*v+v*v-F(63, 47)
        for u in range(-4, 5):
            assert E(u, v) == 1-2*transfer(1, u, v)+transfer(2, u, v)
    plus = cost(1)/cost(0)
    both = (cost(1)+cost(-1))/(2*cost(0))
    assert plus == F(876117267, 863203880) > 1
    assert both == F(806310987, 863203880) < 1
    print("All 63 transfer entries and seven diagonal entries agree.")
    print("Single shift ratio", plus)
    print("Opposite shifts mean ratio", both)

