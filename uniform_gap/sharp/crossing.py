"""Integer certificate for the first crossover of Q_M log(M)/M at pi.

No transcendental library, floating point, external file or optional package.
The speedup from grouping consecutive M uses Theorem 1.1 of sharp.tex.
"""
from hashlib import sha256

UNIT = 10**24
SWITCH = 10844
TAIL = 50000


def arctan_inv(a):
    # 64 terms, last term negative. Sum with directed integer rounding.
    lower = upper = 0
    for j in range(64):
        den = (2*j+1)*a**(2*j+1)
        signed = (-1)**j * UNIT
        lower += signed // den
        upper -= (-signed) // den
    assert UNIT < a**129
    return lower, upper + 1


def logratio(a, b):
    # b <= a <= 2b. Use 2 atanh((a-b)/(a+b)).
    assert b <= a <= 2*b
    num, den = a-b, a+b
    total = sum((2*UNIT*num**n) // (n*den**n) for n in range(1, 65, 2))
    assert 3*UNIT < 3**65
    return total, total+32+1


# arctan(1/2)+arctan(1/3) = pi/4 by tangent addition.
PI_LO, PI_HI = (4*(a+b) for a, b in zip(arctan_inv(2), arctan_inv(3)))
LN2_LO, LN2_HI = logratio(2, 1)


def log_bounds(n):
    b = n.bit_length()-1
    lo, hi = logratio(n, 1 << b)
    return b*LN2_LO+lo, b*LN2_HI+hi


def threshold(n, upper):
    # Requested one-sided bound on pi*n/log n in units of 1/UNIT.
    lo, hi = log_bounds(n)
    if upper:
        return -((-UNIT*PI_HI*n)//lo)
    return (UNIT*PI_LO*n)//hi


def shoot(m, q):
    """Test one exact rational q/UNIT for the half-spin family at M=m.

    Maintain ylo <= UNIT*Y_i <= yhi and similarly for Z. An early
    return of -1 uses the constant continuation of Y through the end.
    A return of +1 uses the positive-vector identity of the appendix.
    """
    p = m+1
    ylo = yhi = 0
    zlo = zhi = UNIT
    for i in range(1, m+1):
        den = 2*i*(p-i)*UNIT
        ylo += (q*zlo)//den
        yhi -= (-q*zhi)//den
        if ylo <= 0:
            raise ArithmeticError(("inconclusive Y", m, i))
        den = 2*i*(p+i)*UNIT
        zlo += (-q*yhi)//den
        zhi -= (q*ylo)//den
        if zhi < 0:
            return -1
    if zlo <= 0:
        raise ArithmeticError(("inconclusive Z", m))
    return 1


def cover(side):
    # On [a,b] above the switch, compare Q_a with pi*b/log b.
    # Below the switch, compare Q_b with pi*a/log a. Both functions
    # are increasing there. M=2 follows from Q_2 < Q_3 and 2^3 < 3^2.
    m, end = (SWITCH, TAIL-1) if side == 1 else (SWITCH-1, 3)
    total = blocks = nodes = retries = 0
    digest = sha256()
    while side*(end-m) >= 0:
        width = min(abs(end-m), abs(m-SWITCH)//550)
        while True:
            n = m+side*width
            q = threshold(n, side == 1)
            if shoot(m, q) == side:
                break
            if width == 0:
                raise ArithmeticError(("failed comparison", m))
            retries += 1
            width //= 2
        digest.update(f"{m} {n} {q} {side}\n".encode("ascii"))
        blocks += 1
        total += width+1
        nodes += m
        m = n+side
    assert m == end+side
    print("above" if side == 1 else "below", total, "levels in", blocks,
          "blocks with", retries, "retries;", nodes, "sites in accepted blocks")
    print("block SHA256", digest.hexdigest())
    return total


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    assert 2**3 < 3**2
    print("scale", UNIT, "pi interval", PI_LO, PI_HI)
    below = cover(-1)
    above = cover(1)
    assert below == SWITCH-3 and above == TAIL-SWITCH
    print("All integer levels from 2 through", TAIL-1, "covered.")
    print("First level strictly above pi:", SWITCH)
    print("The tail is analytic; see the appendix of sharp.tex.")


if __name__ == "__main__":
    main()
