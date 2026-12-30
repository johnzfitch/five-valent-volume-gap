"""Optional integer-arithmetic backend for the two interval certificates.

The formulas are shared with certificate.py. Here each endpoint is an
integer in units of 2^-72. Floor division, integer square root and their
upper counterparts implement all enclosures. No external libraries.
"""
from math import isqrt


SCALE = 1 << 72


class Split(Exception):
    """This argument box is too large to evaluate the expression."""


class Interval:
    __slots__ = ("lo", "hi")

    def __init__(self, value, upper=None):
        if upper is not None:
            self.lo, self.hi = value, upper
        elif type(value) is Interval:
            self.lo, self.hi = value.lo, value.hi
        else:
            p, q = value.as_integer_ratio()
            assert (p*SCALE) % q == 0
            self.lo = self.hi = (p*SCALE)//q

    def union(self, other):
        return Interval(min(self.lo, other.lo), max(self.hi, other.hi))

    def __add__(self, other):
        if type(other) is int:
            return Interval(self.lo+other*SCALE, self.hi+other*SCALE)
        return Interval(self.lo+other.lo, self.hi+other.hi)

    __radd__ = __add__

    def __sub__(self, other):
        if type(other) is int:
            return Interval(self.lo-other*SCALE, self.hi-other*SCALE)
        return Interval(self.lo-other.hi, self.hi-other.lo)

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __rsub__(self, other):
        return -self+other

    def __mul__(self, other):
        a, b = self.lo, self.hi
        if type(other) is int:
            if other < 0:
                return Interval(b*other, a*other)
            return Interval(a*other, b*other)
        c, d = other.lo, other.hi
        if a >= 0 and c >= 0:
            return Interval(a*c//SCALE, -((-b*d)//SCALE))
        products = a*c, a*d, b*c, b*d
        return Interval(min(products)//SCALE, -((-max(products))//SCALE))

    __rmul__ = __mul__

    def __truediv__(self, other):
        if type(other) is int:
            assert other > 0
            return Interval(self.lo//other, -((-self.hi)//other))
        if other.lo <= 0:
            raise Split
        lo = (self.lo*SCALE)//(other.hi if self.lo >= 0 else other.lo)
        hi = -((-self.hi*SCALE)//(other.lo if self.hi >= 0 else other.hi))
        return Interval(lo, hi)

    def __rtruediv__(self, other):
        return Interval(other)/self

    def __pow__(self, n):
        assert type(n) is int and n >= 1
        a, b = self.lo**n, self.hi**n
        low = 0 if n%2 == 0 and self.lo <= 0 <= self.hi else min(a,b)
        base = SCALE**(n-1)
        return Interval(low//base, -((-max(a,b))//base))

    def sqrt(self):
        if self.lo < 0:
            raise Split
        a, b = isqrt(self.lo*SCALE), isqrt(self.hi*SCALE)
        return Interval(a, b+(b*b < self.hi*SCALE))

    def __gt__(self, other):
        return self.lo > (other*SCALE if type(other) is int else other.hi)

    def __lt__(self, other):
        return self.hi < (other*SCALE if type(other) is int else other.lo)


def replay():
    import certificate as proof

    proof.R = Interval
    proof.initial_proof()
    original = proof.check

    def checked_box(*args):
        try:
            return original(*args)
        except Split:
            return 1  # ask run() for subdivision

    proof.check = checked_box
    totals = []
    print("k certified excluded bisected max_depth")
    for j in range(2, 64):
        n = Interval(1)/j
        totals.append(proof.run(j, (n, n)))
    totals.append(proof.run(">=64", (0, 1/64)))
    print("Integer intervals PASS, scale", SCALE)
    print("[certified, subdivisions (five columns), excluded]")
    print([sum(col) for col in zip(*totals)])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    replay()
