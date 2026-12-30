"""A third certificate for the two inequalities of Section 6.

Run python -I -B independent.py. It needs numpy and no other package.

Nothing is shared with certificate.py or integers.py. The formulas are typed
from the definitions in Sections 4 and 5: the polynomials P, R, D, I, S are
multiplied out in the shift v - v_0 by the program, and the expanded
coefficients printed in Section 6 are not used. An interval is a pair of
double-precision numbers, and every operation is rounded outwards by one unit
in the last place. Sums, products, quotients and square roots in IEEE
arithmetic err by at most half a unit, so each result encloses the true value.
A NaN fails every comparison and therefore never accepts a box.
"""
import numpy as np


def down(x):
    return np.nextafter(x, -np.inf)


def up(x):
    return np.nextafter(x, np.inf)


class Interval:
    """Arrays of lower and upper ends. A Python number is taken as exact."""
    __slots__ = ("a", "b")

    def __init__(self, a, b):
        self.a, self.b = a, b

    def like(self, c):
        if isinstance(c, Interval):
            return c
        return Interval(np.full_like(self.a, float(c)), np.full_like(self.a, float(c)))

    def __add__(self, o):
        o = self.like(o)
        return Interval(down(self.a+o.a), up(self.b+o.b))
    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.b, -self.a)

    def __sub__(self, o):
        o = self.like(o)
        return Interval(down(self.a-o.b), up(self.b-o.a))

    def __rsub__(self, o):
        return self.like(o)-self

    def __mul__(self, o):
        o = self.like(o)
        p = np.stack([self.a*o.a, self.a*o.b, self.b*o.a, self.b*o.b])
        return Interval(down(p.min(0)), up(p.max(0)))
    __rmul__ = __mul__

    def inverse(self):
        # Only for positive intervals. Anything else becomes the whole line.
        good = self.a > 0
        return Interval(np.where(good, down(1/self.b), -np.inf), np.where(good, up(1/self.a), np.inf))

    def __truediv__(self, o):
        return self*self.like(o).inverse()

    def __rtruediv__(self, o):
        return self.like(o)*self.inverse()

    def square(self):
        big = np.maximum(np.abs(self.a), np.abs(self.b))
        small = np.where((self.a <= 0) & (self.b >= 0), 0, np.minimum(np.abs(self.a), np.abs(self.b)))
        return Interval(np.maximum(down(small*small), 0), up(big*big))

    def sqrt(self):
        good = self.a >= 0
        return Interval(np.where(good, np.maximum(down(np.sqrt(np.maximum(self.a, 0))), 0), -np.inf),
                        np.where(good, up(np.sqrt(np.maximum(self.b, 0))), np.inf))


def decimal(x, c):
    """An enclosure of a decimal constant that is not a dyadic number."""
    return Interval(np.full_like(x.a, down(c)), np.full_like(x.a, up(c)))


# ---- polynomials in the shift v - v_0, lowest coefficient first ----

def times(p, q):
    r = [None]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            r[i+j] = x*y if r[i+j] is None else r[i+j]+x*y
    return r


def plus(p, q):
    if len(p) < len(q):
        p, q = q, p
    return [x+q[i] if i < len(q) else x for i, x in enumerate(p)]


def scale(c, p):
    return [c*x for x in p]


# ---- the first transfer, Section 4 ----

def first(t):
    h = t.square().square()
    q = (3-9*h/4).sqrt()
    d = t.square()*q
    rho = (1-d)/(1+d)
    c0 = decimal(t, .15)
    root = [t.like(i).sqrt() for i in range(11)]
    half = t*.5

    def ratio(i):
        return (1+i*(i+1)*h)/(2*i+1)

    total = c0*root[2]+t*(ratio(1)+d+h)
    prob = t.like(1)
    for i in range(1, 9):
        prob = prob*rho*(2-(i+1)*h)/(2+i*h)
        b = t.like(2*(i+1))/((2*i+1)*(2*i+3))
        b = b+(i+1)*h*(1.5-t.like(1)/(2*(2*i+1)*(2*i+3)))+(i+2)*h
        total = total+prob*(c0/((i+1)*(root[i+2]+root[i+1]))+half*b+t*d)
    tail = c0/3+(1-d)/(8*(8*q).sqrt())+half*(1-d)*(1+(56*d+3*(1+d))/(4*q.square()))
    return (1-h*.5)*(total+prob*tail)/(1+d)


def first_step():
    lo, hi, boxes = np.array([0.]), np.array([59/128]), 0
    while len(lo):
        bad = ~(1000*first(Interval(lo, hi)).b < 579)
        boxes += int((~bad).sum())
        lo, hi = lo[bad], hi[bad]
        if len(lo) and (hi-lo).min() < 1e-9:
            raise ArithmeticError("the first inequality does not close")
        mid = (lo+hi)/2
        lo, hi = np.concatenate([lo, mid]), np.concatenate([mid, hi])
    return boxes


# ---- the later transfers, Section 5 ----

def later(n, x, z, weaken=1.):
    """Boxes outside the domain, and boxes on which all tests hold."""
    al, y = n*x, z.square()
    y2 = y.square()
    w = x.square()*y2
    outside = (down(3*w.a) > 2) | (down(w.a*down(2+down(43*n.a))) > 2)
    nw, h = n*w, 1+al
    d, dm = (1-nw*.5)/(2+al), (1-nw*.5)/(2-al)
    l = ((1-nw)/(1-n)).sqrt()
    L = (1-w)/((1-n)*(1+l))
    # Q = (q-1)/n without a division by n
    b, e = (1-n).sqrt().sqrt(), (1-nw).sqrt().sqrt()
    b2 = b.square()
    b4 = b2.square()
    powers = 1+b+b2+b*b2+b4+b*b4+b2*b4
    Q = (w*(1+e+e.square())/((1+e)*(1+e.square()))
         + powers/((1+b)*(1+b2)*(b*b2*b4)))/(e*e.square())
    A = (y2*h+2-n-w*(1-n))/(2+al)
    Z = y*(2+n-(1+n*.5).square()*w).sqrt()
    v0 = (A+Z*weaken)*.5
    g = ((3-al.square()*.5)*y2-2+n+w*(1-n))/(4-al.square())
    root = h.sqrt()
    l0 = l/(1-al*d)
    J = l0*d
    F = L+x*J
    G = l0/root*(1/(1+root)-(dm-d)/(1-al*dm))
    C = z/(decimal(x, .15)*root)
    K = Q*h
    W = C*K
    one = x.like(1)
    v, V, vm = [v0, one], [x*v0, x], [v0-n*d, one]
    upV, downV = [1+V[0], x], [1-V[0], -x]
    slope = (1-al)*g
    P = plus(times(v, [Q*(v0-n)-2, Q]),
             scale(-slope, [1+n*Q*.5*(1+2*V[0]-al*x*g), n*Q*.5*(2*x)]))
    # D = D0 + C*D1, and N = -G*D + 4vFJ + C*(P*D + K*S*I)
    D0 = plus(scale(J, times(upV, upV)), scale(F, times(downV, vm)))
    D0[2] = -(x*L)
    D1 = scale(K, times(upV, times(v, vm)))
    D = plus(D0, scale(C, D1))
    I = [vm[0]*F+downV[0]*J, L]
    S = times(times(v, v), upV)
    Na = plus(scale(-G, D0), scale(F*J, [4*v0, x.like(4)]))
    Nb = plus(plus(scale(-G, D1), times(P, D)), scale(K, times(S, I)))
    N0, N1, N2 = (Na[i]+C*Nb[i] for i in range(3))
    # Coefficient 4 is C^2*K times this bracket plus C*(K-Q)*x*L, and K >= Q.
    bracket = Q*(1+V[0]+x*(v0+vm[0]))+P[1]*x
    # the retained square, with its affine lower bound
    delta = W*v0.square()-C*P[0]+G
    M = delta*(I[0]+W*(v0*vm[0]))
    shifted = N0+M*((20*(x*A)-19*V[0]-1)*decimal(x, .01))
    fallback = (delta.a > 0) & (M.a > 0) & (shifted.a > 0) & ((N1-M*(x*decimal(x, .19))).a > 0)
    good = ((N0.a > 0) | fallback) & (N1.a > 0) & ((Nb[2].a > 0) | (N2.a > 0)) & (Nb[3].a > 0) & (bracket.a > 0)
    return outside, good


def cover(lo, hi, fixed, weaken=1., deepest=60, chunk=100000):
    todo, accepted, excluded, depth = [(np.array([[lo, hi, 0., 1., 0., 2.5]]), 0)], 0, 0, 0
    while todo:
        b, level = todo.pop()
        if level > deepest:
            raise ArithmeticError("a box does not close")
        depth = max(depth, level)
        out, good = later(Interval(b[:, 0], b[:, 1]), Interval(b[:, 2], b[:, 3]), Interval(b[:, 4], b[:, 5]), weaken)
        excluded += int(out.sum())
        accepted += int((good & ~out).sum())
        b = b[~(out | good)]
        if not len(b):
            continue
        width = np.stack([np.where(fixed, -1, 2*(b[:, 1]-b[:, 0])), .5*(b[:, 3]-b[:, 2]), 2*(b[:, 5]-b[:, 4])], 1)
        axis, row = width.argmax(1), np.arange(len(b))
        mid = (b[row, 2*axis]+b[row, 2*axis+1])/2
        left, right = b.copy(), b.copy()
        left[row, 2*axis+1] = mid
        right[row, 2*axis] = mid
        b = np.concatenate([left, right])
        todo += [(b[i:i+chunk], level+1) for i in range(0, len(b), chunk)]
    return accepted, excluded, depth


if __name__ == "__main__":
    np.seterr(all="ignore")
    print("First transfer, intervals accepted:", first_step())
    total = [0, 0, 0]
    for k in range(2, 64):
        a, e, d = cover(down(1/k), up(1/k), True)
        total = [total[0]+a, total[1]+e, max(total[2], d)]
    print("Later transfers, k = 2..63: accepted %d, excluded %d, greatest depth %d" % tuple(total))
    print("Later transfers, k >= 64: accepted %d, excluded %d, greatest depth %d" % cover(0., 1/64, False))
    # Control. With the lower bound on the vertical ratio weakened the
    # inequality is false, and the same program must not accept it.
    for factor in (.85, .7):
        for k in (2, 10, 30):
            try:
                cover(down(1/k), up(1/k), True, factor, 20)
            except ArithmeticError:
                continue
            raise SystemExit("The control closed. The test is worthless.")
    print("Controls with the vertical bound times .85 and .7: rejected, as they must be")
    print("PASS")
