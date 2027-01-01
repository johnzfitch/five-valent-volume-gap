"""Spin matrices on the multiplicity space of four outer spins a,b,c,d at total spin J.

Spins are given doubled. Nothing here uses the formulas of the paper: the operators are built
from the raising and lowering operators of the single spins. Numpy only."""
import itertools, math
import numpy as np

def C(t): return t*(t+2)/4                       # j(j+1) from the doubled spin

class Spins:
    def __init__(self, spins, J):
        self.spins, self.J = tuple(spins), J
        rng = [range(-t, t+1, 2) for t in spins]
        states = [m for m in itertools.product(*rng) if sum(m) == J]
        above = {m: i for i, m in enumerate(m for m in itertools.product(*rng) if sum(m) == J+2)}
        self.states, self.index = states, {m: i for i, m in enumerate(states)}
        up = np.zeros((len(above), len(states)))
        for m, i in self.index.items():
            for k in range(4):
                if m[k] < spins[k]:
                    n = list(m); n[k] += 2; up[above[tuple(n)], i] += self.step(k, m[k])
        if len(above):
            _, s, v = np.linalg.svd(up); self.V = v[(s > 1e-9).sum():].T
        else: self.V = np.eye(len(states))
        self.n = self.V.shape[1]; self.one = np.eye(self.n)
        self.dots = {}
        for x in range(4):
            for y in range(x+1, 4): self.dots[x, y] = self.dots[y, x] = self.V.T@self.dot(x, y)@self.V
    def step(self, k, m):                        # matrix element of J_+ on site k at doubled weight m
        t = self.spins[k]; return 0.5*math.sqrt((t-m)*(t+m+2))
    def dot(self, x, y):
        D = np.zeros((len(self.states),)*2)
        for m, i in self.index.items():
            D[i, i] += m[x]*m[y]/4
            for p, q in ((x, y), (y, x)):
                if m[p] < self.spins[p] and m[q] > -self.spins[q]:
                    n = list(m); n[p] += 2; n[q] -= 2
                    D[self.index[tuple(n)], i] += 0.5*self.step(p, m[p])*self.step(q, m[q]-2)
        return D
    def square(self, *sites):                    # square of the sum of some spins
        return sum(C(self.spins[k]) for k in sites)*self.one + 2*sum(self.dots[x, y] for x, y in itertools.combinations(sites, 2))
    def triple(self, x, y, z):                   # J_x . (J_y x J_z)
        return 1j*(self.dots[x, y]@self.dots[y, z] - self.dots[y, z]@self.dots[x, y])
    def T(self): return -sum(self.triple(*s) for s in itertools.combinations(range(4), 3))
    def Q(self):
        d = self.dots; return d[0, 1]@d[2, 3] - d[0, 2]@d[1, 3] + d[0, 3]@d[1, 2]
    def sign(self, x, y):                        # (-1)^(j_x+j_y-l)
        w, U = np.linalg.eigh(self.square(x, y)); l = spin(w)
        return (U*(-1.0)**((self.spins[x]+self.spins[y]-l)//2))@U.T
    def move(self, a):                           # moves the site a past the other three
        b, c, d = ((a+k) % 4 for k in (1, 2, 3)); return self.sign(a, d)@self.sign(a, c)@self.sign(a, b)

def spin(w):                                     # doubled spins from eigenvalues l(l+1)
    l = np.rint(np.sqrt(1+4*np.maximum(w, 0))-1).astype(int); assert abs(l*(l+2)/4-w).max() < 1e-6; return l
