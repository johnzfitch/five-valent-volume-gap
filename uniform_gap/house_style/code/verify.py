"""Exact finite checks accompanying the uniform-gap paper.

Run with Python 3.10+ and SymPy. There are no numerical tolerances.
The spin calculation uses raising-operator nullspaces, not recoupling.
The checks are independent of the analytic estimates for unbounded spins.
"""
from collections import deque
from fractions import Fraction as F
from itertools import combinations_with_replacement, permutations, product
from math import isqrt

import sympy as sp


def shift(state, edge, delta):
    return state[:edge] + (state[edge] + delta,) + state[edge + 1:]


def spin_char(spins):
    """Polynomial of 8iT on invariants. Spins are doubled.

    In spin d/2 use unnormalised X^a Y^(d-a). On this basis 2Jx
    has raising and lowering coefficients d-a and a, 2iJy has
    coefficients d-a and -a, and 2Jz has diagonal 2a-d.
    """
    middle = sum(spins) // 2
    sectors = {middle: [], middle + 1: []}
    for state in product(*(range(d + 1) for d in spins)):
        if sum(state) in sectors:
            sectors[sum(state)].append(state)
    zero = sectors[middle]
    plus = {s: j for j, s in enumerate(sectors[middle + 1])}
    raising = sp.zeros(len(plus), len(zero))
    for col, state in enumerate(zero):
        for edge, d in enumerate(spins):
            if state[edge] < d:
                raising[plus[shift(state, edge, 1)], col] = d - state[edge]
    basis = raising.nullspace()
    if not basis:
        return [1]
    frame = sp.Matrix.hstack(*basis)
    pivots = list(frame.T.rref()[1])
    index = {s: j for j, s in enumerate(zero)}
    op = sp.zeros(len(zero))
    for col, state in enumerate(zero):
        for triple in ((0, 1, 2), (0, 3, 4)):
            for x, y, z in permutations(triple):
                sign = 1 if (x, y) in tuple(zip(triple, triple[1:] + triple[:1])) else -1
                for dx, dy in product((-1, 1), repeat=2):
                    ax = spins[x] - state[x] if dx == 1 else state[x]
                    ay = spins[y] - state[y] if dy == 1 else -state[y]
                    coeff = sign * ax * ay * (2 * state[z] - spins[z])
                    if not coeff:
                        continue
                    target = shift(shift(state, x, dx), y, dy)
                    # Nonzero shifts in total weight cancel in the scalar.
                    if sum(target) == middle:
                        op[index[target], col] += coeff
    image = op * frame
    restricted = frame[pivots, :].inv() * image[pivots, :]
    assert frame * restricted == image
    return restricted.charpoly().all_coeffs()


def grid_char(spins):
    """Polynomial of i times the positive-link model for 8T.

    Construct a rational diagonal similarity of the real symmetric
    matrix by propagating squared scale factors on each component.
    Check perfect-square consistency even off the spanning tree.
    """
    J, p, t, q, v = (F(d, 2) for d in spins)
    m, n = abs(t - p), abs(v - q)
    a, b, h = p + t + 1, q + v + 1, J + F(1, 2)
    labels = [(m + i, n + j) for i in range(int(a - m)) for j in range(int(b - n))
              if abs(m + i - n - j) <= J <= m + i + n + j]
    graph = {s: {} for s in labels}
    for ell, k in labels:
        u, d = ell + k, ell - k
        for prev, label, end, diff, side in (
            ((ell - 1, k), ell, a, m, d - F(1, 2)),
            ((ell, k - 1), k, b, n, d + F(1, 2)),
        ):
            if prev not in graph:
                continue
            link = (end**2 - label**2) * (label**2 - diff**2) / (4 * label**2 - 1)
            squared = 4 * link * (u - J) * (u + J + 1) * (h**2 - side**2)
            assert squared > 0
            graph[ell, k][prev] = graph[prev][ell, k] = squared
    matrix = sp.zeros(len(labels))
    scales = {}
    for root in labels:
        if root in scales:
            continue
        scales[root] = F(1)
        queue = deque([root])
        while queue:
            i = queue.popleft()
            for j, sq in graph[i].items():
                if j not in scales:
                    scales[j] = scales[i] / sq
                    queue.append(j)
                ratio = sq * scales[j] / scales[i]
                rational = F(isqrt(ratio.numerator), isqrt(ratio.denominator))
                assert rational**2 == ratio
                matrix[labels.index(i), labels.index(j)] = sp.Rational(rational)
    coeff = matrix.charpoly().all_coeffs()
    assert not any(coeff[1::2])
    return [(-1)**(k // 2) * val for k, val in enumerate(coeff)]


def sample():
    # Every common spin and every sorted outer quartet through 5/2,
    # then the two possible exceptional-spin orders and an equal-sum case.
    for j in range(1, 6):
        for quartet in combinations_with_replacement(range(1, 6), 4):
            spins = (j,) + quartet
            if sum(spins) % 2 == 0:
                yield spins
    yield (3, 4, 6, 2, 1)
    yield (3, 3, 5, 1, 2)
    yield (6, 3, 5, 1, 7)
    yield (6, 5, 7, 3, 1)


def test_spins():
    count = nontrivial = with_zero = 0
    for spins in sample():
        direct = spin_char(spins)
        grid = grid_char(spins)
        assert direct == grid, (spins, direct, grid)
        if any(direct[1:]):
            # A mistaken factor 4 in place of 8 rescales coefficient k by 2^(-k).
            assert direct != [val / sp.Integer(2)**k for k, val in enumerate(grid)]
        count += 1
        nontrivial += int(any(direct[1:]))
        with_zero += int(direct[-1] == 0 and any(direct[1:]))
        if spins == (2, 1, 1, 1, 1):
            assert direct == [1, 0, 64, 0]
        print("doubled spins", spins, "charpoly(8iT)", direct)
    print("Exact spectral matches", count, "nonzero operators", nontrivial,
          "nonzero with kernel", with_zero, "wrong scaling rejected", nontrivial)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The checks require Python assertions.")
    print("SymPy", sp.__version__)
    test_spins()

