"""Compare the two pencils with direct angular-momentum matrices.

Requires SymPy. Spin labels passed to spin_char are doubled.
The shift and spin_char functions are from the uniform-gap paper's
verify.py and are included here to keep this file self-contained.
"""
from itertools import permutations, product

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


def string_char(d, m):
    """Polynomial of 8iT predicted by the companion paper, zeros included."""
    p = m + 1
    diag, mass = [], []
    for i in range(1, p):
        x = sp.Integer(i)
        if d == 1:
            diag.append(1/x + 1/(p-x))
            mass.append(1/x - 1/(p+x))
        else:
            diag.append(1/x + x/(p**2-x**2))
            mass.append((1/x + 1/(x+1))/2)
    delta = sp.eye(m)
    for i in range(1, m):
        delta[i, i-1] = -1
    K = delta.T * sp.diag(*(1/v for v in diag)) * delta
    A = (2*d*p)**2 * sp.diag(*(1/v for v in mass)) * K
    # Each squared eigenvalue a>0 gives a pair with factor X^2+a.
    coeff = (-A).charpoly().all_coeffs()
    out = [0]*(2*m+1)
    out[::2] = coeff
    return out + [0]*((d-1)*m)


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled.")
    for d in [1, 2]:
        for m in range(2, 6):
            spins = (d, m+d-2, m, m, m)
            trial = string_char(d, m)
            exact = spin_char(spins)
            assert trial == exact, (spins, exact, trial)
            print("d", d, "M", m, "spin and pencil coefficients", trial)
    print("All eight full characteristic polynomials agree.")


if __name__ == "__main__":
    main()
