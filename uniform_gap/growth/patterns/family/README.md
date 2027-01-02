# An infinite family of extra states

A draft of 2 January 2027. No independent expert has read it, and there is no formal proof.

- *An Infinite Family of Extra States*, 15 pages: [`family.pdf`](family.pdf), source [`family.tex`](family.tex)

It continues [*Every Extra State*](../every/README.md) and [*One State Too Many*](../exceptions/README.md). An extra state belongs to a common eigenvalue of two small tridiagonal matrices, one for each of two intervals between the outer spins. *Every Extra State* had a family that was found by a search. This paper proves it.

- **The family (Theorem 1.1).** For every odd g the outer spins d = (g + 6)/2, d + g, d + g + 2, d + g + 4 and the common spin g + 4 have exactly one extra state if d is left out. The space there has dimension five. For even g there is none. For g ≥ 3 both intervals have more than one point.
- **Two points in the second interval (Theorems 1.2 and 1.3).** A moment of four gamma variables decides. For g = 1 there are eight extra states of this kind, and for odd g from 3 to 101 only the member of the family.
- **Taking differences (Theorem 1.4).** On a section through the spins, taking differences leads to other spins. It removes one eigenvalue of the second matrix and keeps all eigenvalues of the first one, up to a shift.
- **A convex sum (Theorem 1.5).** A sum with alternating signs belongs to a convex function. This settles the sign of the number k in Theorem 1.4 of *One State Too Many*: it is always positive.

The paper gives nothing new on the size of the volume gap.

**Open.**

- Whether the member of the family is the only one of its kind for every odd g ≥ 3.
- Whether there are infinitely many extra states in which both intervals have more than two points.

## The programs

Both use only the standard library.

| Program | What it does | Time | Output |
|---|---|---|---|
| [`only.py`](only.py) | Theorem 1.3 for odd g from 3 to 101, with whole numbers. The proof uses it. `python -I -B only.py 41` stops at g = 41 and takes a few seconds. | 2 min | [`only.txt`](only.txt) |
| [`family.py`](family.py) | checks all statements of the paper with fractions. No proof uses it. | 40 s | [`family.txt`](family.txt) |

```text
python -I -B only.py 101
python -I -B family.py
```
