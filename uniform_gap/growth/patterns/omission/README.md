# Which spin to leave out

A draft of 1 January 2027. No independent expert has read it, and there is no formal proof.

- *Which Spin to Leave Out*, 21 pages: [`omission.pdf`](omission.pdf), source [`omission.tex`](omission.tex)

It continues [*One State Too Many*](../exceptions/README.md). At most six polynomial equations give all pairs of eigenvalues of the equal-weight operator T and the second operator Q. To read them as operators one leaves out one of the four outer spins and uses the states of the other three. Then the equations sometimes leave one state too many. This paper asks how that depends on the spin that is left out.

- **Only the smallest spin (Theorem 1.1).** An extra state can occur only if the spin that is left out is smaller than each of the other three. If one leaves out the largest spin, the equations always leave exactly the true states.
- **Away from T = 0 (Theorem 1.2).** Here even more is necessary. We know no extra state with T ≠ 0.
- **The next spin is one larger (Theorem 1.3).** In this case the extra states are now classified completely.
- **Four choices (Theorem 1.4).** At one level the four choices give spaces of the dimensions 5, 2, 1, 1, and the true state is found at a different depth.
- **Powers of two (Theorem 1.5).** If T = 0 and exactly two outer spins are integers, there is no extra state. Two matrices would need a common eigenvalue, but the exponent of two in the resultant is finite, and we compute it. It does not depend on three of the five spins.
- **The largest spin (Theorem 1.6).** If it is left out, the generalised eigenspaces have the dimension one or two.
- **An even moment (Theorem 1.7).** There are extra states of a new kind, with an even degree. For degree two there are exactly two. In the second one the spins are about 26,000. They come from the integral points of an elliptic curve.

The paper gives nothing new on the size of the volume gap.

**Related results.** At T = 0 the operator is a Heun operator for Hahn polynomials. Section 1 has the references.

**Open.**

- Whether there is an extra state with T ≠ 0.
- Whether there are more extra states of the new kind for degrees larger than two.

## The programs

Lemma 6.1 uses a list of integral points, which `points.py` computes. Everything else is a test.

```text
python -I -B omission.py
python -I -B points.py
```

| Program | What it does | Output |
|---|---|---|
| [`omission.py`](omission.py) | All theorems on matrices built from spin matrices, with integers modulo a prime. Determinants, resultants and zeros with exact numbers. It needs NumPy and SymPy and takes about five minutes. | [`omission.txt`](omission.txt) |
| [`points.py`](points.py) | The integral points of the elliptic curve, with proved generators. It needs SageMath. | [`points.txt`](points.txt) |
