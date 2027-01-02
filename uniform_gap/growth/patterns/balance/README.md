# Two products balance at most once

A draft of 1 January 2027. No independent expert has read it, and there is no formal proof.

- *Two Products Balance at Most Once*, 18 pages: [`balance.pdf`](balance.pdf), source [`balance.tex`](balance.tex)

Let U, V, U', V' be independent gamma variables, and let X = UV − U'V'. The paper asks for which exponents m the mean of |X|^m with the sign of X is zero. Then the two products balance at m. The question comes from [*One State Too Many*](../exceptions/README.md). There an odd moment of this kind is zero if and only if the equations for a five-valent vertex leave one state too many.

- **At most once (Theorem 1.1).** If the two pairs of shapes are different, there is at most one balance exponent among all real m ≥ 0. The shapes must be at least one, or ½ ≤ v < 1, v' ≥ 1 and u' ≥ 5/2. This covers all shapes that come from spins.
- **Odd exponents (Theorem 1.2).** For odd m this is true for all positive shapes.
- **The moving zero (Theorem 1.3).** Add z to the first two shapes and subtract it from the other two. For each m there is exactly one balance point z. For odd m it moves in one direction, and the distance to its limit is only of the order 1/log m.
- **An explicit case (Theorem 1.4).** For the shapes (u, v; u − 2, v + 1) the balance exponent is (u² − (v + 3)u − 2v² + v + 2)/v.
- **Two ratios of Whittaker functions (Proposition 5.1).** They cross at most once.
- **A determinant with a shift (Theorem 8.1).** The shifted moment is the determinant of a small matrix that is linear in z.

The paper gives nothing new on the size of the volume gap. It says what the sporadic extra states are: at the exponent g the sign of the moment changes from that of the products of the shapes to that of their sums.

**Open.**

- Whether Theorem 1.1 is true for all positive shapes. It is, by [*Two Products at Every Shape*](../shapes/README.md).
- Whether there is a similar theorem for products of three variables.

## The program

The proofs do not use it.

```text
python -I -B balance.py
```

| Program | What it does | Output |
|---|---|---|
| [`balance.py`](balance.py) | The polynomials, the recurrence and the determinant with exact numbers, the odd zeros for random shapes, all pairs of integer shapes up to 12, the inequalities of the proof, and the limit. It needs NumPy, SciPy, SymPy and mpmath and takes about two minutes. | [`balance.txt`](balance.txt) |
