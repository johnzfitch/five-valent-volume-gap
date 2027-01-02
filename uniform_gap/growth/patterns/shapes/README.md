# Two products at every shape

A draft of 2 January 2027. No independent expert has read it, and there is no formal proof.

- *Two Products at Every Shape*, 16 pages: [`shapes.pdf`](shapes.pdf), source [`shapes.tex`](shapes.tex)

It continues [*Two Products Balance at Most Once*](../balance/README.md). Let U, V, U', V' be independent gamma variables with the shapes u, v, u', v', and let X = UV − U'V'. The signed moment at the exponent m is the mean of |X|^m with the sign of X. Where it is zero, the two products balance.

- **Every shape (Theorem 1.1).** If the two pairs of shapes are different, there is at most one balance exponent among all m for which the mean converges. This holds for all positive shapes, and also for negative m. The earlier paper needed shapes that are not too small, and m ≥ 0.
- **One minimum at most (Theorem 1.2).** As a function of m, the ratio of the positive and the negative part increases, or it has exactly one stationary point. That is a minimum, and the value there is less than one. This is for the case that one pair contains the largest and the smallest shape and also has the larger sum. If the sums are equal, the ratio is monotone (Proposition 6.1).
- **The zero in motion (Theorem 1.3).** Add z to the first two shapes and subtract it from the other two. For each m there is exactly one balance point z. As m grows it moves in one direction, and its speed is never zero.
- **An exponent with sines (Theorem 1.4).** At m = 1 − (u + v + u' + v') the ratio is sin πu sin πv / (sin πu' sin πv'), if u + u' < 1. So for the shapes 3/10, 1/10; 1/6, 1/6 the products balance at m = 4/15.
- **Why the pairs matter (Proposition 9.1).** The kernel in the earlier paper can change its sign twice, for other shapes than those allowed there. So the proof had to pair the variables in another way.

The paper gives nothing new on the size of the volume gap.

**Open.**

- How many changes of sign the kernel of the earlier paper can have.
- Whether there is a formula for the left end of the moving zero if v + v' > 1.

## The program

Only Proposition 9.1 uses it, and that part is done with exact fractions.

```text
python -I -B shapes.py
```

| Program | What it does | Output |
|---|---|---|
| [`shapes.py`](shapes.py) | The identities of the proofs, the certificate for Proposition 9.1, and tests of all theorems with random shapes. It needs SymPy and mpmath and takes about five minutes. | [`shapes.txt`](shapes.txt) |
