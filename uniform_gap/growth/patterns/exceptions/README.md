# One state too many

A draft of 1 January 2027. No independent expert has read it, and there is no formal proof.

- *One State Too Many*, 26 pages: [`exceptions.pdf`](exceptions.pdf), source [`exceptions.tex`](exceptions.tex)

It continues [*The Last Condition*](../condition/README.md). At most six polynomial equations give all pairs of eigenvalues of the equal-weight operator T and the second operator Q. As operators on the states of three outer spins a, b, c they annihilate every state of the vertex. Sometimes they also annihilate one state too many. The smallest example with five proper legs has the outer spins 2, 3, 3, 1 and the common spin 2. There the equations leave 14 states, and only 13 are true.

- **The true states are an image (Theorem 1.1).** Replace the fourth spin d by −d − 1 in the equations. The images of these operators, at most five, always span exactly the true states. This holds for every order of the spins.
- **Two spins and a zero (Theorem 1.2).** If d = a − 1, there is an extra state whenever a Clebsch–Gordan coefficient of the spins b and c vanishes. The algebra at this level has the dimension five, and it is given completely.
- **Three intervals (Theorem 1.3).** In a larger range one tridiagonal determinant decides.
- **An odd moment (Theorem 1.4).** If c = a + 1, this determinant is the mean of (UV − U′V′)^g for four independent gamma variables, with g = a − d. So there is no extra state of this kind for even g. For odd g the algebra always has the dimension five, and the number k in it is positive by [*An Infinite Family of Extra States*](../family/README.md).
- **Three families (Theorem 1.5).** One infinite family comes from an exchange of variables. Two more come from Pell's equation x² − 13y² = 36.

The paper gives nothing new on the size of the volume gap.

**Related results.** The zeros of Clebsch–Gordan coefficients have been studied for a long time, and Pell's equation is known there. Section 1 has the references.

**Open.**

- Whether there are zeros with g ≥ 5 outside the three families. There is none for b ≤ 165. The zeros with g = 3 are explained in [*Extra States in Rows*](../rows/README.md).
- Whether the algebra can be larger than five in Theorem 1.3. [*Every Extra State*](../every/README.md) has a criterion, and no example is known.
- What happens if the larger spins are in the other order, c > b + ½. There is an exception with even g there, with the outer spins 17/2, 8, 19/2, 13/2 and the common spin 3/2. [*Every Extra State*](../every/README.md) has a complete test for every order.
- What happens if the solution of Baxter's equation vanishes on the whole grid of c. There is then no exception, by [*Every Extra State*](../every/README.md).

## The program

One step of Theorem 1.5 is a symbolic computation, and the program does it. Everything else is a test.

```text
python -I -B exceptions.py
```

| Program | What it does | Output |
|---|---|---|
| [`exceptions.py`](exceptions.py) | All theorems on matrices built from spin matrices, with integers modulo a prime. Moments and zeros with exact fractions, and all zeros with b up to 165. It needs NumPy and SymPy and takes about two minutes. | [`exceptions.txt`](exceptions.txt) |
