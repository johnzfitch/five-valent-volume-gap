# The mirror image of the low levels

A draft of 31 December 2026. No independent expert has read it, and there is no formal proof.

- *The Mirror Image of the Low Levels*, 24 pages: [`mirror.pdf`](mirror.pdf), source [`mirror.tex`](mirror.tex)

T is the equal-weight operator. Its common spin is J, and j₂, j₃, j₄, j₅ are the outer spins. Put A = ½(j₂ + j₃ + j₄ + j₅) + 1. Replace each outer spin by its mirror image about the mean, j ↦ A − 1 − j. The rule in [*Low Levels at Fixed Common Spin*](../low-levels/low_levels.pdf) gives the same predictions for both lists of spins. The levels themselves are different, and this paper says by how much.

Let x, y, z be the three signed differences of two pair sums. The mirror image keeps A and changes the signs of x, y and z, and so the sign of their product xyz.

- **An exact shift (Theorem 1.1).** For J = 1 the two lists of positive levels have the same length, and every level of (2T/A)² moves by the same number, 2xyz/A. This holds at every size, whenever the mirror image has no negative spin. An example: for the outer spins 6, 5, 4, 2 and 5/2, 7/2, 9/2, 13/2 the shift is −60/19 for all five levels.
- **Every order (Theorem 1.2).** For J = 1 and large spins, (2T/A)² is w² − xyz/A plus a series in 1/A². The phase that fixes w is also a series in 1/A². All coefficients are rational functions of w², and a program computes them exactly.
- **Every common spin (Theorem 1.3).** For J > 1 the levels move by different amounts. The paper has the first correction for every J. For large spins the sign of xyz alone decides to which side of the prediction a level goes, for every weight and every frequency.

This settles the observation in Section 12 of *Low Levels at Fixed Common Spin*.

**Related results.** The reflection of four spins about their mean is one of Regge's symmetries of the 6j symbol from 1959. Corrections to every order with one such phase are also known for anomalous dimensions in particle physics. Section 1 has the references.

**Open.**

- The second correction for J > 1.
- Whether the shift for J = 1 has an explanation that does not go through the matrix elements.

[*One Equation in the Exponent*](../exponent/README.md) continues this paper for four equal outer spins.

## The programs

No proof depends on a computation.

```text
python -I -B mirror.py
python -I -B orders.py
```

| Program | What it does | Output |
|---|---|---|
| [`mirror.py`](mirror.py) | The three theorems against finite matrices, and the data of Figure 1, in floating point. It uses `charges.py` from [`conserved`](../conserved/README.md) and `levels.py` from [`low-levels`](../low-levels/README.md), needs NumPy, SciPy, SymPy and mpmath, and takes about ten minutes. `mirror.py 5` runs only part 5. | [`mirror.txt`](mirror.txt) |
| [`orders.py`](orders.py) | The coefficients of Theorem 1.2 in exact arithmetic, through the third order. It needs SymPy and takes about ten seconds. | [`orders.txt`](orders.txt) |
