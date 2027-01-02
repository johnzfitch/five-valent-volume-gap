# How the levels move when the spins change

A draft of 2 January 2027. No independent expert has read it, and there is no formal proof.

- *How the Levels Move When the Spins Change*, 18 pages: [`moving_levels.pdf`](moving_levels.pdf), source [`moving_levels.tex`](moving_levels.tex)

It belongs to [*The Sharp Gap with a Repeated Outer Spin*](../repeated_spin/README.md). The levels of a vertex are the positive eigenvalues of 8T at equal weights. If one could compare the levels of two vertices, one could pass from large spins to small ones.

- **Raising all four outer spins (Theorem 1.1).** The least level can go down if all four outer spins are raised by ½, even if the common spin and the largest outer spin together are smaller than the sum of the other three. There are five examples of this, proved with whole numbers. The first one has the outer spins 18, 18, 47/2, 47/2 and the common spin 35.
- **Raising two equal spins (Theorem 1.2).** Let A ≤ B ≤ C with 2C ≥ A + B + J and 12C + 18 ≥ 14B. Then every level goes up if C, C is replaced by C + 1, C + 1.
- **A continuous motion (Theorem 1.3).** If C + D is large, all levels go up with C and D, also for real values.
- **Between the spins (Theorems 1.6 and 1.7).** Let the common spin and one outer spin grow together and allow all real values. The eigenvalues then lie on the real or on the imaginary axis. At the allowed spins some of them can pass through zero. To first order their squares then grow linearly, and the speed is the square of a singular value of a small matrix.

**A conjecture (1.4).** If C + D ≥ A + B + J, every level goes up if C and D are both raised by one. There is no exception in more than 140,000 steps. If this is true, only the vertices with s₃ + s₄ ≤ s₁ + s₂ + J + 1 are left for the sharp gap, where s₁ < s₂ < s₃ < s₄ are the outer spins (Proposition 1.5).

## The programs

`reversal.py` proves Theorem 1.1 with whole numbers. `passing.py` calculates the example of Section 6.5 with fractions. Both need only the standard library. The others are floating-point checks with NumPy, and no proof uses them.

| Program | What it does | Time | Output |
|---|---|---|---|
| [`reversal.py`](reversal.py) | the counts for Theorem 1.1 and the table of Section 3.2 | 5 s | [`reversal.txt`](reversal.txt) |
| [`passing.py`](passing.py) | a zero between two spins, for A = B = C = 2 | 1 s | [`passing.txt`](passing.txt) |
| [`moves.py`](moves.py) | compares the statements of the paper with direct calculations | 5 s | [`moves.txt`](moves.txt) |
| [`steps.py`](steps.py) | Conjecture 1.4 in a complete box and at random, and the vertices that it would leave | 2 min | [`steps.txt`](steps.txt) |
| [`figure.py`](figure.py) | the curves of Figure 1 | 1 s | |

```text
python -I -B reversal.py
```
