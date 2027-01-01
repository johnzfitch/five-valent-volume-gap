# Low levels at fixed common spin

A draft of 31 December 2026. No independent expert has read it, and there is no formal proof.

- *Low Levels at Fixed Common Spin*, 27 pages: [`low_levels.pdf`](low_levels.pdf), source [`low_levels.tex`](low_levels.tex)

T is the equal-weight operator. Fix the common spin J and the differences of the four outer spins, and let the outer spins grow. Put A = ½(j₂ + j₃ + j₄ + j₅) + 1. A phase made of gamma functions gives a list of predictions 2rp. Here r runs over the weights J, J − 1, … > 0, and for each r there is a sequence of frequencies p.

- **Every fixed index (Theorem 1.1).** The i-th positive level of 4T/A is the i-th prediction, up to an error of the order A^(−1/4). For large spins it is simple.
- **Every bounded interval (Theorem 1.2).** Below a fixed bound there are about log A levels. Each of them belongs to one prediction, and the count is exact. Two levels with different r can come very close to each other. The [second conserved quantity](../conserved/README.md) then tells which level belongs to which r.
- **The eigenvectors (Proposition 11.1).** They are close to explicit waves. [*What the Three Pairings Measure*](../digammas/digammas.pdf) and [*The Other Conserved Quantity*](../conserved/conserved.pdf) use them in this form.

**Why the common spin enters twice.** Near each of its two ends the finite matrix has a limit with an exact solution. Both solutions come from one integral over the sphere. At one end one reads it in spherical harmonics, and at the other end in the angle between two directions. In both readings the same moment of one spherical harmonic appears, and it gives the gamma function of J.

**How it is related to *Two Reflections at Fixed Common Spin*.** [That paper](../every-common-spin/reflections.pdf) has another proof of Theorem 1.1, found independently. There the error is some negative power of A. This paper gives the power, the simple levels, the eigenvectors and the bounded intervals.

**The main error.** Let x, y, z be the three signed differences of two pair sums. For J = 1, (2T/A)² is p² − xyz/A, up to an error of the order A⁻². Section 12 found this from numbers. [*The Mirror Image of the Low Levels*](../mirror/README.md) proves it, with all further orders for J = 1 and the first correction for every J.

## The program

No proof depends on a computation.

```text
python -I -B levels.py
```

| Program | What it does | Output |
|---|---|---|
| [`levels.py`](levels.py) | The numbers of Section 12 and the data of Figure 1, in floating point. It uses `charges.py` from [`conserved`](../conserved/README.md), needs NumPy and SciPy, and takes about two minutes. At the largest size the last digits change from run to run, by rounding. | [`levels.txt`](levels.txt) |
