# What the three pairings measure

A draft of 31 December 2026. No independent expert has read it. Theorems 1.1, 1.2 and 1.3 are proved in Lean 4. These files are not public yet, and [the table](../../../statements.md#what-the-three-pairings-measure) says what they cover.

- *What the Three Pairings Measure*, 39 pages: [`digammas.pdf`](digammas.pdf), source [`digammas.tex`](digammas.tex)

It continues [*The Three Pairings on One State*](../three-pairings/pairings.pdf) and proves the observation in Section 7 there. T is the equal-weight operator with common spin J and outer spins j₂, j₃, j₄, j₅. Write l₂₃ for the spin of the pair 2, 3, and so on. Fix J and the differences of the outer spins, let B, the second smallest one, grow, and put M = 2B + 1 and L = log M. On one low eigenstate each of log(1 + l₂₃) and log(1 + l₃₄) is spread out over a range of length L. Their sum is almost constant. The paper studies what is left,

D = log(1 + l₂₃) + log(1 + l₃₄) − L.

| Scale | What one finds |
|---|---|
| 1 | D takes two values, each with probability ½. They are ψ((1 + \|κ − r\|)/2) and ψ((1 + \|κ + r\|)/2), with the digamma function ψ, κ = j₂ + j₄ − j₃ − j₅ and the angular weight r of the level (Theorem 1.1). |
| 1/L² | Each value is the lower end of a sequence of levels at distances proportional to 1, 4, 9, …, like those of a particle in a box. The state has explicit probabilities for them (Theorem 1.2). |
| 1/L | The mean and the variance have corrections, which come from the smallest pair spins. For J = 1 and four equal outer spins they are given by two convergent series (Theorem 1.3). |

**All three pairings.** The same holds for each of the three ways to put one of the spins 2, 3, 4 in the middle. The three measurements also find the same level of the box on the same state (Sections 5 and 8).

**Why a digamma function.** Three of the four large spins behave like a particle in the plane, with l₂₃ as the distance from the origin and l₃₄ as the size of the momentum. The operator log|x| + log|ξ| is a digamma function of the angular momentum. The low states come arbitrarily close to equality in Beckner's logarithmic uncertainty principle, for their angular momentum.

**What it rests on.** Sections 3, 6 and 7 are about three large spins and need nothing about T. The results on the state use the phase rule for a fixed common spin and the form of the low eigenvectors. Section 2 states both. Their proofs are in [*Low Levels at Fixed Common Spin*](../low-levels/low_levels.pdf). An independent proof of the phase rule with a weaker error term is in [*Two Reflections at Fixed Common Spin*](../every-common-spin/reflections.pdf).

**The numbers.** All numbers in Section 10 move towards the limits, but many are still far from them, because the errors are only of the order 1/L. For the levels of the box there is a sharper test. If each level is a standing wave, its length and its momentum should be tied by one function for all levels and all sizes. They are, to good accuracy (Figure 2).

**Open.**

- The same questions when J grows with the outer spins.
- An error term for the levels of the box.

## The programs

No proof depends on a computation.

```text
python -I -B jacobi.py
python -I -B digammas.py
```

| Program | What it does | Output |
|---|---|---|
| [`jacobi.py`](jacobi.py) | The formulas of Lemma 7.3 against direct integration of the polynomials, in exact arithmetic. | [`jacobi.txt`](jacobi.txt) |
| [`digammas.py`](digammas.py) | The numbers of Section 10 from 6j symbols, in floating point. It uses `leftover.py` from [`three-pairings`](../three-pairings/README.md), needs NumPy and SciPy, and takes about ten minutes. | [`digammas.txt`](digammas.txt) |
