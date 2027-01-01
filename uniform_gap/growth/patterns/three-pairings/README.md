# The three pairings on one state

A draft of 31 December 2026. No independent expert has read it. Theorem 1.1 is proved in Lean 4. These files are not public yet, and [the table](../../../statements.md#the-three-pairings-on-one-state) says what they cover.

- *The Three Pairings on One State*, 12 pages: [`pairings.pdf`](pairings.pdf), source [`pairings.tex`](pairings.tex)

T is the equal-weight operator with common spin J and outer spins j₂, j₃, j₄, j₅. The four outer spins can be paired in three ways: 23 with 45, 34 with 52, and 24 with 35. Write l₂₃ for the spin of the pair 2, 3, and so on. Fix J and the differences of the outer spins, let B, the second smallest one, grow, and put M = 2B + 1.

**The theorem.** Take one eigenstate of 8T at a fixed positive level and measure the pair spins. In the limit one number t describes all six results. It is uniform between 0 and 1.

| Pairs | What has the size | Size |
|---|---|---|
| 23 and 45 | the pair spin | M^t |
| 34 and 52 | the pair spin | M^(1 − t) |
| 24 and 35 | what is missing from the largest possible pair spin | M^\|2t − 1\| |

This also holds for several measurements in a row, although the pair spins of different pairings do not commute. In one consequence the four long spins lie along one line on the scale of B, with alternating directions. A classical polyhedron with such area vectors has no volume.

**Why.** The known form of the low eigenvectors gives the first row. For the second row there is an inequality for three spins: a state cannot have a small l₂₃ and a small l₃₄ at once. The third row follows from the sum of the three pair Casimirs.

**What is left on the scale of one.** Section 7 finds this part from numbers. It is proved in the later paper [*What the Three Pairings Measure*](../digammas/digammas.pdf). Put ν = j₂ + j₄ − j₃ − j₅ and let r be the frequency of the level. On one state log(l₂₃ + ½) + log(l₃₄ + ½) − log M takes only the values in the limit ψ((1 + |ν + r|)/2) and ψ((1 + |ν − r|)/2), each half of the time, where ψ is the digamma function. For four equal outer spins and J = 1 this is −γ, so the product l₂₃ l₃₄ is close to 0.56 M. These are the sharp constants of the logarithmic uncertainty principle of Beckner, and they are also the terms that make up the harmonic numbers in Corollary 1.2 of [*One Phase for the Low Levels*](../../../one_phase/one_phase.pdf).

The paper uses the phase rule and the estimates of [*Two Reflections at Fixed Common Spin*](../every-common-spin/reflections.pdf).

**Open.**

- The same law when J grows with the outer spins.

## The programs

No proof depends on a computation. Both programs need NumPy and SciPy.

```text
python -I -B measure.py
python -I -B leftover.py
```

| Program | What it does | Output |
|---|---|---|
| [`measure.py`](measure.py) | All three pairings on the first level, for J = 1 and four equal spins up to 1024. It uses the grid formula in [`grid.py`](grid.py). | [`measure.txt`](measure.txt) |
| [`leftover.py`](leftover.py) | The same for unequal outer spins, with matrices from 6j symbols, and the numbers of Section 7. It takes about two minutes. | [`leftover.txt`](leftover.txt) |

`measure.py` was run on two machines. Only the last column, a rounding error, differs.
