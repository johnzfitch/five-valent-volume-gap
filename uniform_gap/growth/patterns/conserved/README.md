# The other conserved quantity

A draft of 31 December 2026. No independent expert has read it. All four theorems are proved in Lean 4. [The table](../../../statements.md#the-other-conserved-quantity) has the name of each Lean theorem.

- *The Other Conserved Quantity*, 13 pages: [`conserved.pdf`](conserved.pdf), source [`conserved.tex`](conserved.tex)

T is the equal-weight operator with common spin J and outer spins j₂, j₃, j₄, j₅. The paper reads the four outer spins as the sites of a ring. Such rings are well known as integrable spin chains, and T turns out to be one of their conserved quantities. So there are others.

**The finite part.** It holds for all spins and uses no estimate.

- **A second conserved quantity (Theorem 1.1).** Q = (J₂·J₃)(J₄·J₅) − (J₂·J₄)(J₃·J₅) + (J₂·J₅)(J₃·J₄) commutes with T. Both are coefficients of one polynomial.
- **A third one for four equal outer spins (Theorem 1.2).** Write l₂₃ for the spin of the pair 2, 3, and so on, and ψ for the digamma function. Then ψ(1 + l₂₃) + ψ(1 + l₃₄) + ψ(1 + l₄₅) + ψ(1 + l₅₂) commutes with T and Q. None of the four terms does in general, only the sum. This is a known property of these chains, and the paper has a short proof.

**What they show on low levels.** Fix J and the differences of the outer spins, let B, the second smallest one, grow, and put M = 2B + 1. A low level has an angular weight r and a small frequency p. T alone shows only their product.

| Operator | What it shows on one level |
|---|---|
| T | the product 2rp |
| Q | the difference r² − p² |
| the digamma sum, for equal outer spins | 2 log M + 2 Re ψ((1 + r + ip)/2) |

The errors are negative powers of M (Theorems 1.3 and 1.4). For J = 1 and four equal outer spins, [*One Equation in the Exponent*](../exponent/README.md) has T and the digamma sum to every order.

**An example.** For J = 3/2 and outer spins B, B, B − ½, B + 1, two neighbouring levels of T change their order between B = 178,425 and 178,426. Q tells which is which, since one has r = ½ and the other r = 3/2. These are numbers and not a proof.

**A relative in particle physics.** Braun, Derkachov, Korchemsky and Manashov found a rule of the same form for three quarks in 1999. Section 8 compares the two problems. Neither rule follows from the other as far as we can see.

The part on low levels uses [*What the Three Pairings Measure*](../digammas/digammas.pdf) and the results on which that paper rests. The finite part stands alone.

**Since answered.** Every joint eigenvalue of T and Q has exactly one polynomial solution of the Baxter equation, and the joint eigenspaces are lines. This is Proposition 2.2 of [*Moving One Spin Around the Other Three*](../moving/README.md).

**Open.**

- What replaces the digamma sum when the outer spins are not equal.

## The programs

No proof depends on a computation.

```text
python -I -B links.py
python -I -B charges.py
```

| Program | What it does | Output |
|---|---|---|
| [`links.py`](links.py) | The commutator of T and Q from their matrix elements on 1537 grids, in exact arithmetic. It needs only the standard library. | [`links.txt`](links.txt) |
| [`charges.py`](charges.py) | All claims on matrices that do not use these matrix elements, the Baxter equation, and the example, in floating point. It needs NumPy and SciPy and takes about ten minutes. | [`charges.txt`](charges.txt) |
