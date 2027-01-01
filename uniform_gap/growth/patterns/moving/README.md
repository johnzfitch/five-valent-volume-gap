# Moving one spin around the other three

A draft of 31 December 2026. No independent expert has read it, and there is no formal proof.

- *Moving One Spin Around the Other Three*, 34 pages: [`moving.pdf`](moving.pdf), source [`moving.tex`](moving.tex)

Put the four outer spins a, b, c, d on a ring and move a past b, c and d. The order is then the same ring again. This move commutes with the equal-weight operator T and with the second conserved operator Q of [*The Other Conserved Quantity*](../conserved/README.md). So it has a phase on every common eigenstate. The paper computes the phase from the eigenvalues θ of T and ρ of Q.

- **Common spin one (Theorem 1.1).** The phase is a product of three explicit unit numbers, one for each way to pair the four spins. It holds for all outer spins and all nonzero levels.
- **Every integral common spin J (Theorem 1.2).** The phase for moving two spins is the quotient of a determinant and its complex conjugate. The determinant has the size J, whatever the outer spins are, and its entries contain only θ and ρ.
- **Why this works (Theorem 1.3).** Split the common spin into 2J spinors and let half of them pass the pair a, c or the pair c, b. The determinant is the inner product of the two vectors that result.
- **What a zero means (Theorem 1.4).** Neither of the two vectors is ever zero, and the theorem has their exact lengths in every channel. So the determinant is zero only where they are at right angles. Each channel alone still has the right phase.
- **How often this happens (Theorem 1.5).** If the sums of the Casimir numbers of the pairs a, b and c, d are different, then at most J(J − 1)/2 states are lost, for any size. This is sharp for J = 2 and J = 3. In this case, for large spins with fixed differences, the lost states lie in the kernel of T, or they are rare and sit near known frequencies.

For large spins Theorem 1.2 gives a formula for the phase that no longer contains J (Corollary 1.6).

[*What One Direction Remembers*](../direction/README.md) and [*The Last Condition*](../condition/README.md) continue this paper.

**Related results.** The change of the pairing of four spins goes back to Racah. The polynomial solutions in the proof are those of Baxter's equation for a ring of four unequal spins. Section 1 has the references.

**Open.**

- Whether the bound J(J − 1)/2 is reached for J > 3.
- Whether the lost states with equal pair sums and different pairs come back for infinitely many spins. Only two examples are known, both at J = 3.
- For equal pairs, whether a state outside the kernel is lost only if it has the wrong sign. This held in all cases that were computed.
- A formula of this size for half-odd J.

## The program

No proof depends on a computation.

```text
python -I -B moving.py
```

| Program | What it does | Output |
|---|---|---|
| [`moving.py`](moving.py) | All theorems on matrices built from spin matrices, in floating point, with an index for each of the 2J spinors, and three identities of polynomials in exact arithmetic. It uses `spins.py` from [`measure`](../measure/README.md), needs NumPy and SymPy, and takes about 20 seconds. | [`moving.txt`](moving.txt) |
