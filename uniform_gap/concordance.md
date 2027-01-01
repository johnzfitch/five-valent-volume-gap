# Old and new numbers, and what is proved in Lean

| | Paper | Put together from |
|---|---|---|
| 1 | [*A Uniform Volume Gap at Equal Weights*](house_style/equal_weight_gap.pdf) | keeps its numbers |
| 2 | [*The Sharp Five-Valent Gap at Common Spin One Half*](sharp/sharp.pdf) | keeps its numbers |
| 3 | [*Growth with the Common Spin*](common_spin/common_spin.pdf) | three drafts |
| 4 | [*The Square-Root Law*](square_root_law/square_root_law.pdf) | four drafts |
| 5 | [*One Phase for the Low Levels*](one_phase/one_phase.pdf) | seven drafts |
| 6 | [*Two Reflections at Fixed Common Spin*](growth/patterns/every-common-spin/reflections.pdf) | keeps its numbers |
| 7 | [*Hearing the Spins*](hearing/hearing.pdf) | two drafts |
| 8 | [*Waves at the Ends*](waves/waves.pdf) | two drafts |
| 9 | [*The Three Pairings on One State*](growth/patterns/three-pairings/pairings.pdf) | keeps its numbers |
| 10 | [*Prescribing the Mean up to the Boundary*](growth/patterns/boundary/boundary.pdf) | keeps its numbers |
| 11 | [*The Other Conserved Quantity*](growth/patterns/conserved/conserved.pdf) | a new draft |
| 12 | [*What the Three Pairings Measure*](growth/patterns/digammas/digammas.pdf) | a new draft |
| 13 | [*Low Levels at Fixed Common Spin*](growth/patterns/low-levels/low_levels.pdf) | a new draft |
| 14 | [*Which Frequencies Can the Mean See?*](growth/patterns/boundary-orders/orders.pdf) | a new draft |
| 15 | [*The Mirror Image of the Low Levels*](growth/patterns/mirror/mirror.pdf) | a new draft |
| 16 | [*One Equation in the Exponent*](growth/patterns/exponent/exponent.pdf) | a new draft |

Five of the papers were put together from eighteen drafts. The tables after the next section say where each section, statement and numbered equation of a draft is now. The drafts are still in their folders, and so are the programs, whose guides use the old numbers.

## Proved in Lean

The statements in this table are proved in Lean 4 with Mathlib. The proofs were written by Anthropic's Claude in December 2026. They have no `sorry`, take no computation as a hypothesis, and use only Lean's three standard axioms. [`lean/COVERAGE.md`](../lean/COVERAGE.md) goes through the papers statement by statement, with the lemmas, and uses the old numbers.

| Paper | Statement | Old number | Lean |
|---|---|---|---|
| 1 | Theorem 1.1 | | `uniform_gap` |
| 1 | Corollary 1.2 | | `volumes_accumulate_iff_halfspace`, `vertex_gap_iff_halfspace` |
| 2 | Theorem 1.1 | | `sharp_gap`, `sharpQ_strictMonoOn`, `sharp_gap_all` |
| 2 | Theorem 1.2 | | `phase_card`, `phase_quantisation`, `phase_count`, `phase_expansion`, `phase_limit` |
| 3 | Theorem 1.1 | *Sharp Slope*, Theorem 1.1 | `sharp_slope'`, `ray_slope'`, `three_spin_attained` |
| 3 | Theorem 1.2 | *Sharp Slope*, Theorem 1.2 | `finite_region_any_order` |
| 3 | Theorem 1.3 | *Lower Degrees*, Theorem 1.1 | `spin_growth_any_order` |
| 3 | Theorem 1.4 | *Lower Degrees*, Theorem 1.2 | `layer_cost`, `transfer_excess`, `two_mul_lt_diskMin`, `all_layers_limit`, `transition` |
| 3 | Theorem 1.5 | *Lower Degrees*, Theorem 1.3 | `simultaneous_extension_all` |
| 3 | Proposition 2.2 | *Three-Spin Limit*, Proposition 2.2 | `ray_nullity`, `finite_nullity` |
| 3 | Theorem 5.3 | *Sharp Slope*, Theorem 1.3 | `weighted_extension'` |
| 3 | Proposition 16.1, Theorem 16.2 | *Lower Degrees*, Proposition 5.1, Theorem 5.2 | `disk_minimiser`, `all_layers_limit`, `transition` |
| 3 | Proposition 19.1 | *Lower Degrees*, Proposition 8.1 | `disk_value_unconditional` |
| 3 | Theorem 20.1 | *Three-Spin Limit*, Theorem 7.1 | `symmetric_pencil` |
| 3 | Theorems A.1, B.1 | *Three-Spin Limit*, Theorems A.1, B.1 | `rank_away`, `rank_example`, `uz_invertible_iff`, `arithmetic_spectrum`, `uz_charpoly` |
| 4 | Theorem 1.1 | *Bounded Diameter*, Theorem 1.1 | `diameter_any_order` |
| 4 | Corollary 23.1, with lim sup in place of lim | *Half-Step Family*, Theorem 1.2 | `family_trial` |

The Lean proofs were written for the drafts. They prove the statements above, but they do not check every argument of the text.

- **Paper 3.** Lemma 5.2 now also covers C − B = 2 with B ≥ 43/2. That case is not in Lean, where the lemma has C − B ≥ 3. The Lean proof of Theorem 1.1 treats C − B = 2 for all B, by the argument of the first draft that the paper no longer has. Corollary 15.1 is in Lean in its two older forms, Proposition 8.1 and Theorem 9.1 of *The Sharp Slope on Every Fixed-Difference Ray*.
- **Paper 4.** That the limit in Corollary 23.1 exists is a case of Theorem 1.2. Theorem 1.2, Corollary 1.3 with the number 3.09, and the other results on the half-strip are not formalized. For J ∼ 2√j Lean has the weaker bound 3.137237 of the first draft (`family_number`).
- **Papers 5 to 16** have no formal proofs.

[`lean/FINDINGS.md`](../lean/FINDINGS.md) lists the passages that the Lean proofs do not follow.

## Growth with the Common Spin

[`common_spin/common_spin.pdf`](common_spin/common_spin.pdf)

### The Three-Spin Limit of the Five-Valent Volume Operator

[`chirality/chirality.pdf`](chirality/chirality.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 2 |
| Section 3 | Section 3 |
| Section 4 | Section 4 |
| Section 5 | Section 5.2 |
| Section 6 | Section 5 |
| Section 6.3 | Section 5.4 |
| Section 7 | Section 20 |
| Section 8 | Section 21 |
| Section 9 | Section 22 |
| Appendix A | Appendix A |
| Appendix B | Appendix B |
| Theorem 1.1 | part of Theorem 1.1, which holds for every triple |
| Lemma 2.1 | Lemma 2.1 |
| Proposition 2.2 | Proposition 2.2 |
| Lemma 3.1 | Lemma 3.1 |
| Proposition 3.2 | Proposition 3.2 |
| Lemma 4.1 | Lemma 4.1 |
| Proposition 4.2 | Proposition 4.2 |
| Proposition 5.1 | removed. Lemma 5.2 and the calculation in Section 5.4 cover this case |
| Proposition 6.1 | Proposition 5.1 |
| Lemma 6.2 | Lemma 5.2 |
| Theorem 7.1 | Theorem 20.1 |
| Theorem A.1 | Theorem A.1 |
| Theorem B.1 | Theorem B.1 |

Equations: (2.1) → (2.1), (2.2) → (2.2), (2.3) → (2.3), (2.4) → (2.4), (2.5) → (2.5), (2.6) → (2.6), (4.1) → (4.1), (4.2) → (4.2), (4.4) → (4.3), (4.5) → (4.4), (6.1) → (5.1), (7.1) → (20.1), (7.2) → (20.2), (7.3) → (20.3), (A.1) → (A.1), (B.1) → (B.1), (B.2) → (B.2).

No number any more: (4.3), (5.1), (5.2), (6.2).

The cases A² ≤ B and smallest spin at most 20 have no proof of their own any more, because Theorem 1.1 contains them.

### The Sharp Slope on Every Fixed-Difference Ray

[`slope/slope.pdf`](slope/slope.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 6 |
| Section 3 | Section 7 |
| Section 4 | Section 8 |
| Section 5 | Section 9 |
| Section 6 | Section 10 |
| Section 7 | Section 11 |
| Section 8 | Section 12.2 |
| Section 9 | Section 15 |
| Section 10 | Section 22 |
| Theorem 1.1 | Theorem 1.1 |
| Theorem 1.2 | Theorem 1.2 |
| Theorem 1.3 | Theorem 5.3 |
| Lemma 2.1 | Lemma 6.1 |
| Proposition 8.1 | Corollary 15.1 |
| Theorem 9.1 | Corollary 15.1 |

Equations: (1.1) → (5.2), (2.1) → (6.1), (2.2) → (6.2), (2.3) → (6.3), (3.1) → (7.1), (3.2) → (7.2), (3.3) → (7.3), (3.4) → (7.4), (3.5) → (7.5), (3.6) → (7.6), (3.7) → (7.7), (4.1) → (8.1), (4.2) → (8.2), (5.1) → (9.1), (5.2) → (9.2), (5.3) → (9.3), (5.4) → (9.4), (5.5) → (9.5), (5.6) → (9.6), (5.7) → (9.7), (5.8) → (9.8), (8.1) → (15.1), (8.2) → (12.7), (8.5) → (12.8).

No number any more: (7.1), (8.3), (8.4), (9.1), (9.2), (9.3), (9.4), (9.5).

The proofs of the two statements that are now Corollary 15.1 are replaced by Theorem 1.4.

### The Cost of Lower Degrees in the Five-Spin Problem

[`layers/layers.pdf`](layers/layers.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 12 |
| Section 3 | Section 13 |
| Section 4 | Section 14 |
| Section 5 | Section 16 |
| Section 6 | Section 17 |
| Section 6.2 | Section 17.2 |
| Section 6.3 | Section 17.3 |
| Section 7 | Section 18 |
| Section 8 | Section 19 |
| Section 9 | Section 21 |
| Section 10 | Section 22 |
| Theorem 1.1 | Theorem 1.3 |
| Theorem 1.2 | Theorem 1.4 |
| Theorem 1.3 | Theorem 1.5 |
| Lemma 2.1 | Lemma 12.1 |
| Proposition 5.1 | Proposition 16.1 |
| Theorem 5.2 | Theorem 16.2 |
| Proposition 8.1 | Proposition 19.1 |

Equations: (1.1) → (1.3), (1.2) → (1.4), (2.1) → (12.1), (2.2) → (12.2), (2.3) → (12.3), (2.4) → (12.4), (2.5) → (12.5), (2.6) → (12.6), (2.7) → (12.9), (3.1) → (13.1), (3.2) → (13.2), (3.3) → (13.3), (3.4) → (13.4), (3.5) → (13.5), (4.1) → (14.1), (4.2) → (14.2), (4.3) → (14.3), (4.4) → (14.4), (4.5) → (14.5), (4.6) → (14.6), (4.7) → (14.7), (4.8) → (14.8), (4.9) → (14.9), (4.10) → (14.10), (5.1) → (16.1), (6.1) → (17.1), (6.2) → (17.2), (6.3) → (17.3), (6.4) → (17.4), (6.5) → (17.5), (6.6) → (17.6), (6.7) → (17.7), (6.8) → (17.8), (6.9) → (17.9), (6.10) → (17.10), (6.11) → (17.11), (6.12) → (17.12), (6.13) → (17.13), (6.14) → (17.14), (7.1) → (18.1), (7.2) → (18.2), (7.3) → (18.3), (7.4) → (18.4), (7.5) → (18.5), (8.1) → (19.1), (8.2) → (19.2), (8.3) → (19.3).

## The Square-Root Law

[`square_root_law/square_root_law.pdf`](square_root_law/square_root_law.pdf)

### Square-Root Growth on the Half-Step Family

[`growth/growth.pdf`](growth/growth.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 2 |
| Section 3 | Section 13 |
| Section 4 | Section 3 |
| Section 5 | Section 4 |
| Section 6 | Section 5 |
| Section 7 | Section 6 |
| Section 8 | Section 7 |
| Section 9 | Section 13 |
| Section 10 | Section 23 |
| Section 11 | Section 25 |
| Theorem 1.1 | a case of Theorem 1.1, stated after it in Section 1 |
| Theorem 1.2 | Corollary 23.1 |
| Lemma 4.1 | Lemma 3.1 |
| Lemma 5.1 | Lemma 4.1 |
| Proposition 6.1 | Proposition 5.1 |
| Lemma 7.1 | Lemma 6.1 |
| Lemma 8.1 | Lemma 7.1 |

Equations: (1.1) → (1.1), (1.3) → (23.1), (2.1) → (2.3), (2.3) → (2.2), (2.4) → (2.5), (4.1) → (3.1), (4.2) → (3.2), (4.3) → (3.3), (5.1) → (4.1), (5.2) → (4.2), (5.3) → (4.3), (5.4) → (4.4), (5.5) → (4.5), (5.6) → (4.6), (5.7) → (4.7), (6.1) → (5.1), (6.2) → (5.2), (6.3) → (5.3), (6.4) → (5.4), (7.1) → (6.1), (7.2) → (6.2), (7.3) → (6.3), (7.4) → (6.4), (7.5) → (6.5), (7.6) → (6.6), (8.1) → (7.1), (8.2) → (7.2), (8.3) → (7.3).

No number any more: (1.2), (1.4), (2.2), (3.1), (3.2), (10.1).

The number 3.137237 and its trial function are only mentioned, because the bound 3.09 is better.

### The Crossover for Four Spins of Bounded Diameter

[`growth/diameter.pdf`](growth/diameter.pdf)

| There | Here |
|---|---|
| Section 1 | Section 2 |
| Section 2 | Section 8 |
| Section 3 | Section 9 |
| Section 4 | Section 10 |
| Section 5 | Section 11 |
| Section 6 | Section 12 |
| Section 7 | Section 12.4 |
| Section 8 | Section 25 |
| Theorem 1.1 | Theorem 1.1 |
| Lemma 2.1 | Lemma 8.1 |
| Lemma 5.1 | Lemma 11.1 |
| Lemma 5.2 | Lemma 11.2 |

Equations: (1.1) → (2.1), (1.2) → (2.4), (1.3) → (2.6), (2.1) → (8.1), (2.2) → (8.2), (2.3) → (8.3), (2.4) → (8.4), (2.5) → (8.5), (2.6) → (8.6), (2.7) → (8.7), (3.1) → (9.1), (4.1) → (10.1), (4.2) → (10.2), (4.3) → (10.3), (4.4) → (10.4), (6.1) → (12.1).

### The Spectrum on the Half-Strip

[`growth/strip/strip.pdf`](growth/strip/strip.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 2 |
| Section 3 | Section 14 |
| Section 4 | Section 15 |
| Section 5 | Section 16 |
| Section 6 | Section 17 |
| Section 7 | Section 18 |
| Section 8 | Section 22 |
| Section 9 | Section 23 |
| Section 10 | Section 25 |
| Theorem 1.1 | Corollary 1.3 |
| Lemma 2.1 | a case of Lemma 13.1 |
| Lemma 3.1 | Lemma 14.2 |
| Proposition 3.2 | Proposition 14.3 |
| Lemma 4.1 | Lemma 15.1 |
| Lemma 5.1 | Lemma 16.1 |
| Lemma 6.1 | Lemma 17.1 |
| Lemma 7.1 | Lemma 18.1 |
| Theorem 8.1 | Corollary 22.2 |
| Corollary 8.2 | Corollary 22.3 |
| Proposition 9.1 | Proposition 23.2 |

Equations: (1.1) → (1.5), (1.4) → (1.6), (3.1) → (14.1), (3.2) → (14.2), (4.1) → (15.1), (4.2) → (15.2), (4.3) → (15.3), (5.1) → (16.1), (6.1) → (17.1), (6.2) → (17.2), (7.1) → (18.1), (9.1) → (23.2).

No number any more: (1.2), (1.3), (2.1), (2.2), (2.3).

The limits of all levels are a case of Theorem 1.2.

### Four Outer Spins at Fixed Differences

[`growth/patterns/patterns.pdf`](growth/patterns/patterns.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 2 |
| Section 3 | Section 19 |
| Section 4 | Section 20 |
| Section 5 | Section 21 |
| Section 6 | Section 22 |
| Section 7 | Section 25 |
| Theorem 1.1 | Theorem 1.2 |
| Lemma 2.1 | Lemma 13.1 |
| Lemma 3.1 | Lemma 19.1 |
| Lemma 4.1 | Lemma 20.1 |
| Proposition 5.1 | Proposition 21.1 |
| Theorem 6.1 | Theorem 22.1 |

Equations: (1.1) → (1.3), (1.2) → (1.4), (2.2) → (13.1), (2.3) → (13.2), (3.1) → (19.1), (3.2) → (19.2), (4.1) → (20.1), (5.1) → (21.1).

No number any more: (2.1).

The second proof that the dimension of the kernel does not change in the limit is only mentioned, after Theorem 22.1.

## One Phase for the Low Levels

[`one_phase/one_phase.pdf`](one_phase/one_phase.pdf)

### Which Angular Modes Reach the Far End?

[`growth/strip/modes.pdf`](growth/strip/modes.pdf)

| There | Here |
|---|---|
| Section 1 | Section 2 |
| Section 2 | Section 4 |
| Section 3 | Section 5 |
| Section 4 | Section 5 |
| Section 5 | Section 2.1 |
| Section 6 | Section 23 |
| Theorem 1.1 | Corollary 2.2 |
| Lemma 2.1 | Lemma 4.1 |
| Lemma 3.1 | a case of the mass bounds in Section 5 |
| Lemma 3.2 | the paragraph on the right trace in Section 5 |

Equations: (1.2) → (2.3), (1.3) → (2.8), (1.4) → (2.9), (1.5) → (2.4), (2.2) → (4.2).

No number any more: (1.1), (2.1), (3.1), (3.2), (3.3), (3.4), (4.1), (4.2), (4.3).

The list is a case of Theorem 2.1, so its separate proof is gone.

### Harmonic Numbers in the Five-Spin Gap

[`growth/strip/harmonic.pdf`](growth/strip/harmonic.pdf)

| There | Here |
|---|---|
| Section 1 | Section 11.1 |
| Section 2 | removed |
| Section 3 | removed |
| Section 4 | removed |
| Section 5 | removed |
| Section 6 | Section 23 |
| Theorem 1.1 | Corollary 11.2 |
| Proposition 2.1 | removed |

Equations: (1.1) → (11.5), (1.3) → (11.6).

No number any more: (1.2), (2.1), (2.2), (2.3), (2.4), (2.5), (2.6), (2.7), (2.8), (2.9), (3.1), (3.2), (4.1), (4.2), (5.1), (5.2).

The proof with Laguerre polynomials and a flux is removed. The theorem now follows from Theorem 1.1, in Section 11.1.

### Which End Is Free?

[`growth/patterns/ends.pdf`](growth/patterns/ends.pdf)

| There | Here |
|---|---|
| Section 1 | Section 2 |
| Section 2 | Section 3 |
| Section 3 | Section 4 |
| Section 4 | Section 5 |
| Section 5 | Section 6 |
| Section 6 | Section 22 |
| Section 7 | Section 23 |
| Theorem 1.1 | Theorem 2.1 |
| Lemma 2.1 | Lemma 3.1 |
| Lemma 3.1 | Lemma 4.2 |

Equations: (1.1) → (2.1), (1.2) → (2.2), (1.3) → (2.5), (1.4) → (1.7), (1.5) → (2.6), (1.6) → (2.7), (2.1) → (1.2), (2.2) → (3.1), (3.1) → (4.1), (3.2) → (4.3), (4.1) → (5.1), (4.2) → (5.2).

### Three Harmonic Numbers

[`growth/patterns/three.pdf`](growth/patterns/three.pdf)

| There | Here |
|---|---|
| Section 1 | Section 11.1 |
| Section 2 | Section 11.1 |
| Section 3 | removed |
| Section 4 | removed |
| Section 5 | removed |
| Section 6 | removed |
| Section 7 | Section 11.1 |
| Section 8 | Section 23 |
| Theorem 1.1 | Corollary 1.2 |
| Corollary 1.2 | Corollary 11.1 |
| Corollary 1.3 | Corollary 11.3 |
| Lemma 2.1 | removed |
| Proposition 3.1 | removed |
| Theorem 7.1 | Corollary 1.2 |
| Corollary 7.2 | Corollary 11.4 |

Equations: (1.2) → (1.8), (1.3) → (11.7).

No number any more: (1.1), (2.1), (2.2), (2.3), (2.4), (2.5), (3.1), (3.2), (3.3), (3.4), (3.5), (3.6), (4.1), (5.1), (5.2), (5.3), (5.4), (6.1), (7.1), (7.2).

The proof by masses is removed. The theorem now follows from Theorem 1.1, in Section 11.1. The paper *Waves at the Ends* computes the masses for every frequency.

### One Equation for the Five-Spin Strip

[`growth/patterns/phase/phase.pdf`](growth/patterns/phase/phase.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 7 |
| Section 3 | Section 8 |
| Section 4 | Section 9 |
| Section 5 | Section 10 |
| Section 6 | Section 11 |
| Section 7 | Section 23 |
| Theorem 1.1 | Theorem 1.1 |
| Lemma 2.1 | Lemma 7.1 |
| Proposition 2.2 | Proposition 7.2 |
| Lemma 3.1 | Lemma 8.1 |
| Lemma 4.1 | Lemma 9.1 |
| Corollary 6.1 | Corollary 11.5 |

Equations: (1.1) → (1.4), (1.2) → (1.5), (1.3) → (1.6), (2.1) → (1.1), (2.2) → (7.1), (2.3) → (7.2), (2.4) → (7.3), (2.5) → (7.4), (3.1) → (8.1), (4.1) → (9.1), (4.2) → (9.2), (4.3) → (9.3), (4.4) → (9.4), (4.5) → (9.5), (4.6) → (9.6), (5.1) → (10.1), (6.1) → (11.8).

### Completeness of Separation

[`growth/patterns/phase/complete.pdf`](growth/patterns/phase/complete.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 12 |
| Section 3 | Section 13 |
| Section 4 | Section 14 |
| Section 5 | Section 15 |
| Section 6 | Section 16 |
| Section 7 | Section 23 |
| Theorem 1.1 | Theorem 1.3 |
| Proposition 2.1 | Proposition 12.1 |
| Lemma 4.1 | Lemma 14.1 |

Equations: (1.1) → (1.3), (1.2) → (12.1), (2.1) → (12.2), (3.1) → (13.1), (3.2) → (13.2), (3.3) → (13.3), (3.4) → (13.4), (3.5) → (13.5), (4.1) → (14.1), (4.2) → (14.2), (4.3) → (14.3), (4.4) → (14.4), (4.5) → (14.5), (5.1) → (15.1), (5.2) → (15.2), (5.3) → (15.3), (5.4) → (15.4), (5.5) → (15.5), (5.6) → (15.6).

### A Crossing at the Bottom of the Strip

[`growth/patterns/phase/crossing.pdf`](growth/patterns/phase/crossing.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1.5 |
| Section 2 | Section 17 |
| Section 3 | Section 18 |
| Section 4 | Section 19 |
| Section 5 | Section 20 |
| Section 6 | Section 21 |
| Section 7 | Section 23 |
| Theorem 1.1 | Theorem 1.4 |
| Lemma 2.1 | Lemma 17.1 |
| Lemma 3.1 | Lemma 18.1 |

Equations: (2.1) → (17.1), (2.2) → (17.2), (2.3) → (17.3), (3.1) → (18.1), (3.2) → (18.2), (3.3) → (18.3), (3.4) → (18.4), (4.1) → (19.1).

## Hearing the Spins

[`hearing/hearing.pdf`](hearing/hearing.pdf)

### Hearing the Four Outer Spins

[`growth/patterns/phase/inverse.pdf`](growth/patterns/phase/inverse.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 5 |
| Section 3 | Section 6 |
| Section 4 | Section 7 |
| Section 5 | Section 8 |
| Section 6 | Section 9 |
| Section 7 | Section 10 |
| Section 8 | Section 11 |
| Theorem 1.1 | Theorem 1.1 |
| Theorem 3.1 | Theorem 6.1 |
| Proposition 4.1 | Proposition 7.1 |
| Theorem 5.1 | Theorem 8.1 |

Equations: (1.1) → (1.1), (2.1) → (5.1), (2.2) → (5.2), (2.3) → (5.3), (2.4) → (5.4), (3.1) → (6.1), (3.2) → (6.2), (3.3) → (6.3), (3.4) → (6.4), (4.1) → (7.1), (4.2) → (7.2), (4.3) → (7.3), (5.1) → (8.1), (5.2) → (8.2), (5.3) → (8.3).

No number any more: (6.1).

The argument with the poles of the continued phase is replaced by Theorem 1.2.

### Six Coefficients of One Level

[`growth/patterns/waves/six.pdf`](growth/patterns/waves/six.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 2 |
| Section 3 | Section 3 |
| Section 4 | Section 4 |
| Section 5 | Section 11 |
| Theorem 1.1 | Theorem 2.1 |
| Theorem 1.2 | Theorem 1.2 |
| Lemma 4.1 | Lemma 4.1 |

Equations: (1.1) → (1.2), (1.2) → (2.3), (1.3) → (2.4), (1.4) → (1.3), (2.1) → (2.2), (2.2) → (2.5), (2.3) → (2.6), (2.4) → (2.7).

## Waves at the Ends

[`waves/waves.pdf`](waves/waves.pdf)

### Which Wave at Zero?

[`growth/patterns/waves/masses.pdf`](growth/patterns/waves/masses.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 2 |
| Section 3 | Section 3 |
| Section 4 | Section 4 |
| Section 5 | Section 5 |
| Section 6 | Section 6 |
| Section 7 | Section 7 |
| Section 8 | Section 16 |
| Theorem 1.1 | Theorem 1.1 |
| Theorem 1.2 | Theorem 1.2 |
| Theorem 6.1 | Theorem 6.1 |

Equations: (1.1) → (1.1), (1.2) → (1.2), (1.3) → (1.3), (1.4) → (1.4), (1.5) → (1.5), (1.6) → (1.6), (2.1) → (2.1), (2.2) → (2.2), (2.3) → (2.3), (3.1) → (3.1), (4.1) → (4.1), (6.1) → (6.1), (6.2) → (6.2), (6.3) → (6.3), (6.4) → (6.4), (7.1) → (7.1), (7.2) → (7.2).

No number any more: (4.2).

### All the Waves of One End

[`growth/patterns/waves/transform.pdf`](growth/patterns/waves/transform.pdf)

| There | Here |
|---|---|
| Section 1 | Section 1 |
| Section 2 | Section 8 |
| Section 3 | Section 9 |
| Section 4 | Section 10 |
| Section 5 | Section 11 |
| Section 6 | Section 12 |
| Section 7 | Section 13 |
| Section 8 | Section 14 |
| Section 9 | Section 15 |
| Section 10 | Section 16 |
| Theorem 1.1 | Theorem 1.3 |
| Theorem 1.2 | Theorem 1.4 |
| Lemma 3.1 | Lemma 9.1 |
| Lemma 4.1 | Lemma 10.1 |
| Theorem 8.1 | Theorem 14.1 |

Equations: (2.1) → (4.2), (2.2) → (8.1), (2.3) → (8.2), (3.1) → (9.1), (4.1) → (10.1), (5.1) → (11.1), (6.1) → (12.1), (7.1) → (13.1), (8.1) → (14.1), (8.2) → (14.2), (8.3) → (14.3).

No number any more: (1.1).
