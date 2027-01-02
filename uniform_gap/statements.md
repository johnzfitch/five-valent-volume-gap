# Every statement, and what is proved in Lean

This table covers the thirty-two current papers. For every theorem, proposition, lemma and corollary it says whether Lean 4 has checked it, and under which name. The Lean proofs were written by Anthropic's Claude in December 2026. No independent expert has read the papers or the Lean statements.

- **Proved**: a Lean theorem says it, or something stronger, or the same in other words.
- **In part**: Lean has a part of it, and the note says which.
- **Another way**: the Lean proof of the main theorems does not use this step, so the step itself is not checked.
- **Not in Lean**: no formal proof.

Five of the papers were put together from eighteen drafts, and the Lean proofs were written for the [drafts](archive/README.md). For these papers the last column has the number in the draft, which the Lean files and [`lean/COVERAGE.md`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/COVERAGE.md) use. [`lean/FINDINGS.md`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FINDINGS.md) lists the passages that the Lean proofs do not follow. [`concordance.md`](concordance.md) has the old and new numbers of sections and equations too.

Thirteen papers have a Lean file of their own, in [`lean/Papers`](https://github.com/johnzfitch/five-valent-volume-gap/tree/main/lean/Papers). It states the theorems and corollaries under the numbers of the paper, and each one is closed by the theorem named here.

`statements.py` writes this page from [`statements.toml`](statements.toml) and the papers. It also writes `leanlinks.tex` in the folder of each of the thirteen papers, with the table near the end of the PDF. Its links lead to one fixed commit, the `commit` in `statements.toml`.

| Paper | Statements | Proved | In part | Another way | Not in Lean | Lean file |
|---|---|---|---|---|---|---|
| [*The Volume Gap at Five-Valent Vertices*](#the-volume-gap-at-five-valent-vertices) | 65 | 62 | 2 | 1 |  | [`Papers/LqgVolumeGap.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/LqgVolumeGap.lean) |
| [*A Uniform Volume Gap at Equal Weights*](#a-uniform-volume-gap-at-equal-weights) | 17 | 10 | 7 |  |  | [`Papers/EqualWeightGap.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/EqualWeightGap.lean) |
| [*The Sharp Five-Valent Gap at Common Spin One Half*](#the-sharp-five-valent-gap-at-common-spin-one-half) | 8 | 8 |  |  |  | [`Papers/Sharp.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Sharp.lean) |
| [*Growth with the Common Spin*](#growth-with-the-common-spin) | 24 | 22 | 1 | 1 |  | [`Papers/CommonSpin.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/CommonSpin.lean) |
| [*The Square-Root Law*](#the-square-root-law) | 27 | 13 | 2 | 12 |  | [`Papers/SquareRootLaw.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/SquareRootLaw.lean) |
| [*One Phase for the Low Levels*](#one-phase-for-the-low-levels) | 22 | 16 | 3 | 3 |  | [`Papers/OnePhase.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/OnePhase.lean) |
| [*Two Reflections at Fixed Common Spin*](#two-reflections-at-fixed-common-spin) | 4 | 3 | 1 |  |  | [`Papers/Reflections.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Reflections.lean) |
| [*Hearing the Spins*](#hearing-the-spins) | 7 | 7 |  |  |  | [`Papers/Hearing.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Hearing.lean) |
| [*Waves at the Ends*](#waves-at-the-ends) | 8 | 6 |  | 2 |  | [`Papers/Waves.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Waves.lean) |
| [*The Three Pairings on One State*](#the-three-pairings-on-one-state) | 5 | 2 | 2 | 1 |  | [`Papers/Pairings.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Pairings.lean) |
| [*Prescribing the Mean up to the Boundary*](#prescribing-the-mean-up-to-the-boundary) | 5 | 2 |  | 3 |  | [`Papers/Boundary.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Boundary.lean) |
| [*The Other Conserved Quantity*](#the-other-conserved-quantity) | 8 | 7 |  | 1 |  | [`Papers/Conserved.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Conserved.lean) |
| [*What the Three Pairings Measure*](#what-the-three-pairings-measure) | 25 | 7 | 1 | 15 | 2 | [`Papers/Digammas.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Digammas.lean) |
| [*Low Levels at Fixed Common Spin*](#low-levels-at-fixed-common-spin) | 14 |  |  |  | 14 |  |
| [*Which Frequencies Can the Mean See?*](#which-frequencies-can-the-mean-see) | 10 |  |  |  | 10 |  |
| [*The Mirror Image of the Low Levels*](#the-mirror-image-of-the-low-levels) | 6 |  |  |  | 6 |  |
| [*One Equation in the Exponent*](#one-equation-in-the-exponent) | 7 |  |  |  | 7 |  |
| [*What the Exponent Measures*](#what-the-exponent-measures) | 11 |  |  |  | 11 |  |
| [*Moving One Spin Around the Other Three*](#moving-one-spin-around-the-other-three) | 26 |  |  |  | 26 |  |
| [*What One Direction Remembers*](#what-one-direction-remembers) | 8 |  |  |  | 8 |  |
| [*The Last Condition*](#the-last-condition) | 13 |  |  |  | 13 |  |
| [*One State Too Many*](#one-state-too-many) | 15 |  |  |  | 15 |  |
| [*Logarithms at the Physical Boundary*](#logarithms-at-the-physical-boundary) | 7 |  |  |  | 7 |  |
| [*Which Spin to Leave Out*](#which-spin-to-leave-out) | 22 |  |  |  | 22 |  |
| [*Two Products Balance at Most Once*](#two-products-balance-at-most-once) | 16 |  |  |  | 16 |  |
| [*Extra States in Rows*](#extra-states-in-rows) | 10 |  |  |  | 10 |  |
| [*Every Extra State*](#every-extra-state) | 12 |  |  |  | 12 |  |
| [*Two Products at Every Shape*](#two-products-at-every-shape) | 14 |  |  |  | 14 |  |
| [*The Slope of the Boundary Determinant*](#the-slope-of-the-boundary-determinant) | 7 |  |  |  | 7 |  |
| [*The Sharp Gap with a Repeated Outer Spin*](#the-sharp-gap-with-a-repeated-outer-spin) | 30 |  |  |  | 30 |  |
| [*How the Levels Move When the Spins Change*](#how-the-levels-move-when-the-spins-change) | 10 |  |  |  | 10 |  |
| [*An Infinite Family of Extra States*](#an-infinite-family-of-extra-states) | 9 |  |  |  | 9 |  |
| **Together** | 472 | 165 | 19 | 39 | 249 | |

## The Volume Gap at Five-Valent Vertices

[PDF](../lqg_volume_gap.pdf), [guide](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/README.md), Lean: [`Papers/LqgVolumeGap.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/LqgVolumeGap.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Normal form | proved | [`normal_form`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/NormalForm.lean) |  |
| Theorem 1.2: The gap closes for unequal weights | proved | [`closing_tendsto`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_i`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_ii`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_ii_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean), [`vertex_gap_closes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean) |  |
| Theorem 1.3: The gap survives when the products do not compete | proved | [`one_product_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean), [`one_product_operator_eq_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean) |  |
| Theorem 1.4: The gap survives when they compete equally, on these classes | proved | [`equal_weight_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean), [`tone_closed`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean), [`closedCase_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean) | Case (a) has the better constant 4.5579607. |
| Theorem 3.1: Sharp four-valent law | proved | [`four_valent_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean), [`four_valent_operator_eq_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean) |  |
| Lemma 3.2: The Stark spectrum | proved | [`stark_hasEigenvalue_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/StarkSpectrum.lean), [`qmin_stark`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/StarkSpectrum.lean) |  |
| Lemma 3.3: Factorisation | proved | [`Sorted4.fourSq_eq`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/FourValent.lean) |  |
| Lemma 3.4: Site scaling | proved | [`jacobi_site_scaling`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Basic.lean), [`site_scaling`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Basic.lean) |  |
| Lemma 3.5: The multiplier | proved | [`Sorted4.multiplier_F`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/FourValent.lean) |  |
| Lemma 4.1: Relabelling | proved | [`moveMatrix_volumeQ`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/NormalFormRelabel.lean) |  |
| Proposition 4.2: Orbits | proved | [`card_chirotope`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SignOrbits.lean), [`chirotope_realised`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SignOrbits.lean), [`sign_orbits`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SignOrbits.lean) | The kernel does the count. |
| Lemma 4.3 | proved | [`collapse`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/NormalForm.lean) |  |
| Proposition 4.4: The grid | proved | [`operator_eq_grid`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/OperatorGrid.lean), [`gridMatrix_eq_zero_of_colour`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Grid.lean) |  |
| Proposition 4.5: Symmetry at equal weights | proved | [`equal_weight_formulas`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Permute.lean), [`gridMatrix_perm`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/OperatorGrid.lean), [`charpoly_perm`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Permute.lean) |  |
| Lemma 5.1: Even chains | proved | [`even_chain`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EvenChainSpectrum.lean), [`det_even_chain`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EvenChainSpectrum.lean) |  |
| Proposition 5.2: The chain | proved | [`closingMatrix_eq_jacobi`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean) |  |
| Theorem 5.3: Gap closing | proved | [`closing_tendsto`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_i`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_ii`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_ii_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Closing.lean), [`closing_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean), [`vertex_gap_closes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean) |  |
| Theorem 5.4: One triple product | proved | [`one_product_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean), [`one_product_operator_eq_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/VertexLaws.lean) |  |
| Theorem 6.1: The gap at equal weights | proved | [`equal_weight_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean), [`tone_closed`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean), [`closedCase_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean), [`five_halves_small`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeightsFive.lean), [`equal_weight_gap_small`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean), [`small_range`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SmallRange.lean) | Case (h) is a finite computation in the kernel. Case (a) has the better constant 4.5579607. |
| Theorem 6.2: Heron–Stark congruence | proved | [`heron_stark`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStark.lean) |  |
| Lemma 6.3: Scaling with kernels | in part | [`GapAtLeast.scale`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Basic.lean) | For symmetric matrices that join two colours, the form that the paper uses. |
| Lemma 6.4: The cost of the rescaling | proved | [`gap_two_sqrt_mu`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean), [`heronMu_lower`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean), [`heronMu_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean) |  |
| Theorem 6.5: Closed regions | proved | [`closed_region_mu`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean) |  |
| Lemma 6.6: One-sided Stark bound | proved | [`one_sided_stark`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStark.lean) |  |
| Theorem 6.7: Shifted Stark windows | proved | [`stark_window`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/StarkWindows.lean), [`stark_window_sharp`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/StarkWindows.lean) |  |
| Corollary 6.8: Ladders | proved | [`ladder_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/StarkWindows.lean), [`ladder_gap_mu`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkSharp.lean) |  |
| Lemma 6.9: Inner and outer pairs | proved | [`inner_outer_even`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean), [`inner_outer_odd`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean) |  |
| Theorem 6.10: The spin-$\frac12$ slice | proved | [`spin_half_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeightsHalf.lean) | With the larger sharp constant 4.5579607. |
| Proposition 6.11: The pencil at $j_1=1$ | proved | [`pencil_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SpinOne.lean) |  |
| Theorem 6.12: The slice $j_1=1$ | proved | [`spin_one_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SpinOne.lean), [`spin_one_gap_sqrt_two`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SpinOne.lean) | With 4√2 in place of 4.558. |
| Proposition 6.13: Zigzag structure | proved | [`zigzag_structure`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean), [`zBlock_gram_sub`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Grid.lean) |  |
| Theorem 6.14: The slice $j_1=\frac32$ | proved | [`three_halves_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean), [`three_halves_gap_twenty`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean) | The finite computations run in the kernel. They are not those of Appendix E. |
| Theorem 6.15: The slice $j_1=2$ | proved | [`spin_two_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean) | The finite computation runs in the kernel. It is not the one of Appendix F. |
| Theorem 7.1: Three-spin pencil | proved | [`pencil_forms`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Pencil.lean), [`pencilB_scalar`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Pencil.lean), [`pencilB_beta`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/PencilBeta.lean), [`pencil_spectrum`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Pencil.lean) |  |
| Theorem 7.2: The sharp slope | proved | [`slope_family`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SharpSlopeFamily.lean), [`qmin_slope_family_bounds`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SharpSlopeFamily.lean), [`slope_le`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SharpSlopeFamily.lean), [`uz_charpoly`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean) |  |
| Theorem 7.3: Linear law on three bounded legs | proved | [`bounded_legs_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean), [`bounded_legs_small`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/EqualWeights.lean) | The finite computation runs in the kernel. |
| Theorem 7.4: Sublinear growth in the largest spin | proved | [`qmin_growth_half`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LargestSpin.lean), [`qmin_growth_half_tendsto`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LargestSpin.lean), [`qmin_growth_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SecondFamily.lean) |  |
| Theorem 8.1: Factorial gap closing at valence six | proved | [`six_vertex`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/ValenceSix.lean), [`six_kernel`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/ValenceSix.lean), [`six_gap_closes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/ValenceSix.lean), [`six_bound_size`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/ValenceSix.lean) |  |
| Theorem 9.1: Rovelli–Smolin gap with a spin-$\frac12$ edge | proved | [`rovelli_smolin_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/RovelliSmolin.lean), [`giesel_thiemann_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/RovelliSmolin.lean) |  |
| Proposition 11.1: $T$ is a $J_x(s)$ ladder with a diagonal defect | proved | [`link_eq_ladder`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SuTwoLadder.lean), [`ladder_defect`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SuTwoLadder.lean) |  |
| Theorem 11.2: The su(2) ladder without defect | proved | [`su_two_ladder_split`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LadderSplit.lean), [`su_two_ladder_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LadderSplit.lean), [`ladderBlock_singularValues_mono`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LadderSplit.lean), [`ladderChain_bottom`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LadderSplit.lean), [`su_two_ladder_sharp`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/LadderSplit.lean) |  |
| Lemma B.1: End weights | in part | [`stark_basis`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/HeronStarkEnds.lean) | In the form in which the paper uses it. |
| Lemma B.2: Window identity | another way | [`rail_dichotomy`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/StarkWindowsLadder.lean) | Another argument, which also covers half-integer j. |
| Lemma C.1: Shape of the chain | proved | [`chain_shape`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean) |  |
| Lemma D.1: Discrete Hardy inequality | proved | [`discrete_hardy`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SpinOne.lean) |  |
| Lemma D.2: Identical pairs | proved | [`identical_pairs`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean) | By another argument, with a constant four times better. |
| Lemma E.1: All-tall pairings | proved | [`lemma_E1`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) |  |
| Lemma E.2: Regimes | proved | [`lemma_E2`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean), [`lambda_eq_smin`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean), [`lemma_E2_R4_empty`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) |  |
| Proposition E.3: The coupling identity | proved | [`proposition_E3`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean), [`link_table`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) |  |
| Corollary E.4 | proved | [`corollary_E4`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean), [`corollary_E4_T`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) | For all matrices with the coupling identity and for the blocks of T. |
| Lemma E.5: CR chains | proved | [`lemma_E5`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) | For all such chains. The zigzags are not rewritten as these chains. |
| Lemma E.6: RC chains | proved | [`lemma_E6`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) | For all such chains. The zigzags are not rewritten as these chains. |
| Lemma E.7: Tall chains | proved | [`lemma_E7`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) | For all such chains. The zigzags are not rewritten as these chains. |
| Lemma E.8 | proved | [`lemma_E8`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean), [`lemma_E8_T`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppE.lean) |  |
| Lemma F.1 | proved | [`row_diagonal_formula`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean), [`zBlock_gram_sub`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Grid.lean) |  |
| Theorem F.2: Ownership | proved | [`F2_ownership`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean) |  |
| Lemma F.3: Chains | proved | [`F3_ranges`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F3_links`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F3_mirror`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F3_coupling`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F3_types`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F3_wide`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F3_wide_condition`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppFPrinted.lean), [`F3_wide_counterexample`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean) | The last name is the example that needs the condition n₂ ≥ m₁ + 2. |
| Lemma F.4: Routing | proved | [`F4_routing`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F4_sizes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean) |  |
| Lemma F.5: Chain bounds | proved | [`F5_chain_bounds`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F5_constants`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean) |  |
| Lemma F.6: Coupling and two stages | proved | [`F6_coupling`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean), [`F6_coupling_printed`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppFPrinted.lean), [`F6_two_stages`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppF.lean) |  |
| Lemma G.1: Structural stability | proved | [`structural_stability`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/Remaining.lean) |  |
| Proposition H.1: The ladder | proved | [`AppH.proposition_H1`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppH.lean), [`IsSixBasis.ladder`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/SixLinks.lean) |  |
| Lemma H.2: Quasimode | proved | [`AppH.lemma_H2`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppH.lean), [`AppH.lemma_H2_sqrt_two`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppH.lean) |  |
| Lemma H.3: Determinant | proved | [`AppH.lemma_H3`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppH.lean), [`AppH.lemma_H3_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppH.lean) |  |
| Lemma H.4: Cone | proved | [`AppH.lemma_H4`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/VolumeGap/AppH.lean) |  |

## A Uniform Volume Gap at Equal Weights

[PDF](house_style/equal_weight_gap.pdf), [guide](house_style/README.md), Lean: [`Papers/EqualWeightGap.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/EqualWeightGap.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: One bound for all five spins | proved | [`uniform_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Main.lean), [`uniform_gap_matrix`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Main.lean) |  |
| Corollary 1.2: Five-valent classification | proved | [`volumes_accumulate_iff_halfspace`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/HalfSpace.lean), [`vertex_gap_iff_halfspace`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/HalfSpace.lean) |  |
| Lemma 2.1 | proved | [`gridMatrix_eq_DZD`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Diagonal.lean) | That the grid is the operator: VolumeGap/OperatorGrid.lean. |
| Lemma 2.2: Removal of the growing coefficient | proved | [`comm_src`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Multiplier.lean), [`comm_tgt`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Multiplier.lean) |  |
| Lemma 3.1 | in part | [`Z_norm_le`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/FreeRow.lean) | Only the norm bound that the proof uses, with 2B for each pair of chains. |
| Lemma 3.2: Free first row | in part | [`free_row_exists`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/FreeRow.lean), [`free_row_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/FreeRow.lean) | With the bound on the spread from Section 3 as a further assumption. |
| Lemma 4.1: Joining the two colours | in part | [`join`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Join.lean) | For the coefficients that the paper uses later. |
| Proposition 5.1: The source estimate above the cut | proved | [`upper_coeff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Upper.lean), [`upper_weight`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Upper.lean), [`upper_infimum`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Upper.lean) |  |
| Lemma 6.1 | proved | [`near_cost`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Corner.lean) |  |
| Lemma 6.2 | in part | [`corner`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Corner.lean) | Lean says that a multiplier exists. |
| Proposition 7.1: The lower estimate in the middle range | proved | [`middle`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Middle.lean) |  |
| Lemma 7.2 | proved | [`MidSite.quadratic`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/MiddleQuad.lean) |  |
| Lemma 7.3 | proved | [`MidSite.margin`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/MiddleMargin.lean) |  |
| Lemma 7.4 | in part | [`MidSite.weight`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/MiddleWeight.lean) | Some constants are looser than in the text. |
| Lemma 7.5 | in part | [`mid_cost`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/MiddleNeighbours.lean) | Some constants are looser than in the text. |
| Proposition 8.1: The lower estimate in the outer range | proved | [`outer`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Outer.lean) |  |
| Lemma 8.2 | in part | [`OutSite.weight_above`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/OuterWeight.lean), [`OutSite.weight_below`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/OuterWeight.lean) | Some constants are looser than in the text. |

Claims without a number:

| Statement | State | Lean | Note |
|---|---|---|---|
| Section 9: The checkable test for one grid. | proved | [`lower_test`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/UniformGap/Main.lean) |  |

## The Sharp Five-Valent Gap at Common Spin One Half

[PDF](sharp/sharp.pdf), [guide](sharp/README.md), Lean: [`Papers/Sharp.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Sharp.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The least gap at each largest spin | proved | [`sharp_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Sharp.lean), [`sharpQ_strictMonoOn`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Sharp.lean), [`sharpQ_two`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Sharp.lean), [`sharp_gap_all`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Sharp.lean) |  |
| Theorem 1.2: The low spectrum at large spin | proved | [`phase_card`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean), [`phase_quantisation`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean), [`phase_count`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean), [`phase_expansion`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean), [`phase_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean) |  |
| Lemma 2.1 | proved | [`odd_lemma`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/OddLemma.lean) |  |
| Lemma 3.1 | proved | [`lemma_approx`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Lemmas.lean) | With one constant for all M ≥ 1. |
| Lemma 3.2 | proved | [`lemma_match`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Lemmas.lean), [`angles_spec`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Lemmas.lean) | The angles solve the integrated equation. |
| Lemma 4.1 | proved | [`lemma_moment`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Lemmas.lean) |  |
| Proposition A.1: The two ratios and their limits | proved | [`second_ratio_lt`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean), [`first_ratio_gt`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Phase.lean), [`crossing'`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/CrossingCheck.lean) | The crossing at M = 10844 is a finite computation in the kernel. |
| Lemma A.2 | proved | [`lemma_finite`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/LemmaFinite.lean), [`finite_integrable`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/Lemmas.lean), [`coefD_eq_add`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpHalfGap/LemmaFinite.lean) |  |

## Growth with the Common Spin

[PDF](common_spin/common_spin.pdf), [guide](common_spin/README.md), Lean: [`Papers/CommonSpin.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/CommonSpin.lean)

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Theorem 1.1: The sharp bound for every triple | proved | [`sharp_slope'`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Unconditional.lean), [`ray_slope'`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Unconditional.lean), [`ray_asymptotic`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Rank.lean) |  | *The Sharp Slope on Every Fixed-Difference Ray*, Theorem 1.1 |
| Theorem 1.2: A finite-spin region | proved | [`finite_region'`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Unconditional.lean), [`finite_region_any_order`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Unconditional.lean) | For the outer spins in any order. | *The Sharp Slope on Every Fixed-Difference Ray*, Theorem 1.2 |
| Theorem 1.3: Growth past the linear bound | proved | [`spin_growth`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Main.lean), [`spin_growth_any_order`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Main.lean) | For the outer spins in any order. | *The Cost of Lower Degrees in the Five-Spin Problem*, Theorem 1.1 |
| Theorem 1.4: The cost with $L$ layers | proved | [`layer_cost`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean), [`transfer_excess`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean), [`two_mul_lt_diskMin`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean), [`all_layers_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean) |  | *The Cost of Lower Degrees in the Five-Spin Problem*, Theorem 1.2 |
| Theorem 1.5: A simultaneous extension | proved | [`simultaneous_extension_all`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/SpinExtension.lean) |  | *The Cost of Lower Degrees in the Five-Spin Problem*, Theorem 1.3 |
| Lemma 2.1 | proved | [`ray_basis`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Grid.lean), [`isUzEigenvalue_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Grid.lean), [`isUzEigenvalue_perm`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Grid.lean) | Directly for the operator, not as a limit. | *The Three-Spin Limit of the Five-Valent Volume Operator*, Lemma 2.1 |
| Proposition 2.2: No splitting of zeros | proved | [`ray_nullity`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Rank.lean), [`finite_nullity`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Rank.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Proposition 2.2 |
| Lemma 3.1 | proved | [`column_bound`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Flat.lean), [`column_general`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/FlatColumn.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Lemma 3.1 |
| Proposition 3.2: Two equal spins | proved | [`ray_equal`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Flat.lean), [`ray_equal_sharp`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Flat.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Proposition 3.2 |
| Lemma 4.1 | proved | [`ray_interp`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/InverseInterp.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Lemma 4.1 |
| Proposition 4.2: Two spins differing by one | proved | [`ray_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Inverse.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Proposition 4.2 |
| Proposition 5.1: A second-moment test | proved | [`ray_moment`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Wide.lean), [`moment_of_three_mul_le`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Wide.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Proposition 6.1 |
| Lemma 5.2: A sufficient polynomial test | in part | [`ray_lift`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Wide.lean) | Lean has C − B ≥ 3. The case C − B = 2 with B ≥ 43/2 is new in the paper. Theorem 1.1 covers it in Lean by another argument. | *The Three-Spin Limit of the Five-Valent Volume Operator*, Lemma 6.2 |
| Theorem 5.3: Weighted extension | proved | [`weighted_extension'`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Unconditional.lean) |  | *The Sharp Slope on Every Fixed-Difference Ray*, Theorem 1.3 |
| Lemma 6.1 | proved | [`vertical`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Extension.lean) |  | *The Sharp Slope on Every Fixed-Difference Ray*, Lemma 2.1 |
| Lemma 12.1 | proved | [`lemma_freeze`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Freeze.lean), [`lemma_freeze_transfer`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Freeze.lean) | With weaker hypotheses than printed. The Lean proofs of the theorems do not use it. | *The Cost of Lower Degrees in the Five-Spin Problem*, Lemma 2.1 |
| Lemma 12.2 | another way |  | New in the joined paper. The Lean proof of Theorem 1.3 uses other estimates. |  |
| Corollary 15.1: The least cost in one degree | proved | [`logarithm_necessary`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Tail.lean), [`optimal_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Tail.lean), [`maxMin_tendsto`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/TailMax.lean), [`transfer_cost_le`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Tail.lean), [`transfer_cost_asymp`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/Tail.lean), [`transfer_fraction_asymp`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/TailMax.lean), [`maxTransfer_tendsto`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/TailMax.lean) | In Lean in its two older forms. Cutoffs and sums are replaced by an exact model. | *The Sharp Slope on Every Fixed-Difference Ray*, Theorem 9.1; *The Sharp Slope on Every Fixed-Difference Ray*, Proposition 8.1 |
| Proposition 16.1: The limit problem on the disk | proved | [`disk_minimiser`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean), [`two_mul_lt_diskMin`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean), [`all_layers_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean) |  | *The Cost of Lower Degrees in the Five-Spin Problem*, Proposition 5.1 |
| Theorem 16.2: The transition | proved | [`transition`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/Layers.lean) |  | *The Cost of Lower Degrees in the Five-Spin Problem*, Theorem 5.2 |
| Proposition 19.1: The constant at gap one | proved | [`disk_value_unconditional`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LowerDegrees/DiskCheck.lean) | The finite computation runs in the kernel. | *The Cost of Lower Degrees in the Five-Spin Problem*, Proposition 8.1 |
| Theorem 20.1: Symmetric form of the pencil | proved | [`symmetric_pencil`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Theorem 7.1 |
| Theorem A.1: The rank away from the lattice | proved | [`rank_away`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean), [`rank_example`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean), [`rank_example_matrix`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean) | By another argument. | *The Three-Spin Limit of the Five-Valent Volume Operator*, Theorem A.1 |
| Theorem B.1: The arithmetic spectrum | proved | [`uz_invertible_iff`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean), [`arithmetic_spectrum`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean), [`uz_charpoly`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/PencilForm.lean) |  | *The Three-Spin Limit of the Five-Valent Volume Operator*, Theorem B.1 |

Claims without a number:

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Section 5.4: The 11,270 small triples. | proved | [`smallTriples`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/SmallTriples.lean) | A finite computation in the kernel. | |
| Section 10: The two interval checks. | proved | [`firstStepCheck`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/ExtFirstCheck.lean), [`laterStepsCheck`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/LaterCheck.lean) | Finite computations in the kernel. | |
| Section 15: The least cost without a condition on the degree. | proved | [`noCutoff_min`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SharpSlope/TailMaxCutoff.lean) |  | |
| Section 20: The intercepts of the low levels. | proved | [`intercepts`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`intercepts_at`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`kappa_list`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`eightT_symmetric`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean) | With multiplicities. | |
| Section 20: The intercepts at opposite weights, and at weight zero. | proved | [`kappa_reverse`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`intercepts_reverse`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`kappa_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`intercept_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean) |  | |
| Section 20: The correction vanishes on the kernel. | proved | [`compression_vanishes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`compression_form`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`zero_cluster`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean) |  | |
| Section 20: The bound for moving triples. | proved | [`norm_bounds`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`moving_bound`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`moving_liminf`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`moving_exceptional`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean) | With one condition less than in the text. | |
| Section 20: The two extremal rays. | proved | [`qmin_intercept`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean), [`extremal_rays`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/Intercept.lean) |  | |
| Appendix A: The identities at zero. | proved | [`tower_vanishes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/InterceptTower.lean), [`tower_first`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/InterceptTower.lean), [`tower_weight`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/InterceptTower.lean), [`uzDagger_spec`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/InterceptTower.lean), [`uzDagger_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeSpin/InterceptTower.lean) |  | |

## The Square-Root Law

[PDF](square_root_law/square_root_law.pdf), [guide](square_root_law/README.md), Lean: [`Papers/SquareRootLaw.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/SquareRootLaw.lean)

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Theorem 1.1: Growth for spins of bounded diameter | proved | [`diameter_any_order`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean), [`diameter_ne_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/DiamWindow.lean), [`diameter_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean), [`diameter_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean), [`diameter_count`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean) | For the outer spins in any order. | *The Crossover for Four Spins of Bounded Diameter*, Theorem 1.1 |
| Theorem 1.2: The limits of all low levels | proved | [`strip_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Main.lean), [`levels_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Main.lean), [`levels_uniform`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Main.lean), [`sigma_continuous`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Main.lean), [`pairing_independent`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Main.lean) | With multiplicities. | *Four Outer Spins at Fixed Differences*, Theorem 1.1 |
| Corollary 1.3 | proved | [`family_operator`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean), [`family_levels_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean), [`family_levels_uniform`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean), [`familySigma_continuous`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean), [`family_number`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean) | The number 3.09 has its own rational certificate, which the kernel checks. | *The Spectrum on the Half-Strip*, Theorem 1.1 |
| Lemma 3.1 | another way |  | Lean has an exact column identity in place of the Fourier transport. | *Square-Root Growth on the Half-Step Family*, Lemma 4.1 |
| Lemma 4.1 | another way |  | Lean has an exact column identity in place of the Fourier transport. | *Square-Root Growth on the Half-Step Family*, Lemma 5.1 |
| Proposition 5.1: The strip at the free wall | another way |  | Lean has an exact column identity in place of the Fourier transport. | *Square-Root Growth on the Half-Step Family*, Proposition 6.1 |
| Lemma 6.1 | another way |  | Lean has an exact column identity in place of the Fourier transport. | *Square-Root Growth on the Half-Step Family*, Lemma 7.1 |
| Lemma 7.1 | another way |  | Lean has an exact column identity in place of the Fourier transport. | *Square-Root Growth on the Half-Step Family*, Lemma 8.1 |
| Lemma 8.1 | another way |  | Lean has a ladder between the bottom labels (firstCorner). | *The Crossover for Four Spins of Bounded Diameter*, Lemma 2.1 |
| Lemma 11.1 | proved | [`Diam.Wave.wave`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/DiamBaseWave.lean) | The row bound is stated for the integral formula of the kernel. | *The Crossover for Four Spins of Bounded Diameter*, Lemma 5.1 |
| Lemma 11.2 | proved | [`Diam.baseBand`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/DiamBaseMain.lean) |  | *The Crossover for Four Spins of Bounded Diameter*, Lemma 5.2 |
| Lemma 13.1 | proved | [`sampling`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Sampling.lean), [`compactness`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Compact.lean) | In terms of the pairs in `InDomain`. | *Four Outer Spins at Fixed Differences*, Lemma 2.1 |
| Lemma 14.1 | another way |  | New in the joined paper. HalfStrip/FamilyTest.lean has the same for a C² function. |  |
| Lemma 14.2 | proved | [`half_local`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Local.lean), [`half_density`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Density.lean) |  | *The Spectrum on the Half-Strip*, Lemma 3.1 |
| Proposition 14.3: Smooth functions suffice at infinity | proved | [`tail_free`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/FreeTailMain.lean) | For every shift, by another argument. | *The Spectrum on the Half-Strip*, Proposition 3.2 |
| Lemma 15.1 | another way |  | It serves the proof of Proposition 14.3, and Lean proves that in another way. | *The Spectrum on the Half-Strip*, Lemma 4.1 |
| Lemma 16.1 | another way |  | It serves the proof of Proposition 14.3, and Lean proves that in another way. | *The Spectrum on the Half-Strip*, Lemma 5.1 |
| Lemma 17.1 | another way |  | It serves the proof of Proposition 14.3, and Lean proves that in another way. | *The Spectrum on the Half-Strip*, Lemma 6.1 |
| Lemma 18.1 | another way |  | It serves the proof of Proposition 14.3, and Lean proves that in another way. | *The Spectrum on the Half-Strip*, Lemma 7.1 |
| Lemma 19.1 | in part | [`corner_closed`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Corner.lean) | Only the consequence that the proof uses, for every m: the pair can be cut off at the corner. | *Four Outer Spins at Fixed Differences*, Lemma 3.1 |
| Lemma 20.1 | another way | [`corner_free`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/FreeCorner.lean) | Lean cuts off at the free corner without the formula with Legendre polynomials. | *Four Outer Spins at Fixed Differences*, Lemma 4.1 |
| Proposition 21.1: Smooth functions suffice for even shifts | in part | [`tail_closed`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Tail.lean), [`tail_free`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/FreeTailMain.lean) | For a closed and for a free wall and every shift. The bound on the rotation is not stated. | *Four Outer Spins at Fixed Differences*, Proposition 5.1 |
| Theorem 22.1: Norm convergence with the kernel | proved | [`norm_convergence`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Main.lean) | With the dimension of the kernel. | *Four Outer Spins at Fixed Differences*, Theorem 6.1 |
| Corollary 22.2 | proved | [`inverse_convergence`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FixedDifferences/Inverse.lean), [`family_norm_convergence`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean) | For all the patterns that it names. | *The Spectrum on the Half-Strip*, Theorem 8.1 |
| Corollary 22.3 | proved | [`family_minimum`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Minimum.lean) |  | *The Spectrum on the Half-Strip*, Corollary 8.2 |
| Corollary 23.1 | proved | [`family_test`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/FamilyUpper.lean), [`family_trial`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean) | With the existence of the limit for every c > 0. | *Square-Root Growth on the Half-Step Family*, Theorem 1.2 |
| Proposition 23.2: Convergent upper bounds | proved | [`polySigma_converges`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean), [`polyTrial_rational`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Main.lean), [`pieceSigma_converges`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Trials.lean), [`pieceTrial_rational`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HalfStrip/Trials.lean) | For polynomials and for rational breakpoints. | *The Spectrum on the Half-Strip*, Proposition 9.1 |

Claims without a number:

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Section 1: The half-step family, a case of Theorem 1.1. | proved | [`family_gap`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean), [`family_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean), [`family_count`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean) |  | |
| Section 23: The weaker bound 3.137237. | proved | [`family_number`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SquareRootGrowth/Main.lean) | With another trial function. | |

## One Phase for the Low Levels

[PDF](one_phase/one_phase.pdf), [guide](one_phase/README.md), Lean: [`Papers/OnePhase.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/OnePhase.lean)

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Theorem 1.1: The phase rule | proved | [`phase_rule`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Main.lean), [`approx_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Main.lean), [`labelled`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Main.lean), [`levels_simple`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Main.lean), [`linear_test`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Equation.lean), [`connection`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Equation.lean), [`every_wave_separates`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Separation/Main.lean) | The levels with their errors, their simplicity for large L, and the ordinary equation behind every eigenfunction. | *One Equation for the Five-Spin Strip*, Theorem 1.1 |
| Corollary 1.2: All patterns with half-odd common spin | proved | [`second_term_cubic`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Cubic.lean), [`second_term`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean) | With the error O(1/L³). | *Three Harmonic Numbers*, Theorem 7.1; *Three Harmonic Numbers*, Theorem 1.1 |
| Theorem 1.3: The whole positive spectrum | proved | [`every_wave_separates`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Separation/Main.lean), [`products_independent`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Separation/Main.lean), [`global_branches`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Separation/Branches.lean) | By another argument, at every fixed length. The branches come from a count. | *Completeness of Separation*, Theorem 1.1 |
| Theorem 1.4: The two lowest levels cross | proved | [`lowest_levels_cross`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LevelCrossing/Main.lean) | The crossing is certified in the kernel to 14 digits. | *A Crossing at the Bottom of the Strip*, Theorem 1.1 |
| Theorem 2.1: The low levels at the logarithmic end | proved | [`low_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Main.lean), [`nullity`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Main.lean) | With multiplicities, and the nullity for every c > 0. | *Which End Is Free?*, Theorem 1.1 |
| Corollary 2.2 | proved | [`low_spectrum`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/AngularModes/Main.lean), [`modeLevel_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/AngularModes/Main.lean) | With multiplicities. | *Which Angular Modes Reach the Far End?*, Theorem 1.1 |
| Lemma 3.1 | in part | [`left_exists`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Parts.lean), [`left_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Parts.lean), [`left_estimate`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Parts.lean) | With integrated traces in place of the norm of the closed graph. | *Which End Is Free?*, Lemma 2.1 |
| Lemma 4.1 | proved | [`right_exists`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Parts.lean) |  | *Which Angular Modes Reach the Far End?*, Lemma 2.1 |
| Lemma 4.2 | in part | [`right_exists`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Parts.lean), [`right_dual`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/FreeEnd/Parts.lean) | The solutions exist as in the text. A dual solution replaces the first claim. | *Which End Is Free?*, Lemma 3.1 |
| Lemma 7.1 | another way |  | Lean defines the growing coefficient by a limit. | *One Equation for the Five-Spin Strip*, Lemma 2.1 |
| Proposition 7.2: A linear test | proved | [`linear_test`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Equation.lean) |  | *One Equation for the Five-Spin Strip*, Proposition 2.2 |
| Lemma 8.1 | proved | [`linear_test`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Equation.lean) | Lean proves it together with Proposition 7.2. | *One Equation for the Five-Spin Strip*, Lemma 3.1 |
| Lemma 9.1 | proved | [`connection`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Equation.lean) | With the error as a factor. | *One Equation for the Five-Spin Strip*, Lemma 4.1 |
| Corollary 11.1 | proved | [`winner`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean), [`winner_grids`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean) | On the strip and on large grids. | *Three Harmonic Numbers*, Corollary 1.2 |
| Corollary 11.2 | proved | [`harmonic_difference`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HarmonicGap/Main.lean) | From the phase rule. | *Harmonic Numbers in the Five-Spin Gap*, Theorem 1.1 |
| Corollary 11.3: Fixed diameter | proved | [`fixed_diameter`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean), [`fixed_diameter_cost`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Cubic.lean) | With one bound for c for all patterns of the diameter. | *Three Harmonic Numbers*, Corollary 1.3 |
| Corollary 11.4: Reflection | proved | [`reflection`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean) |  | *Three Harmonic Numbers*, Corollary 7.2 |
| Corollary 11.5 | proved | [`integral_lengths`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean), [`integral_winner`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean), [`integral_diameter`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean), [`integral_diameter_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean) |  | *One Equation for the Five-Spin Strip*, Corollary 6.1 |
| Proposition 12.1: Where the mass lies | another way |  | The Lean proof of Theorem 1.3 does not need it. | *Completeness of Separation*, Proposition 2.1 |
| Lemma 14.1 | another way |  | The Lean proof of Theorem 1.3 does not need it. | *Completeness of Separation*, Lemma 4.1 |
| Lemma 17.1 | in part | [`Third.third_level`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LevelCrossing/Third.lean) | Only in the short interval that contains the crossing, which is enough for Theorem 1.4. | *A Crossing at the Bottom of the Strip*, Lemma 2.1 |
| Lemma 18.1 | proved | [`linear_test`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Equation.lean), [`Loc.singular_g`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/LevelCrossing/Limit.lean) |  | *A Crossing at the Bottom of the Strip*, Lemma 3.1 |

Claims without a number:

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Section 2.1: The first four limits for three shifts of the half-step family, and the iterated limit. | proved | [`first_four`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/AngularModes/Main.lean), [`iterated_limit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/AngularModes/Main.lean) |  | |
| Section 11.1: The effective length. | proved | [`effective_length`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Main.lean), [`effective_length`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HarmonicGap/Main.lean) |  | |
| Section 11: The slopes of the phase, with examples. | proved | [`slope_half`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean), [`slope_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean), [`slope_example`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean), [`diffCost_values`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PhaseRule/Integral.lean) |  | |
| Section 11.1: The order of the shifts, the quotient for negative shifts, and the table of small costs. | proved | [`gaps_increasing`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HarmonicGap/Main.lean), [`negative_ratio`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HarmonicGap/Main.lean), [`cost_le_two`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean), [`shape_of_shifts`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreeHarmonic/Main.lean) |  | |

## Two Reflections at Fixed Common Spin

[PDF](growth/patterns/every-common-spin/reflections.pdf), [guide](growth/patterns/every-common-spin/README.md), Lean: [`Papers/Reflections.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Reflections.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: One phase for a fixed common spin | proved | [`fixed_spin_rule`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Main.lean), [`prediction_unique`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Main.lean) | For every pattern of the four outer spins. |
| Lemma 2.1 | proved | [`Left.left_solution`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Left.lean), [`Left.left_solution_strong`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/LeftSolution.lean) | By an algebraic proof on the grid, with an explicit error. |
| Lemma 3.1 | proved | [`Right.right_solution`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Right.lean), [`Right.right_solution_both`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/RightBoth.lean) |  |
| Lemma 4.1 | in part | [`Glue.fixed_quasi_mode`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Glue.lean) | In the form that some level is close to the prediction of each record. |

Claims without a number:

| Statement | State | Lean | Note |
|---|---|---|---|
| Section 4: The two reflections glued together, and no other small levels. | proved | [`Glue.glue_identity`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Glue.lean), [`Glue.fixed_low_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Glue.lean), [`Glue.nullity_fixed`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/Glue.lean) | By compactness. |
| used in later papers: Every fixed level is simple for large spins, and its eigenvector is close to an explicit wave. | proved | [`Count.fixed_levels_simple`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/CountMain.lean), [`Count.fixed_wave_explicit`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/CountWave.lean), [`Count.cluster_wave`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/CountCluster.lean) |  |
| Appendix A: The two columns. | proved | [`least_level_plus`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/TwoColumns.lean), [`least_level_minus`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/TwoColumns.lean), [`least_level_exception`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/TwoReflections/TwoColumns.lean) | The last name is the case in which the formula fails. The paper now leaves it out. |

## Hearing the Spins

[PDF](hearing/hearing.pdf), [guide](hearing/README.md), Lean: [`Papers/Hearing.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Hearing.lean)

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Theorem 1.1: One level determines the spins | proved | [`strictly_ordered`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Main.lean), [`one_level_determines`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Main.lean) | For any two levels of any two patterns. | *Hearing the Four Outer Spins*, Theorem 1.1 |
| Theorem 1.2: Six coefficients determine the spins | proved | [`expansion_exists`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Main.lean), [`six_coefficients`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Main.lean) | For the expansion in the level. The remark on the expansion in 1/L is not stated. | *Six Coefficients of One Level*, Theorem 1.2 |
| Theorem 2.1: The first two corrections | proved | [`two_corrections`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Main.lean), [`phase_expansion`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean), [`coeffD_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean), [`secondCorr_form`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean), [`secondCorr_irrational`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean), [`zeta_three_irrational`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/ZetaThree.lean), [`frequency_of_secondCorr`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean) | This contains the irrationality of ζ(3). | *Six Coefficients of One Level*, Theorem 1.1 |
| Lemma 4.1 | proved | [`multiset_eq_of_polygamma_sums`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Moments.lean), [`diffs_of_coeffs`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean) |  | *Six Coefficients of One Level*, Lemma 4.1 |
| Theorem 6.1: The exact length derivative | proved | [`length_derivative`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Period.lean) | From an exact ratio at two lengths. | *Hearing the Four Outer Spins*, Theorem 3.1 |
| Proposition 7.1: The same period trace for all pairings | proved | [`energy_first_order`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Period.lean), [`trace_perm`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Exchange.lean) | By an integral transform over one period. | *Hearing the Four Outer Spins*, Proposition 4.1 |
| Theorem 8.1: The first exponentially small term | proved | [`first_exponential_term`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Main.lean), [`bracket_neg`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Main.lean) |  | *Hearing the Four Outer Spins*, Theorem 5.1 |

Claims without a number:

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Section 3: The tie of the levels 86 and 87. | proved | [`tie`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/SixCoefficients/Corrections.lean) |  | |
| Section 5: The product τ for sorted spins. | proved | [`tau_sorted`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Phases.lean), [`shape_of_tau`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Phases.lean), [`shape_of_diffs`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Phases.lean) |  | |
| Section 9: The phase determines the frequency and the differences. | proved | [`phase_determines`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Phases.lean) |  | |
| Section 1: For reflected patterns the larger upper gap has the smaller levels. | proved | [`upper_gap_wins`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/HearingSpins/Main.lean) |  | |

## Waves at the Ends

[PDF](waves/waves.pdf), [guide](waves/README.md), Lean: [`Papers/Waves.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Waves.lean)

| Statement | State | Lean | Note | In the draft |
|---|---|---|---|---|
| Theorem 1.1: Overlaps at two energies | proved | [`exists_waves`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ZeroWaves/Main.lean), [`overlaps`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ZeroWaves/Main.lean) | For both ends and integral or half-odd common spin. | *Which Wave at Zero?*, Theorem 1.1 |
| Theorem 1.2: The wave at zero | proved | [`wave_at_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ZeroWaves/Main.lean) |  | *Which Wave at Zero?*, Theorem 1.2 |
| Theorem 1.3: The standing waves resolve the nonzero spectrum | proved | [`standing_waves_resolve`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/WaveTransform/Main.lean) |  | *All the Waves of One End*, Theorem 1.1 |
| Theorem 1.4: The mean of a zero mode can be prescribed | proved | [`no_zeroModes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_interior`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`right_interior`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`interior_defect`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/WaveTransform/Main.lean) | Without the wave transform. | *All the Waves of One End*, Theorem 1.2 |
| Theorem 6.1: The angular products are rational | proved | [`exists_source`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ZeroWaves/Rational.lean), [`IsSource.equation`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ZeroWaves/Rational.lean), [`angular_rational`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ZeroWaves/Rational.lean) |  | *Which Wave at Zero?*, Theorem 6.1 |
| Lemma 9.1 | another way |  | The Lean proof of Theorem 1.3 follows the free motion of a packet. | *All the Waves of One End*, Lemma 3.1 |
| Lemma 10.1 | another way |  | The Lean proof of Theorem 1.3 follows the free motion of a packet. | *All the Waves of One End*, Lemma 4.1 |
| Theorem 14.1: The whole remaining cylinder | proved | [`remaining_cylinder`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/WaveTransform/Main.lean) |  | *All the Waves of One End*, Theorem 8.1 |

## The Three Pairings on One State

[PDF](growth/patterns/three-pairings/pairings.pdf), [guide](growth/patterns/three-pairings/README.md), Lean: [`Papers/Pairings.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Pairings.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: One variable for three pairings | proved | [`one_variable`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreePairings/Main.lean) |  |
| Lemma 2.1: Simple levels | in part | [`levels_simple`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreePairings/Main.lean) | The lower bound L⁻⁴ for the differences of the predictions is not stated. |
| Lemma 2.2: The wave | another way |  | The Lean proofs use the wave in one order of the outer spins. |
| Lemma 3.1: Two overlapping pairs | proved | [`overlap_le`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreePairings/Overlap.lean) |  |
| Corollary 5.1 | in part | [`off_diagonal`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreePairings/Main.lean), [`uniform_low`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ThreePairings/Main.lean) | The second part is proved for continuous functions, not for indicators of intervals. |

## Prescribing the Mean up to the Boundary

[PDF](growth/patterns/boundary/boundary.pdf), [guide](growth/patterns/boundary/README.md), Lean: [`Papers/Boundary.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Boundary.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Left end | proved | [`left_injective`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_codimension`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_obstruction`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_bounded`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_short`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_long`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`left_zero`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean) |  |
| Theorem 1.2: Right end | proved | [`right_dense`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`right_impossible`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`right_cost`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean), [`right_not_onto`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PrescribedMean/Main.lean) | Without the wave transform. |
| Lemma 2.1 | another way |  | Lean has an index argument. |
| Lemma 3.1 | another way |  | Lean has an index argument. |
| Lemma 6.1 | another way |  | The Lean proof of Theorem 1.2 does not state it. |

## The Other Conserved Quantity

[PDF](growth/patterns/conserved/conserved.pdf), [guide](growth/patterns/conserved/README.md), Lean: [`Papers/Conserved.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Conserved.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Two coefficients of one polynomial | proved | [`transfer_commute`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean), [`transfer_eq`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean), [`opQ_opT_comm`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean) |  |
| Theorem 1.2: Four equal outer spins | proved | [`digammaSum_commute`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean), [`digammaSum_comm_opT_opQ`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean), [`pairSpin_spec`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean) |  |
| Theorem 1.3: Reading the weight and the frequency | proved | [`reading`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Reading.lean) | The operator is tested against one packet in the middle of the grid. |
| Theorem 1.4: The value of the digamma sum | proved | [`digamma_value`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Digamma.lean), [`half_sum`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/DigammaState.lean) | With the state itself as the test vector. |
| Proposition 2.1: Exchange of two sites | proved | [`exchange`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean) |  |
| Proposition 4.1: The links of $Q$ | proved | [`links_of_Q`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Main.lean) |  |
| Lemma 5.1: The quartic operator in the middle | another way |  | Lean has an estimate for one packet. |
| Corollary 6.1: First correction to the mean | proved | [`mean_correction`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Mean.lean), [`share_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Mean.lean), [`mean_constant`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/ConservedQuantity/Mean.lean) |  |

## What the Three Pairings Measure

[PDF](growth/patterns/digammas/digammas.pdf), [guide](growth/patterns/digammas/README.md), Lean: [`Papers/Digammas.lean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/Papers/Digammas.lean)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Order one | proved | [`order_one`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean), [`exists_record`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean) | Uniformly for s in compact intervals. |
| Theorem 1.2: Order $L^{-2}$: a particle in a box | proved | [`box_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean), [`box_probability`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean), [`box_total`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean), [`boxProb_eq`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Joint.lean) |  |
| Theorem 1.3: Order $L^{-1}$: the mean for equal spins | proved | [`const_values`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean), [`conditional_mean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean), [`unconditional_mean`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean) | For every level. The proof does not use Theorem 9.1. |
| Proposition 2.1: The phase rule | another way |  | Quoted from *Low Levels at Fixed Common Spin*. The Lean proofs use the theorems of *Two Reflections at Fixed Common Spin*. |
| Proposition 2.2: The low waves | another way |  | Quoted from *Low Levels at Fixed Common Spin*. The Lean proofs use the theorems of *Two Reflections at Fixed Common Spin*. |
| Theorem 3.1: Recoupling as a multiplier | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Lemma 3.2: Comparison | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Lemma 3.3: Small spins | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Proposition 3.4: The logarithm of the second Casimir | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Corollary 3.5: Long waves | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Lemma 4.1: Change of coupling | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Lemma 4.2: The wave without its ends | another way |  | Lean has exact identities for the eigenvectors in one sector. |
| Theorem 5.1: All three pairings | proved | [`ordered_products`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/OrderedMain.lean) |  |
| Theorem 6.1: The number of levels below a fixed energy | in part | [`levels_below`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Main.lean) | The number of levels and the lower bound for D are proved. The trace with a function f(X/L) is not formalised. |
| Lemma 6.2: Two moving cuts | another way |  | The Lean proofs of the levels go another way. |
| Lemma 6.3: Resolution | another way |  | The Lean proofs of the levels go another way. |
| Theorem 7.1: The first levels | proved | [`first_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Joint.lean), [`StateSite.first_vectors`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/StateBox.lean), [`same_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Joint.lean) | For the three operators, with the eigenvectors. |
| Lemma 7.2: Comparison at the short end | another way |  | The Lean proofs of the levels go another way. |
| Lemma 7.3: A positive solution at the threshold | another way |  | The Lean proofs of the levels go another way. |
| Lemma 7.4: Small spins carry little mass | another way |  | The Lean proofs of the levels go another way. |
| Proposition 7.5: The ends | another way |  | The Lean proofs of the levels go another way. |
| Proposition 8.1: The same projections | proved | [`same_levels`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Joint.lean), [`same_projections`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Modes.lean), [`same_functions`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Modes.lean) | In operator norm. |
| Theorem 8.2: The probabilities | proved | [`joint_law`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Joint.lean), [`joint_modes`](https://github.com/johnzfitch/five-valent-volume-gap/blob/main/lean/PairingMeasurements/Modes.lean) | For ordered products. |
| Theorem 9.1: Two profiles for the correction | not in Lean |  | Only the case of Theorem 1.3 is proved. |
| Lemma 9.2: Energy of a profile | not in Lean |  | It serves the proof of Theorem 9.1. |

## Low Levels at Fixed Common Spin

[PDF](growth/patterns/low-levels/low_levels.pdf), [guide](growth/patterns/low-levels/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Every fixed index | not in Lean |  |  |
| Theorem 1.2: Every bounded interval | not in Lean |  |  |
| Theorem 3.1: The waves at the two ends | not in Lean |  |  |
| Lemma 3.2: Invariance | not in Lean |  |  |
| Lemma 3.3: The Casimir operator on the grid | not in Lean |  |  |
| Lemma 4.1: Two approximate solutions | not in Lean |  |  |
| Lemma 4.2: Separation | not in Lean |  |  |
| Lemma 5.1: Limits | not in Lean |  |  |
| Lemma 5.2: The upper cap | not in Lean |  |  |
| Lemma 6.1: Boundary values | not in Lean |  |  |
| Lemma 6.2: Zero levels | not in Lean |  |  |
| Lemma 7.1: The matched waves | not in Lean |  |  |
| Lemma 8.1: The shape of a possible extra state | not in Lean |  |  |
| Proposition 11.1: The low waves | not in Lean |  |  |

## Which Frequencies Can the Mean See?

[PDF](growth/patterns/boundary-orders/orders.pdf), [guide](growth/patterns/boundary-orders/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Orders at infinity | not in Lean |  |  |
| Theorem 1.2: Three cases | not in Lean |  |  |
| Theorem 1.3: Orders at the physical boundary | not in Lean |  |  |
| Theorem 1.4: The cost of a long interval | not in Lean |  |  |
| Theorem 3.1: The mean of one wave | not in Lean |  |  |
| Proposition 4.1: Which frequencies a pure source contains | not in Lean |  |  |
| Proposition 4.2: The remaining question | not in Lean |  |  |
| Proposition 7.1: The scalar equation | not in Lean |  |  |
| Lemma 8.1: A comparison function | not in Lean |  |  |
| Proposition 10.1: Identities for a counterexample | not in Lean |  |  |

## The Mirror Image of the Low Levels

[PDF](growth/patterns/mirror/mirror.pdf), [guide](growth/patterns/mirror/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The shift | not in Lean |  |  |
| Theorem 1.2: Every order | not in Lean |  |  |
| Theorem 1.3: The first correction | not in Lean |  |  |
| Lemma 3.1: The algebra of $D$, $X$ and $Z$ | not in Lean |  |  |
| Lemma 4.1: The corrections at the upper end | not in Lean |  |  |
| Lemma 8.1: The vector identity | not in Lean |  |  |

## One Equation in the Exponent

[PDF](growth/patterns/exponent/exponent.pdf), [guide](growth/patterns/exponent/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: One equation, three readings | not in Lean |  |  |
| Theorem 1.2: What is never corrected | not in Lean |  |  |
| Theorem 1.3: Only the odd squares | not in Lean |  |  |
| Theorem 1.4: Whole exponents and the crossed pairs | not in Lean |  |  |
| Proposition 3.1: The constant and linear terms | not in Lean |  |  |
| Proposition 4.1: The energy is linear | not in Lean |  |  |
| Lemma 5.1: High moments | not in Lean |  |  |

## What the Exponent Measures

[PDF](growth/patterns/measure/measure.pdf), [guide](growth/patterns/measure/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Three readings | not in Lean |  |  |
| Theorem 1.2: Four neighbouring exponents | not in Lean |  |  |
| Theorem 1.3: Two reflections | not in Lean |  |  |
| Theorem 1.4: The quarter turn | not in Lean |  |  |
| Theorem 1.5: An adjoint pair | not in Lean |  |  |
| Theorem 1.6: When a pole comes back | not in Lean |  |  |
| Lemma 3.1: Moving the test | not in Lean |  |  |
| Proposition 3.2: The fourth exponent is needed | not in Lean |  |  |
| Lemma 5.1: Three exponents | not in Lean |  |  |
| Lemma 6.1: Counting zeros | not in Lean |  |  |
| Lemma 7.1: Reading the phase at the ends | not in Lean |  |  |

## Moving One Spin Around the Other Three

[PDF](growth/patterns/moving/moving.pdf), [guide](growth/patterns/moving/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Common spin one | not in Lean |  |  |
| Theorem 1.2: Every integral common spin | not in Lean |  |  |
| Theorem 1.3: Two groups of spinors | not in Lean |  |  |
| Theorem 1.4: The weight of a channel | not in Lean |  |  |
| Theorem 1.5: Lost lines | not in Lean |  |  |
| Corollary 1.6: The phase at large spins | not in Lean |  |  |
| Lemma 2.1: Spanning | not in Lean |  |  |
| Proposition 2.2: A simple joint spectrum | not in Lean |  |  |
| Lemma 2.3: The large solution | not in Lean |  |  |
| Lemma 3.1: A change of the pairing | not in Lean |  |  |
| Lemma 3.2: The sign of an eigenvector | not in Lean |  |  |
| Lemma 3.3: Three lowest states | not in Lean |  |  |
| Proposition 3.4: The reflections are a change of the pairing | not in Lean |  |  |
| Theorem 4.1: All splits | not in Lean |  |  |
| Lemma 4.2: The small determinant | not in Lean |  |  |
| Lemma 4.3: The large determinant | not in Lean |  |  |
| Lemma 4.4: The transpose exchanges the pairs | not in Lean |  |  |
| Lemma 5.1: The ends of a string | not in Lean |  |  |
| Theorem 6.1: The overlap for every split | not in Lean |  |  |
| Lemma 6.2: Change of the active group | not in Lean |  |  |
| Lemma 6.3: Closure | not in Lean |  |  |
| Lemma 6.4: From $k$ to $l$ | not in Lean |  |  |
| Lemma 7.1: The largest channel | not in Lean |  |  |
| Lemma 8.1: No common zero at infinity | not in Lean |  |  |
| Proposition 8.2: The limit of the determinant | not in Lean |  |  |
| Lemma 8.3: The first two terms | not in Lean |  |  |

## What One Direction Remembers

[PDF](growth/patterns/direction/direction.pdf), [guide](growth/patterns/direction/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: One state generates everything | not in Lean |  |  |
| Theorem 1.2: The algebra at a coincidence | not in Lean |  |  |
| Theorem 1.3: Three spins | not in Lean |  |  |
| Theorem 1.4: Every spin can be read off | not in Lean |  |  |
| Theorem 1.5: The determinants see one direction | not in Lean |  |  |
| Theorem 1.6: Without the weight | not in Lean |  |  |
| Lemma 4.1: Two images | not in Lean |  |  |
| Proposition 6.1: Two poles | not in Lean |  |  |

## The Last Condition

[PDF](growth/patterns/condition/condition.pdf), [guide](growth/patterns/condition/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Six equations | not in Lean |  |  |
| Theorem 1.2: Five spins inside three | not in Lean |  |  |
| Theorem 1.3: One state for every fourth spin | not in Lean |  |  |
| Theorem 1.4: A polynomial in the fourth spin | not in Lean |  |  |
| Theorem 1.5: The last condition is a kernel | not in Lean |  |  |
| Theorem 1.6: Infinitely many exceptions | not in Lean |  |  |
| Lemma 2.1: Relations | not in Lean |  |  |
| Lemma 2.2: Alternating form | not in Lean |  |  |
| Lemma 2.3: Eigenvalue equation | not in Lean |  |  |
| Lemma 2.4: One determinant is enough | not in Lean |  |  |
| Proposition 4.1: Properties | not in Lean |  |  |
| Corollary 5.1: The kernel of $T$ | not in Lean |  |  |
| Corollary 5.2: An exact level | not in Lean |  |  |

## One State Too Many

[PDF](growth/patterns/exceptions/exceptions.pdf), [guide](growth/patterns/exceptions/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The true states are an image | not in Lean |  |  |
| Theorem 1.2: Two spins and a zero | not in Lean |  |  |
| Theorem 1.3: Three intervals | not in Lean |  |  |
| Theorem 1.4: An odd moment | not in Lean |  |  |
| Theorem 1.5: Three families | not in Lean |  |  |
| Lemma 2.1: One more spin | not in Lean |  |  |
| Lemma 2.2: The first spin of its kind | not in Lean |  |  |
| Lemma 4.1: The outer interval | not in Lean |  |  |
| Lemma 4.2 | not in Lean |  |  |
| Lemma 4.3: No linear terms | not in Lean |  |  |
| Lemma 4.4: At most two | not in Lean |  |  |
| Proposition 4.5: A test | not in Lean |  |  |
| Proposition 4.6: The shortest case | not in Lean |  |  |
| Lemma 5.1: Moments | not in Lean |  |  |
| Lemma 6.1: An even power | not in Lean |  |  |

## Logarithms at the Physical Boundary

[PDF](growth/patterns/logarithms/logarithms.pdf), [guide](growth/patterns/logarithms/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Logarithms at the physical boundary | not in Lean |  |  |
| Theorem 1.2: Three certified cases | not in Lean |  |  |
| Theorem 1.3: A positive determinant | not in Lean |  |  |
| Lemma 2.1: Dimension | not in Lean |  |  |
| Lemma 3.1: Two signs | not in Lean |  |  |
| Lemma 4.1: Error | not in Lean |  |  |
| Proposition 7.1: Continuation | not in Lean |  |  |

## Which Spin to Leave Out

[PDF](growth/patterns/omission/omission.pdf), [guide](growth/patterns/omission/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The smallest spin | not in Lean |  |  |
| Theorem 1.2: Away from $T=0$ | not in Lean |  |  |
| Theorem 1.3: The next spin is one larger | not in Lean |  |  |
| Theorem 1.4: Moving the choice | not in Lean |  |  |
| Theorem 1.5: Powers of two | not in Lean |  |  |
| Theorem 1.6: The largest spin | not in Lean |  |  |
| Theorem 1.7: An even moment | not in Lean |  |  |
| Lemma 2.1: One step | not in Lean |  |  |
| Lemma 2.2: When one can stop | not in Lean |  |  |
| Lemma 2.3: When nothing changes | not in Lean |  |  |
| Lemma 2.4: The ray above the largest spin | not in Lean |  |  |
| Lemma 2.5: Positive intervals | not in Lean |  |  |
| Corollary 2.6 | not in Lean |  |  |
| Proposition 3.1: An odd number | not in Lean |  |  |
| Proposition 3.2: Degree three | not in Lean |  |  |
| Lemma 4.1: A Heun operator | not in Lean |  |  |
| Lemma 4.2: The matrix modulo two | not in Lean |  |  |
| Lemma 4.3: Digits | not in Lean |  |  |
| Corollary 4.4 | not in Lean |  |  |
| Lemma 5.1: A simple point | not in Lean |  |  |
| Lemma 5.2: No second grid | not in Lean |  |  |
| Lemma 6.1: Integral points | not in Lean |  |  |

## Two Products Balance at Most Once

[PDF](growth/patterns/balance/balance.pdf), [guide](growth/patterns/balance/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: At most once | not in Lean |  |  |
| Theorem 1.2: Odd exponents | not in Lean |  |  |
| Theorem 1.3: The moving zero | not in Lean |  |  |
| Theorem 1.4: An explicit case | not in Lean |  |  |
| Lemma 2.1: One integral | not in Lean |  |  |
| Lemma 2.2: Sign changes | not in Lean |  |  |
| Lemma 2.3: Two tilts | not in Lean |  |  |
| Lemma 2.4: Equal sums | not in Lean |  |  |
| Lemma 3.1: One balance point | not in Lean |  |  |
| Lemma 3.2: The side of the limit | not in Lean |  |  |
| Proposition 3.3: The edges | not in Lean |  |  |
| Lemma 4.1: First bounds | not in Lean |  |  |
| Lemma 4.2: The key | not in Lean |  |  |
| Proposition 5.1: Two ratios cross at most once | not in Lean |  |  |
| Theorem 8.1: A determinant with a shift | not in Lean |  |  |
| Corollary 8.2 | not in Lean |  |  |

## Extra States in Rows

[PDF](growth/patterns/rows/rows.pdf), [guide](growth/patterns/rows/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Three infinite rows | not in Lean |  |  |
| Theorem 1.2: One point, two degrees | not in Lean |  |  |
| Theorem 1.3: Large spins | not in Lean |  |  |
| Theorem 1.4: Neighbouring shapes | not in Lean |  |  |
| Lemma 2.1 | not in Lean |  |  |
| Lemma 3.1: Three terms | not in Lean |  |  |
| Lemma 3.2: The test | not in Lean |  |  |
| Lemma 4.1: A bound | not in Lean |  |  |
| Lemma 4.2: A line | not in Lean |  |  |
| Lemma 5.1: The expansion | not in Lean |  |  |

## Every Extra State

[PDF](growth/patterns/every/every.pdf), [guide](growth/patterns/every/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Only at volume zero | not in Lean |  |  |
| Theorem 1.2: A real spectrum | not in Lean |  |  |
| Theorem 1.3: Two intervals | not in Lean |  |  |
| Theorem 1.4: The algebra | not in Lean |  |  |
| Lemma 2.1: The reflected space | not in Lean |  |  |
| Lemma 2.2: Norms of top vectors | not in Lean |  |  |
| Lemma 3.1: Shifted grids | not in Lean |  |  |
| Proposition 3.2: When the space is larger | not in Lean |  |  |
| Lemma 4.1: An even place | not in Lean |  |  |
| Proposition 4.2: The pattern | not in Lean |  |  |
| Lemma 4.3: No linear terms | not in Lean |  |  |
| Lemma 5.1: Only on $H$ | not in Lean |  |  |

## Two Products at Every Shape

[PDF](growth/patterns/shapes/shapes.pdf), [guide](growth/patterns/shapes/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Every shape | not in Lean |  |  |
| Theorem 1.2: One minimum at most | not in Lean |  |  |
| Theorem 1.3: The zero in motion | not in Lean |  |  |
| Theorem 1.4: An exponent with sines | not in Lean |  |  |
| Lemma 2.1: Convergence | not in Lean |  |  |
| Lemma 2.2: One pair dominates | not in Lean |  |  |
| Lemma 3.1: Two integrals | not in Lean |  |  |
| Lemma 4.1: Two situations | not in Lean |  |  |
| Lemma 4.2: Only upwards | not in Lean |  |  |
| Lemma 5.1: Equal differences | not in Lean |  |  |
| Proposition 5.2: A small sum | not in Lean |  |  |
| Proposition 5.3: A large sum | not in Lean |  |  |
| Proposition 6.1: Equal sums | not in Lean |  |  |
| Proposition 9.1: Two changes of sign | not in Lean |  |  |

## The Slope of the Boundary Determinant

[PDF](growth/patterns/boundary-slope/slope.pdf), [guide](growth/patterns/boundary-slope/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The slope | not in Lean |  |  |
| Theorem 1.2: Moments | not in Lean |  |  |
| Proposition 1.3: Both signs | not in Lean |  |  |
| Proposition 2.1: An integer degree | not in Lean |  |  |
| Lemma 3.1: Double sum | not in Lean |  |  |
| Lemma 4.1: Difference | not in Lean |  |  |
| Lemma 5.1: Limit | not in Lean |  |  |

## The Sharp Gap with a Repeated Outer Spin

[PDF](repeated_spin/repeated_spin.pdf), [guide](repeated_spin/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The sharp gap | not in Lean |  |  |
| Theorem 1.2: A line for a short spin | not in Lean |  |  |
| Theorem 1.3: Growth with the repeated spin | not in Lean |  |  |
| Lemma 2.1: Bounds for the weights | not in Lean |  |  |
| Lemma 2.2: A sum of squares | not in Lean |  |  |
| Lemma 2.3: A commutator | not in Lean |  |  |
| Lemma 3.1: The cost of a chain | not in Lean |  |  |
| Theorem 3.2: A sharp uniform bound | not in Lean |  |  |
| Lemma 4.1: The rank | not in Lean |  |  |
| Lemma 4.2: Only small labels matter | not in Lean |  |  |
| Lemma 4.3: Large $B$ | not in Lean |  |  |
| Lemma 5.1: A free first row | not in Lean |  |  |
| Theorem 5.2: One chain for each frequency | not in Lean |  |  |
| Lemma 5.3: A much larger pair | not in Lean |  |  |
| Proposition 5.4: Counting with whole numbers | not in Lean |  |  |
| Lemma 6.1: The spread | not in Lean |  |  |
| Lemma 6.2: Inverse moments | not in Lean |  |  |
| Lemma 6.3: Weights and labels | not in Lean |  |  |
| Lemma 6.4: A change of the pairing | not in Lean |  |  |
| Lemma 6.5: The last case | not in Lean |  |  |
| Proposition 7.1: The slice $J=\frac32$ | not in Lean |  |  |
| Theorem 8.1: A repeated spin | not in Lean |  |  |
| Lemma 8.2: The energy | not in Lean |  |  |
| Lemma 8.3: The price | not in Lean |  |  |
| Lemma 9.1: Rows and columns | not in Lean |  |  |
| Lemma 9.2: Two local inequalities | not in Lean |  |  |
| Lemma 10.1: The new weight | not in Lean |  |  |
| Lemma 10.2: A lower bound for the new weight | not in Lean |  |  |
| Theorem 12.1: A further range | not in Lean |  |  |
| Proposition 12.2: A large forward solution | not in Lean |  |  |

## How the Levels Move When the Spins Change

[PDF](moving_levels/moving_levels.pdf), [guide](moving_levels/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: Four spins | not in Lean |  |  |
| Theorem 1.2: Two equal spins | not in Lean |  |  |
| Theorem 1.3: A continuous motion | not in Lean |  |  |
| Proposition 1.5: A reduction of the sharp gap | not in Lean |  |  |
| Theorem 1.6: Passing through zero | not in Lean |  |  |
| Theorem 1.7: Slow levels need unused zeros | not in Lean |  |  |
| Lemma 4.1: The congruence | not in Lean |  |  |
| Lemma 6.1: The axes | not in Lean |  |  |
| Lemma 6.2: The rank | not in Lean |  |  |
| Proposition 6.3: A response formula | not in Lean |  |  |

## An Infinite Family of Extra States

[PDF](growth/patterns/family/family.pdf), [guide](growth/patterns/family/README.md)

| Statement | State | Lean | Note |
|---|---|---|---|
| Theorem 1.1: The family | not in Lean |  |  |
| Theorem 1.2: Two points | not in Lean |  |  |
| Theorem 1.3: How many | not in Lean |  |  |
| Theorem 1.4: Taking differences | not in Lean |  |  |
| Theorem 1.5: A convex sum | not in Lean |  |  |
| Corollary 1.6 | not in Lean |  |  |
| Proposition 3.1: The means | not in Lean |  |  |
| Lemma 4.1: Two minima | not in Lean |  |  |
| Proposition 4.2: The first moment | not in Lean |  |  |
