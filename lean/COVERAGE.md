# What is formalized, paper by paper

Every row compares a numbered statement of a paper with a Lean theorem. The numbers are those printed in the PDF files. They are the same in the versions published on 31 December 2026, which include the corrections listed in `FINDINGS.md`. "No hypothesis" means that the theorem does not take a finite
computation as an assumption: the kernel does the computation. This holds for all theorems of the seven papers. "Replaced" means that the Lean proof of the results that use the lemma goes
another way, so the lemma itself is **not** checked. All theorems use only `propext`, `Classical.choice` and `Quot.sound`.

## 1. The Volume Gap at Five-Valent Vertices (`VolumeGap`)

"Proved" means proved for all positive spins and without a hypothesis, unless the row says otherwise.

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 (normal form) | `normal_form` | proved |
| Theorem 1.2, Theorem 5.3 (the gap closes) | `closing_tendsto`, `closing_i`, `closing_ii`, `closing_ii_limit`, `closing_operator`, `vertex_gap_closes` | proved, for the matrix and for the operator |
| Theorem 1.3, Theorem 5.4 (one triple product) | `one_product_operator`, `one_product_operator_eq_iff` | proved |
| Theorem 1.4, Theorem 6.1 (equal weights), cases (a) to (g) | `equal_weight_gap`, `tone_closed`, `closedCase_iff` | proved, no hypothesis; (a) with the better constant `4.5579607` |
| Theorem 6.1, case (h), `j₁ = 5/2` with spins at most `35` | `five_halves_small` | proved, no hypothesis |
| Theorem 6.1, case (h), all spins at most `19` | `equal_weight_gap_small`, `small_range` | proved, no hypothesis; the finite computation for `3 ≤ j₁ ≤ 19` is `small_range`, in the kernel |
| Theorem 3.1 (four-valent law) | `four_valent_operator`, `four_valent_operator_eq_iff` | proved |
| Lemma 3.2 (Stark spectrum) | `stark_hasEigenvalue_iff`, `qmin_stark` | proved |
| Lemmas 3.3, 3.4, 3.5 | `fourSq_eq`, `jacobi_site_scaling`, `site_scaling`, `multiplier_F` and the other `multiplier_…` | proved |
| Lemma 4.1 (relabelling) | `moveMatrix_volumeQ` | proved |
| Proposition 4.2 (sign vectors) | `card_chirotope`, `chirotope_realised`, `sign_orbits` | proved, in the kernel |
| Lemma 4.3 | `collapse` | proved |
| Proposition 4.4 (the grid) | `operator_eq_grid`, `gridMatrix_eq_zero_of_colour` | proved |
| Proposition 4.5 (symmetry) | `equal_weight_formulas`, `gridMatrix_perm`, `charpoly_perm` | proved |
| Lemma 5.1 (even chains) | `even_chain`, `det_even_chain` | proved, with multiplicities |
| Proposition 5.2 | `closingMatrix_eq_jacobi` | proved |
| Theorem 6.2 (Heron-Stark) | `heron_stark` | proved |
| Lemma 6.3 | `GapAtLeast.scale` | proved for symmetric matrices that join two colours, the form that is used |
| Lemma 6.4 | `gap_two_sqrt_mu`, `heronMu_lower`, `heronMu_unique` | proved; for a region with one colour only, where `μ` is a minimum over an empty set, `T = 0` |
| Theorem 6.5 (closed regions) | `closed_region_mu` | proved |
| Theorem 6.1 (e), and which tuples it covers for integral `j₁` | `tone_closed`, `closedCase_iff` | proved; the text means tuples with an integral sum of the spins |
| Lemma 6.6 | `one_sided_stark` | proved |
| Theorem 6.7 (windows), Corollary 6.8 (ladders) | `stark_window`, `stark_window_sharp`, `ladder_gap`, `ladder_gap_mu` | proved; the window proof has no bisection in `m` |
| Lemma 6.9 (inner and outer pairs) | `inner_outer_even`, `inner_outer_odd` | proved |
| Theorem 6.10 (`j₁ = 1/2`, `6√2/π`) | `spin_half_gap` | proved with the larger sharp constant `4.5579607` |
| Proposition 6.11, Theorem 6.12 (`j₁ = 1`) | `pencil_one`, `spin_one_gap`, `spin_one_gap_sqrt_two` | proved, with `4√2` in place of `4.558`; no computation |
| Proposition 6.13 (zigzag structure) | `zigzag_structure`, `zBlock_gram_sub` | proved |
| Theorem 6.14 (`j₁ = 3/2`), `q ≥ 3.7` | `three_halves_gap` | proved, no hypothesis |
| Theorem 6.14, the second claim (`7.18` for outer spins at most `20`) | `three_halves_gap_twenty` | proved, no hypothesis |
| Theorem 6.15 (`j₁ = 2`) | `spin_two_gap` | proved, no hypothesis |
| Theorem 7.1 (pencil) | `pencil_forms`, `pencilB_scalar`, `pencilB_beta`, `pencil_spectrum` | proved |
| Theorem 7.2 (slope) and the characteristic polynomial of `U_z` | `slope_family`, `qmin_slope_family_bounds`, `slope_le`, `uz_charpoly` | proved |
| Theorem 7.3 (three bounded legs) | `bounded_legs_gap`, `bounded_legs_small` | proved, no hypothesis; the finite calculation is `boundedLegsCheck`, in the kernel |
| Theorem 7.4 (sublinear growth) | `qmin_growth_half`, `qmin_growth_half_tendsto`, `qmin_growth_one` | proved |
| Theorem 8.1 (six edges) | `six_vertex`, `six_kernel`, `six_gap_closes`, `six_bound_size` | proved |
| Theorem 9.1 (Rovelli-Smolin) | `rovelli_smolin_gap`, `giesel_thiemann_gap` | proved |
| Proposition 11.1 | `link_eq_ladder`, `ladder_defect` | proved |
| Theorem 11.2 (the su(2) ladder without defect) | `su_two_ladder_split`, `su_two_ladder_gap`, `ladderBlock_singularValues_mono`, `ladderChain_bottom`, `su_two_ladder_sharp` | proved, in coordinates `V_d = ℝⁿ` |
| The two conjectures of Section 11 | none | open problems |
| Lemma C.1 (shape of the chain) | `chain_shape` | proved |
| Lemma D.1 (discrete Hardy inequality) | `discrete_hardy` | proved |
| Lemma D.2 (identical pairs) | `identical_pairs` | proved by another argument, which gives a constant four times better |
| Lemma B.1 (end weights) | `stark_basis` | in the form in which it is used |
| Lemma B.2 (window identity) | `rail_dichotomy` | replaced by another argument, which covers half-integer `j`, the case that the corrected text adds |
| Lemma E.1 (all-tall pairings) | `lemma_E1` | proved |
| Lemma E.2 (regimes) | `lemma_E2`, `lambda_eq_smin`, `lemma_E2_R4_empty` | proved as corrected on 31 December 2026: in the row R4 zigzag 1 can be empty, for example at the spins `(3/2; 1/2, 1/2, 1/2, 2)`; its imbalance is then `0` and it has no type |
| Proposition E.3 (coupling identity) | `proposition_E3`, `link_table` | proved, with the table of the links |
| Corollary E.4 | `corollary_E4`, `corollary_E4_T` | proved, for all matrices with the coupling identity and for the blocks of `T`; injectivity is assumed, as `1/λ_min` requires |
| Lemmas E.5, E.6, E.7 (chains) | `lemma_E5`, `lemma_E6`, `lemma_E7` | proved for all bidiagonal chains with nonzero matched links; Lemma E.5 needs `ℓ_c > 0`. The zigzags are not rewritten as these chains |
| Lemma E.8 | `lemma_E8`, `lemma_E8_T` | proved |
| The estimates and the computation of Appendix E | none | replaced by the tail estimate `tail_gap` and a computation in the kernel |
| Theorem F.2 (ownership) | `F2_ownership` | proved for every `S` and both colour classes |
| Lemma F.3 (chains) | `F3_ranges`, `F3_links`, `F3_mirror`, `F3_coupling`, `F3_types`, `F3_wide`, `F3_wide_condition`, `F3_wide_counterexample` | proved as corrected on 31 December 2026; the last one shows why the condition `m₁ + 2 ≤ n₂` was added |
| Lemma F.4 (routing) | `F4_routing`, `F4_sizes` | proved |
| Lemma F.5 (chain bounds) | `F5_chain_bounds`, `F5_constants` | proved |
| Lemma F.6 (coupling and two stages) | `F6_coupling`, `F6_coupling_printed`, `F6_two_stages` | proved, with the `𝖶` that the corrected text prints |
| The computation and the tail in the proof of Theorem 6.15 | none | replaced by the tail estimate `tail_gap` and a computation in the kernel |
| Lemma F.1 | `row_diagonal_formula`, `zBlock_gram_sub` | proved |
| Lemma G.1 (structural stability) | `structural_stability` | proved |
| Proposition H.1 | `AppH.proposition_H1`, `IsSixBasis.ladder` | proved: a real basis exists, and in every real basis the entries are the printed ones up to signs |
| Lemma H.2 (quasimode) | `AppH.lemma_H2`, `AppH.lemma_H2_sqrt_two` | proved for all odd `n` and all signs, also with `√2` for `√3` |
| Lemma H.3 (determinant) | `AppH.lemma_H3` | proved; the formula for `𝖳_rest` needs `n ≥ 3` (`AppH.lemma_H3_one` is the case `n = 1`) |
| Lemma H.4 (cone) | `AppH.lemma_H4` | proved |

## 2. A Uniform Volume Gap at Equal Weights (`UniformGap`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 | `uniform_gap` (operator), `uniform_gap_matrix` | proved, no hypothesis |
| Corollary 1.2 (classification of the vertices) | `volumes_accumulate_iff_halfspace`, `vertex_gap_iff_halfspace` | proved, no hypothesis |
| Lemma 2.1 | `gridMatrix_eq_DZD`; the grid is the operator: `VolumeGap/OperatorGrid.lean` | proved |
| Lemma 2.2 | `comm_src`, `comm_tgt` | proved |
| Lemma 3.1 | `Z_norm_le` | only the norm bound that is used, with `2B` for each chain pair |
| Lemma 3.2 | `free_row_exists`, `free_row_unique` | proved |
| Lemma 4.1 | `join` | proved for the coefficients that the paper uses later |
| Proposition 5.1 | `Upper.lean` | proved |
| Lemmas 6.1, 6.2 | `near_cost`, `corner` | proved; `corner` says that a multiplier exists |
| Proposition 7.1, Lemmas 7.2 to 7.5 | `middle`, `quadratic`, `margin`, `weight`, `mid_cost` | proved, some constants looser than in the text |
| Proposition 8.1, Lemma 8.2 | `Outer.lean`, `OuterWeight.lean` | proved, some constants looser than in the text |
| Section 9 | `lower_test` | proved |

## 3. The Sharp Five-Valent Gap at Common Spin One Half (`SharpHalfGap`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 | `sharp_gap`, `sharpQ_strictMonoOn`, `sharpQ_two`, `sharp_gap_all` | proved, no hypothesis |
| Theorem 1.2 | `phase_card`, `phase_quantisation`, `phase_count`, `phase_expansion`, `phase_limit` | proved, no hypothesis |
| Lemma 2.1 (odd dimension) | `odd_lemma` | proved |
| Lemma 3.1 (approximation of the coefficients) | `lemma_approx` | proved, with one constant for all `M ≥ 1` and both `d` |
| Lemma 3.2 (matching) | `lemma_match`, `angles_spec` | proved; the angles solve the integrated equation, because the coefficients are only integrable |
| Lemma 4.1 (the right phase) | `lemma_moment` | proved |
| Lemma A.2 | `lemma_finite`, `finite_integrable`, `coefD_eq_add` | proved with the printed constants |
| Proposition A.1, second family, and first family for `M ≥ 50000` | `second_ratio_lt`, `first_ratio_gt` | proved |
| Proposition A.1, the crossing at `M = 10844` | `crossing'` | proved, no hypothesis; the levels `M < 50000` are `crossingCheck`, checked in the kernel |

## 4. The Three-Spin Limit of the Five-Valent Volume Operator (`ThreeSpin`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, part 1 (and that the bound is attained) | `three_spin_mixed_or_equal`, `three_spin_attained` | proved, no hypothesis |
| Theorem 1.1, part 2 | `three_spin_ordered` | proved, no hypothesis |
| Theorem 1.1, part 3 (smallest spin at most 20) | `three_spin_small'` | proved, no hypothesis; the finite calculation is `finiteShells`, in the kernel |
| Lemma 2.1 | `ray_basis`, `isUzEigenvalue_iff`, `isUzEigenvalue_perm` | proved directly for the operator, not as a limit |
| Proposition 2.2 | `ray_nullity`, `finite_nullity` | proved |
| Lemma 3.1 | `column_bound`, `column_general` | proved |
| Proposition 3.2 | `ray_equal`, `ray_equal_sharp` | proved |
| Lemma 4.1 | `ray_interp` | proved |
| Propositions 4.2, 5.1 | `ray_one`, `ray_two` | proved; 5.1 with another split of the cases |
| Proposition 6.1, Lemma 6.2 | `ray_moment`, `moment_of_three_mul_le`, `ray_lift` | proved |
| Theorem 7.1 | `symmetric_pencil` | proved |
| Section 7, the intercepts, equation `q_i = 4H_s ν + 4κ_i + O(1/H_s)` | `intercepts`, `intercepts_at`, `kappa_list`, `eightT_symmetric` | proved, with multiplicities |
| Section 7, the intercepts for `M` and `-M`, and for a simple level at weight zero | `kappa_reverse`, `intercepts_reverse`, `kappa_zero`, `intercept_zero` | proved |
| Section 7, the compression of `K` to the kernel of `U_z` vanishes | `compression_vanishes`, `compression_form`, `zero_cluster` | proved |
| Section 7, the bound for moving triples | `norm_bounds`, `moving_bound`, `moving_liminf`, `moving_exceptional` | proved; the condition `s - M ≥ A` is not needed |
| Section 7, the two extremal rays | `qmin_intercept`, `extremal_rays` | proved |
| Theorem A.1 | `rank_away`, `rank_example`, `rank_example_matrix` | proved by another argument; the last one is the printed 5×5 matrix |
| Appendix A, the identities at zero | `tower_vanishes`, `tower_first`, `tower_weight`, `uzDagger_spec`, `uzDagger_unique` | proved |
| Theorem B.1 | `uz_invertible_iff`, `arithmetic_spectrum`, `uz_charpoly` | proved |

## 5. The Sharp Slope on Every Fixed-Difference Ray (`SharpSlope`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 and the slope of a ray | `sharp_slope'`, `ray_slope'`, `ThreeSpin.ray_asymptotic` | proved, no hypothesis |
| Theorem 1.2 (finite spins) | `finite_region'`, `finite_region_any_order` | proved, no hypothesis, for the outer spins in any order |
| Weighted extension | `weighted_extension'` | proved, no hypothesis |
| Lemma 2.1 (vertical) | `vertical` | proved |
| The two interval checks and the 11 270 triples | `firstStepCheck`, `laterStepsCheck`, `smallTriples` | proved in the kernel |
| Proposition 8.1 | `transfer_cost_le`, `transfer_cost_asymp`, `transfer_fraction_asymp`, `maxTransfer_tendsto` | proved; the limits of lines 1114 to 1146 (`uniform_gap/slope/slope.tex`) are replaced by an exact model |
| Theorem 9.1 | `logarithm_necessary`, `optimal_unique`, `maxMin_tendsto` | proved; the cutoffs and Riemann sums of the text are replaced |
| Section 9.1, the minimum without a degree condition | `noCutoff_min` | proved |

## 6. The Cost of Lower Degrees in the Five-Spin Problem (`LowerDegrees`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 (the five-spin bound) | `spin_growth`, `spin_growth_any_order` | proved, no hypothesis, for the outer spins in any order |
| Theorem 1.2 (the cost of `L` layers) | `layer_cost`, `transfer_excess` | proved, no hypothesis |
| Theorem 1.3 (simultaneous extension) | `simultaneous_extension_all` | proved, no hypothesis, for the three weights and every `D`; `simultaneous_extension` is the case `D - A` integral, with rational weights |
| Lemma 2.1 (freezing the coefficients) | `lemma_freeze`, `lemma_freeze_transfer` | proved, with weaker hypotheses than printed; the theorems use `profile_binomial` and `profile_ends` instead |
| Proposition 5.1 (the disk problem) | `disk_minimiser`, `two_mul_lt_diskMin`, `all_layers_limit` | proved |
| Theorem 5.2 (the transition) | `transition` | proved |
| Section 6 (the two endpoint weights) | `profile_ends` | replaced: one argument with explicit barriers for all sizes |
| Proposition 8.1 (`2.471 < ℰ₁ < 2.485`) | `disk_value_unconditional` | proved, no hypothesis; `diskCertificates` is checked in the kernel |

## 7. Square-root growth in the five-spin crossover (`SquareRootGrowth`)

These are the two drafts `growth.tex` and `diameter.tex`. That they are the seventh paper is an assumption.

| Statement | Lean | Status |
|---|---|---|
| `growth.tex`, Theorem 1.1 | `family_gap`, `family_levels`, `family_count` | proved, no hypothesis |
| `growth.tex`, Theorem 1.2 (the trial inequality) | `family_trial` | proved, no hypothesis |
| `growth.tex`, the number `3.137237` | `family_number` | proved, no hypothesis; `trialCertificate` has its own trial function in place of the one in `trial.txt`, and the kernel computes its norms |
| `growth.tex`, the lemmas of Sections 4 to 8 | none | replaced in part: an exact column identity in place of the Fourier transport |
| `diameter.tex`, Theorem 1.1, positive levels exist, the upper bounds | `diameter_ne_zero`, `diameter_levels` | proved, no hypothesis |
| `diameter.tex`, Theorem 1.1, the lower bound and the count | `diameter_gap`, `diameter_count` | proved, no hypothesis |
| `diameter.tex`, Theorem 1.1, all parts, for the outer spins in any order | `diameter_any_order` | proved, no hypothesis |
| `diameter.tex`, the lemma on the inverse on the first cone and Section 4 | `firstCorner` | replaced: the smallness at the first corner is proved by a ladder between the bottom labels, without the `ℓ⁸` bounds of the lemma |
| `diameter.tex`, Section 3 (two residues) | `mixedMoments` | replaced: a cutoff in the product eigenbasis in place of the polynomials and the density argument |
| `diameter.tex`, Section 5 (the second corner), the row bound and the base estimate | `Wave.wave`, `baseBand` | proved along the text; the row bound is stated for the integral formula of the kernel |
| `diameter.tex`, Section 6 (the tail) | `tailBound` | proved, with other weights in places |

## Claims in the running text that have no Lean counterpart

Only numbered statements are covered above. Among the claims without a number, these are not formalized:

- *Square-root growth*, the section on low states: relative compactness.

## Conventions

- The operator of paper 1 carries the factor `-4i` with Hermitian triple products, that of paper 2 the factor `4`. They differ by `-i`, so
  their eigenvalues have the same moduli, and the statements are about moduli.
- `gridMatrix 2 2` is `8T` in a recoupling basis; `isInvEigenvalue_iff_grid` and `GapAtLeast.normalForm` pass from the matrix to the operator.
  Where a theorem has the outer spins in increasing order, `gridMatrix_perm`, `gap_perm` and `charpoly_perm_aux` give the other orders.
- `qmin 0 = 0`. All families in the statements are nonzero.
- `D` in the bounded-diameter theorem bounds the doubled differences.
