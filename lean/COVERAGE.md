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
| Proposition 8.1 | `transfer_cost_le`, `transfer_cost_asymp`, `transfer_fraction_asymp`, `maxTransfer_tendsto` | proved; the limits of lines 1114 to 1146 (`uniform_gap/archive/slope.tex`) are replaced by an exact model |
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

# Papers 8 to 25: the drafts on the half-strip

The drafts in the version of commit `d31697e`. Those of papers 8 to 20 are now in `../uniform_gap/archive/`, and those of papers 21 to 25 in `../uniform_gap/growth/patterns/`. The sections below use the numbers of the drafts; `../uniform_gap/statements.md` has the numbers of the current papers. Only finished papers have a section here; `PLAN.md` has the state of the others. "Proved" has the same meaning as above.
The spins are doubled natural numbers, and the levels are numbered from zero.

## 8. The Spectrum on the Half-Strip (`HalfStrip`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the operator | `family_operator` | proved: closable, bounded below in norm, a compact graph domain, and `σ_k` are its positive singular values |
| Theorem 1.1, the limits (4) and their uniformity | `family_levels_limit`, `family_levels_uniform` | proved, no hypothesis, with multiplicities |
| Theorem 1.1, continuity in `c` | `familySigma_continuous` | proved |
| The number below `3.09` | `family_number`, `family_levels_limit` | proved, no hypothesis; the trial function has its own rational certificate, which the kernel checks |
| Lemma 2.1 | `sampling`, `compactness` | proved for all patterns, in terms of the pairs in `InDomain` |
| Lemma 3.1 | `half_local`, `half_density` | proved |
| Proposition 3.2 (density at infinity) | `tail_free` | proved, for every shift `λ`, by another argument (`HalfStrip/FREETAIL.md`): the tail is made flat at the critical frequency by a causal contraction, and the outer part vanishes at the free wall |
| Lemmas 4.1, 5.1, 6.1, 7.1 | none | replaced: they serve the proof of Proposition 3.2 in the text |
| Theorem 8.1 (convergence in operator norm) | `family_norm_convergence` | proved |
| Corollary 8.2 (minima over an interval) | `family_minimum` | proved, with the accumulation points of the minimising parameters |
| *The Square-Root Law*, Corollary 23.1 (the trial inequality with the limit) | `family_test` | proved: for the spins `(j - 1/2, j, j, j)` the limit of `q₁ / (J √j)` exists for every `c > 0`, with the upper bound for every trial function |
| Proposition 9.1 (convergent upper bounds) | `polySigma_converges`, `polyTrial_rational`, `pieceSigma_converges`, `pieceTrial_rational` | proved, for polynomials and for rational breakpoints; for `k` counted from zero the dimension suffices when `k + 1 ≤ (D + 1) D` |

## 9. Which Angular Modes Reach the Far End? (`AngularModes`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 | `low_spectrum`, `modeLevel_zero` | proved, no hypothesis, with multiplicities; it is the case `m = 0`, `n = 1/2` of the theorem of paper 12 |
| The first four limits for `λ = 1`, `-1`, `3` | `first_four` | proved |
| The iterated limit for the finite levels | `iterated_limit` | proved |
| Lemma 2.1 (continuation) | `right_exists` | proved for the general pattern of paper 12 |
| Lemmas 3.1, 3.2 (mass and traces) | `right_mass`, `right_dual` | replaced: the mass at the right end follows from a compactness, and the traces are excluded by duality |

## 10. Harmonic Numbers in the Five-Spin Gap (`HarmonicGap`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 | `harmonic_difference` | proved, no hypothesis. It is deduced from the phase rule of paper 14, not from the difference of masses |
| The first levels increase with the shift | `gaps_increasing` | proved |
| The quotient for negative shifts tends to two | `negative_ratio` | proved |
| The effective length | `effective_length` | proved |
| Proposition 2.1 (reduction to masses) | `profile_isProfile`, `profile_decay`, `massDiff_integrable`, `massDiff_eq` | in part: the profiles exist, are unique and decay, and the integral of the difference of masses is `H_k`. That the limit in (main) equals this integral follows from Theorem 1.1, but is not stated separately |

## 11. Four Outer Spins at Fixed Differences (`FixedDifferences`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the operator | `strip_operator` | proved |
| Theorem 1.1, the limits and their uniformity | `levels_limit`, `levels_uniform` | proved, no hypothesis, with multiplicities |
| Theorem 1.1, continuity in `c` | `sigma_continuous` | proved |
| Theorem 1.1, all pairings give the same list | `pairing_independent` | proved |
| Lemma 2.1 | `sampling`, `compactness` | proved, in terms of the pairs in `InDomain` |
| Lemma 3.1 (two zero sides) | `corner_closed` | the consequence that the proof uses, for every `m`: the pair can be cut off at the corner in graph norm. The estimate with the functionals `b_j` is not stated separately |
| Lemma 4.1 (the free corner) | `corner_free` | replaced: the cutoff at the free corner is proved without the formula with Legendre polynomials |
| Proposition 5.1 (density at infinity) | `tail_closed`, `tail_free` | proved for a closed and for a free wall and every `λ`. The bound (rotation) is not stated separately |
| Theorem 6.1 (norm convergence with the kernel) | `norm_convergence` | proved, with the dimension of the kernel |
| *The Square-Root Law*, Corollary 22.2 (convergence of the inverse) | `inverse_convergence` | proved, for every pattern with `m = 0` and for integral common spin with two outer spins of each residue; the strip then has no kernel for any `c > 0`, by `stripGraph_ker_zero` |

## 12. Which End Is Free? (`FreeEnd`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the limits of the levels | `low_levels` | proved, no hypothesis, with multiplicities |
| Theorem 1.1, the nullity | `nullity` | proved, for every `c > 0` |
| Lemma 2.1 (the left end) | `left_exists`, `left_unique`, `left_estimate` | proved, with integrated traces in place of the norm of the closed graph |
| Lemma 3.1 (the right end) | `right_exists`, `right_dual` | the solutions exist as in the text; the converse is replaced by a dual solution for the frequencies that are not free |

## 13. Three Harmonic Numbers (`ThreeHarmonic`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 and Theorem 7.1 | `second_term` | proved, no hypothesis, for every pattern with half-odd common spin. It is deduced from the phase rule of paper 14 |
| *One Phase for the Low Levels*, Corollary 1.2 (the error `O(L⁻³)`) | `second_term_cubic` | proved, for every pattern with half-odd common spin |
| Corollary 1.2 | `winner`, `winner_grids` | proved, on the strip and on large grids |
| Corollary 1.3 | `fixed_diameter` | proved, with one bound for `c` for all patterns of the diameter |
| *One Phase for the Low Levels*, Corollary 11.3, the harmonic cost | `fixed_diameter_cost` | proved |
| Corollary 7.2 | `reflection` | proved |
| The table of small costs | `cost_le_two`, `shape_of_shifts` | proved |
| Lemma 2.1, Proposition 3.1 | none | not used: the second term comes from the slope of the phase, `slope_half` |

## 14. One Equation for the Five-Spin Strip (`PhaseRule`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the levels | `phase_rule`, `approx_unique`, `labelled` | proved, no hypothesis |
| Theorem 1.1, the levels are simple | `levels_simple` | proved |
| Theorem 1.1, the eigenfunctions | `Separation.every_wave_separates` | proved with paper 15, for the same operator: the singular space of every level `σ > 0` is spanned by pairs built from two solutions of the ordinary differential equation. By `levels_simple` a fixed level has one such pair for small `c`, up to a factor. In this library `linear_test` states only that the level is a singular value |
| The effective length, display (4) | `effective_length` | proved |
| Proposition 2.2 and Lemma 3.1 (the linear test) | `linear_test` | proved |
| Lemma 2.1 (solutions in the sector) | none | replaced: the growing coefficient is defined by a limit, without the matrix of the continuation |
| Lemma 4.1 (the ratio of the coefficients) | `connection` | proved, with the error as a factor `1 + O(ρ L^N)` |
| Corollary 6.1 | `integral_lengths`, `integral_winner`, `integral_diameter`, `integral_diameter_one` | proved |
| The slopes of the phase | `slope_half`, `slope_one`, `slope_example`, `diffCost_values` | proved |

## 15. Completeness of Separation (`Separation`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1: the singular space of each level `σ > 0` is spanned by the products with `4 Im E = σ`, for every length | `every_wave_separates` | proved, no hypothesis. The Lean proof does not follow the levels in the length: the self-adjoint operator commutes with a second one, and a common eigenvector on the finite singular space is a product |
| The products for different `E` are independent | `products_independent` | proved |
| Theorem 1.1: global real analytic branches, one for each record of the phase rule, with multiplicities and the phase expansion | `global_branches` | proved, no hypothesis. The bound for `L σ(L)` on a branch comes from a count: each low pair has an integer label, two branches with the same label never meet, and each label has arbitrarily many low levels |
| Proposition 2.1 (where the mass lies) and the lemmas of its proof | none | not formalized; the paper uses them for the branches, and the Lean proof does not need them |

## 16. A Crossing at the Bottom of the Strip (`LevelCrossing`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1: the two lowest levels cross at a length `L*` in an interval of width `10⁻¹⁴`, with the common value and both slopes | `lowest_levels_cross` | proved, no hypothesis. The numbers are certified in the kernel with integer balls (`Run*.lean`) |
| The two branches without the statement on the order | `Loc.two_branches` | proved |
| Lemma 2.1 (the third level for `L ≥ 11`) | `Third.third_level` | proved in the interval that contains `L*`, which is all that Theorem 1.1 needs |
| Lemma 3.1 (the linear test) | `linear_test` (paper 14), `Loc.singular_g` | proved |

## 17. Hearing the Four Outer Spins (`HearingSpins`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 | `strictly_ordered`, `one_level_determines` | proved, no hypothesis, for any two levels of any two patterns |
| Theorem 5.1 | `first_exponential_term`, `bracket_neg` | proved. The first order in `ρ` comes from explicit corrections of the two model solutions and a Wronskian over one period |
| Theorem 3.1 (the exact length derivative) | `length_derivative` | proved, for real `n`, `λ` and a natural number `m`. The derivative in the length comes from the exact ratio of two averages at two lengths, not from a derivative of the solutions |
| Proposition 4.1: the first order of a branch, `E = κ²/4 + t τ / (κ² - 1) + O(t²)` | `energy_first_order` | proved, with the existence of the branch. A Wronskian and one identity for `cosh w` replace the lattice of solutions |
| Proposition 4.1: the period trace is the same for the three pairings | `trace_perm` | proved, for all real `ρ` and complex `E`. An integral transform over one period maps the solutions for one pairing to those for another; it replaces the formal series |
| The product `τ` for sorted spins, display (3) | `tau_sorted`, `shape_of_tau`, `shape_of_diffs` | proved |
| The phase determines the frequency and the differences | `phase_determines` | proved |
| Reflected patterns: the larger upper gap has the smaller levels | `upper_gap_wins` | proved |

## 18. Six Coefficients of One Level (`SixCoefficients`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the expansion | `two_corrections`, `phase_expansion`, `coeffD_zero` | proved, no hypothesis |
| Theorem 1.1, `b_r` is irrational | `secondCorr_form`, `secondCorr_irrational`, `zeta_three_irrational` | proved. Apéry's theorem is proved here, because Mathlib does not have it |
| Theorem 1.1, `b_r` determines `r` | `frequency_of_secondCorr` | proved |
| Theorem 1.2 | `expansion_exists`, `six_coefficients` | proved, for the expansion in `σ`. The remark on the expansion of `σ` in `1/L` is not stated |
| Lemma 4.1 | `multiset_eq_of_polygamma_sums`, `diffs_of_coeffs` | proved |
| The tie of Section 3 | `tie` | proved |

## 19. Which Wave at Zero? (`ZeroWaves`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the standing waves: solutions for every frequency and every real energy, with the normalisation at infinity, analytic in the energy | `exists_waves` | proved, no hypothesis, for both ends and integral or half-odd common spin. Solutions are weak solutions with a cutoff in the domain of the operator (`IsPairSolution`) |
| Theorem 1.1, the overlaps, display (6), and the mass through `Y` | `overlaps` | proved |
| Theorem 1.2: pure source at a free frequency, pure adjoint at the others, the least mass, the deficits of display (7) | `wave_at_zero` | proved |
| Section 5 (from the masses to the levels) | none | not stated here; the levels are Theorem 1.1 of paper 14 (`phase_rule`) |
| Theorem 6.1 (the angular products are rational) | `exists_source`, `IsSource.equation`, `angular_rational` | proved |

## 20. All the Waves of One End (`WaveTransform`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1: the standing waves resolve the nonzero spectrum, with the kernel, the diagonal form and the formula for the adjoint | `standing_waves_resolve` | proved, no hypothesis |
| Theorem 1.2, no zero modes for half-odd common spin | `no_zeroModes` | proved |
| Theorem 1.2, every mean on a compact interval occurs, with a bound | `left_interior`, `right_interior` | proved, without the wave transform |
| Theorem 1.2, the defect: a compact positive operator of norm below one | `interior_defect` | proved, without the wave transform |
| Theorem 8.1: the whole remaining cylinder, with the limit of the operator and of its norm | `remaining_cylinder` | proved |

## 21. Two Reflections at Fixed Common Spin (`TwoReflections`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1: the phase rule for the low levels at a fixed common spin, with an error `O(M^{-η})` | `fixed_spin_rule`, `prediction_unique` | proved, no hypothesis, for every pattern of the four outer spins |
| Lemma 2.1 (the solution at the low end and its reflection `R_L`) | `left_solution`, `left_solution_strong` | proved, with the error `O(N^{-3/4})`. The proof is algebraic and stays on the grid; it uses no integrals over the plane |
| Lemma 3.1 (the solution at the high end and its reflection `R_R`) | `right_solution`, `right_solution_both` | proved |
| The gluing of the two reflections, `glue_identity` | `glue_identity` | proved |
| Lemma 4.1 (the quasi-modes) | `fixed_quasi_mode` | proved in the form that some level is close to the prediction of each record |
| No other small levels | `fixed_low_levels`, `nullity_fixed` | proved, by compactness |
| Every fixed level is simple for large spins, and its eigenvector is close to an explicit wave | `fixed_levels_simple`, `fixed_wave_explicit`, `cluster_wave` | proved. The text uses them in the later papers |
| Appendix A (two columns) | `least_level_plus`, `least_level_minus`, `least_level_exception` | proved; the formula fails in one case, see `FINDINGS.md` |

## 22. The Three Pairings on One State (`ThreePairings`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1: every ordered product of functions of the six observables acts as `w(X₂₃)`, and `X₂₃` is uniformly distributed on `[0, 1]`; each function is continuous or the indicator of an interval | `one_variable` | proved, no hypothesis |
| Lemma on simple levels: every fixed initial segment of the positive spectrum is simple for large spins | `levels_simple` | proved. The lower bound `L⁻⁴` for the differences of the numbers `2rp` is not stated |
| Lemma on the wave in either side pairing | none | not proved in this form. The proofs use the wave in one order of the outer spins (`TwoReflections.Count.cluster_wave`), and the other pairings follow from the first order of `D` (`Wave.d_zero`) |
| Lemma on two overlapping pairs: `‖QP‖ ≤ √(pq / (d₂ d₄))` | `overlap_le` | proved |
| Corollary, first part: the off-diagonal elements between two fixed signed records | `off_diagonal` | proved, with phases of the eigenvectors that are the same for all products |
| Corollary, second part: uniform convergence on the vectors orthogonal to the kernel with `‖8Tψ‖ ≤ C (M / L) ‖ψ‖` | `uniform_low` | proved for continuous functions; interval indicators are not included here |

## 23. Prescribing the Mean up to the Boundary (`PrescribedMean`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1, the mean is injective, with a closed range of codimension `n` | `left_injective`, `left_codimension` | proved, no hypothesis |
| Theorem 1.1, the obstructions are analytic, also at `z = 0`, and vanish there | `left_obstruction` | proved |
| Theorem 1.1, every mean on `(0, Y)` occurs | `left_bounded` | proved |
| Theorem 1.1, the cost for `Y → 0` | `left_short` | proved. For `n > 0` the lower bound comes from a cut-off explicit solution of the corner equation |
| Theorem 1.1, the cost for `Y → ∞` | `left_long` | proved |
| Theorem 1.1, the case `n = 0` | `left_zero` | proved |
| Theorem 1.2, the range is dense and proper, with the impossible mean | `right_dense`, `right_impossible` | proved |
| Theorem 1.2, the costs for `S → -∞` | `right_cost` | proved |
| Theorem 1.2, the full right mean is not onto | `right_not_onto` | proved |
| The two lemmas for the corner, and the basis of the obstructions by `n` linear problems | none | replaced by an index argument (`LeftCount.lean`); the basis is not constructed |

## 24. The Other Conserved Quantity (`ConservedQuantity`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1: `t(u)` commutes for all arguments, its coefficients are `T` and `Q`, and `[Q, T] = 0` | `transfer_commute`, `transfer_eq`, `opQ_opT_comm` | proved |
| Theorem 1.2: for four equal outer spins the digamma sum commutes with `t(u)`, `T` and `Q` | `digammaSum_commute`, `digammaSum_comm_opT_opQ`, `pairSpin_spec` | proved |
| Theorem 1.3: `𝒬 + i𝒯` has the value `(r + ip)² + O(M^{-1/4} (log M)⁴)` on a fixed low level | `reading` | proved, no hypothesis. The operator is tested against one packet in the middle of the grid; the other orders of the outer spins follow from `order_map` |
| Theorem 1.4: the value of the digamma sum, for some `η > 0` | `digamma_value`, `half_sum` | proved, no hypothesis. The state itself, cut to its middle rows, is the test vector; the exact ground state identity of one sector replaces the wave packet and the theorem on recoupling as a multiplier |
| Proposition 2.1 (exchange of two sites) | `exchange` | proved |
| Proposition 4.1 (the links of `Q`) | `links_of_Q` | proved |
| Corollary 6.1: the limits `U(l)²`, the first correction to the mean, and for `J = 1` the values and the constant `1.44529…` | `mean_correction`, `share_one`, `mean_constant` | proved |
| Lemma 5.1 (the quartic operator in the middle) | none | replaced by an estimate for one packet, `Middle.packet_pattern` |

Theorem 1.4 and Corollary 6.1 use lemmas from the folders `ThreePairings` and `PairingMeasurements`. The second folder belongs to the paper *What the Three Pairings Measure*, section 25.

## 25. What the Three Pairings Measure (`PairingMeasurements`)

| Statement | Lean | Status |
|---|---|---|
| Theorem 1.1 (order one), for the operators of all three pairings: the weights of the sectors `H = ±r`, `D_i` and `W_i(s)` on the state | `order_one`, `exists_record` | proved, no hypothesis, uniformly for `s` in compact intervals |
| Theorem 5.1 (all three pairings), ordered products of `W_i(s)`, of bounded continuous functions of the `D_i` and of functions of `H` | `ordered_products` | proved |
| Theorem 1.2, the levels of `D` in the sectors `H = ±r` | `box_levels` | proved |
| Theorem 1.2, the probabilities, their sum and their closed form | `box_probability`, `box_total`, `boxProb_eq` | proved |
| Theorem 1.3, the constants `C = 1.36807…` and `V = 0.49861…` | `const_values` | proved |
| Theorem 1.3, mean and variance of `D`, given `H = ±1` and without this condition | `conditional_mean`, `unconditional_mean` | proved for every level. The proof uses that the state is an exact eigenvector of the sum of the digamma functions, not Theorem 9.1 |
| Theorem 6.1, the number of levels below a fixed energy, and the lower bound for `D` | `levels_below` | proved in each sector. The second part, the trace with a function `f(X / L)`, is **not formalized** |
| Theorem 7.1 (the first levels), for the three operators and in every sector | `first_levels` | proved |
| Theorem 7.1, the limit of the eigenvectors, and that the levels are simple for large spins | `StateSite.first_vectors`, `same_levels` | proved. `first_vectors` compares the eigenvector of the first operator with the normalized sine on the grid, for every order of the outer spins. The simplicity is the case `k = k'` of `same_levels` |
| Proposition 8.1 (the same projections), also for functions of the rescaled operators | `same_levels`, `same_projections`, `same_functions` | proved, in operator norm on the invariant space. The function only has to vanish at `+∞` |
| Theorem 8.2, the joint law of `H` and the three rescaled operators | `joint_law`, `joint_modes` | proved for ordered products of bounded continuous functions, and with projections onto single levels among the factors |
| Theorem 9.1 (two profiles for the correction), for every common spin and all differences | none | **not formalized**, and neither is Lemma 9.2. The case of Theorem 1.3 is proved |
| Propositions 2.1 and 2.2 (the phase rule and the low waves) | none | the paper quotes them from *Low Levels at Fixed Common Spin* (Theorem 1.1 and Proposition 11.1 there), which has no Lean proof. They are not checked in this form; the Lean proofs use the theorems of section 21 instead |
| Theorem 3.1 (recoupling as a multiplier), Lemmas 3.2 and 3.3, Proposition 3.4, Corollary 3.5, Lemmas 4.1 and 4.2 | none | replaced by exact identities for the eigenvectors in one sector, see `PairingMeasurements/MULTIPLIER.md` |
| Lemmas 6.2, 6.3, 7.2, 7.3, 7.4 and Proposition 7.5 | none | replaced or not used; the proofs of the levels do not follow the paper |

## The theorems of the current papers (`Papers`)

One file for each of the thirteen current papers with Lean proofs. It states the theorems and corollaries under the numbers of the paper, and
each statement is closed by the theorem of the rows above that proves it. Two statements are there only in part: Theorem 6.1 of *What the Three
Pairings Measure* without the trace, and Corollary 5.1 of *The Three Pairings on One State* with continuous functions in place of indicators of
intervals. The last sentence of Theorem 1.2 of *Hearing the Spins*, on the expansion in `1/L`, is not stated. Theorem 3.1, Corollary 3.5 and
Theorem 9.1 of *What the Three Pairings Measure* are left out. The papers *Low Levels at Fixed Common Spin*, *Which Frequencies Can the Mean
See?*, *The Mirror Image of the Low Levels* and *One Equation in the Exponent* have no Lean proofs, and so no file.
