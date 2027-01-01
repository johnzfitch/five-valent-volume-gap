# What the formalization found in the papers

No main theorem is false.

**Status.** The nineteen places of Sections 1 and 2 were corrected in the papers on 31 December 2026 (commit `ad1c63d` in `five-valent-volume-gap`,
`7e980ed` in `papers`). The corrected passages were read against the Lean statements and agree with them, and the numbers of the statements are unchanged.

**Which version the line numbers belong to.**

- **Sections 1 and 2** describe the text **before** the correction: commit `614ec3b` of the branch `uniform-gap`, which is not on GitHub. On GitHub, `469989f` has the
  same text of all the files that these two sections cite.
- **Sections 3 to 5** use the text that is published now: `main` at `066ec5f`, also merged into `uniform-gap`. This includes `growth.tex` and `diameter.tex`, whose lines
  in `614ec3b` are different. The drafts are `chirality.tex`, `slope.tex`, `layers.tex`, `growth.tex` and `diameter.tex`, all five now in
  `uniform_gap/archive/` with the same lines, and `uniform_gap/sharp/sharp.tex`.

**The texts that were formalized** are in `614ec3b`, except for two that are in no commit: *Sharp Slope* (`uniform_gap/chirality/completion/slope.tex`, SHA-256 `8a42790a…`)
and *Lower Degrees* (`uniform_gap/chirality/layers/layers.tex`, SHA-256 `d1290f5c…`). The published versions of these two have the same numbered statements, apart from
notation and headings.

## 1. False as printed, in an edge case

None of these changes a later result.

| Place | Printed | What holds |
|---|---|---|
| `appD_z32.tex` 77, Lemma E.2, row R4 | both zigzags have type RR | Zigzag 1 can be empty. Example: spins `(3/2; 1/2, 1/2, 1/2, 2)`. Its imbalance is then `0`, not `+1`. For positive spins this happens exactly when `j₅ > j₂ + j₃ + j₄`. The claim that both imbalances are `0` or `1` stays true. Lean: `lemma_E2`, `lemma_E2_R4_empty` |
| `appD_z32.tex` 97–99 | the census confirms the types | the same exception, inside the range of the census |
| `appE_jtwo.tex` 89–90, Lemma F.3 | `W₋` is wide exactly when `m₁ ≥ 1`, `m₂ ≤ m₁+1`, `n₂ ≤ n₁+1` | False for empty chains. Example: spins `(2; 1, 4, 1, 1)`. With `m₁ + 2 ≤ n₂` added it holds, and that condition is automatic when `W₋` has a site. Lean: `F3_wide`, `F3_wide_counterexample`, `F3_wide_condition` |
| `appH_valence6.tex` 136, proof of Lemma H.2 | `(n+2)/(8√(n(n+1))) ≤ √n/4` | False for `n = 1` (`0.265 > 0.25`), true for `n ≥ 2`. The lemma holds for every odd `n`. Lean: `AppH.lemma_H2` |
| `appH_valence6.tex` 146, Lemma H.3 | `\|det 𝖳_rest\| = √((n+5)/(2n+2)) ≤ 1` | needs `n ≥ 3`; at `n = 1` the formula gives `√(3/2)`. Lean: `AppH.lemma_H3`, `AppH.lemma_H3_one` |
| `appC_windows.tex` 59, Lemma B.2 | "Since `β - s ∈ ℤ`" | fails for half-integer `j`; the lemma holds. Lean: `rail_dichotomy` |
| `sec5_closing.tex` 183 | `E/E_{N1}` has the entries `f_N(a) g_N(b)` | only for `a + b ≤ N - 1`; the other entries are `0`. The limit is the same |

## 2. A condition or a step that the text leaves out

| Place | Point |
|---|---|
| `appD_z32.tex` 140, Lemma E.5 | `ℓ_c > 0` is needed (counterexample: one site, `q = 1`, `ℓ = -1`) |
| `appD_z32.tex` 245, proof of Lemma E.8 | `τ = θ/(4/3 + C_Λ)` is `0` when `λ_* F₀ = 1`, but Corollary E.4 needs `τ > 0`. The lemma is true |
| `appD_z32.tex` 44, Lemma E.1 | the hypotheses also hold when `T = 0`, where `λ(T)` is not defined |
| `appE_jtwo.tex` 139, Lemma F.6 | the "explicit `𝖶`" was not printed; Lean used the formula of `certificates/fj/scripts/s2_proof.py` (`bigW`). The formula that is printed now is the same: `bigW_eq_printedW`, `F6_coupling_printed` |
| `sec6_tone.tex` 148–157, 190–195 | if the region has sites of one colour only, `μ` is a minimum over an empty set (then `T = 0`) |
| `sec6_tone.tex` 49–51 | "every tuple" means every tuple with an integral sum of spins |
| `sec2_operator.tex` 60–62 | the terms `J_I·(J_J×J_I)` and `J_I·(J_J×J_J)` must cancel; this is shown only in Lemma 4.3 |
| `uniform_gap/house_style/sec4_join.tex` 214, `sec6_neighbours.tex` 52 | the text did not say why `w = 3/2` is impossible. It never occurs: for half-odd `J` the pairing makes `w` an integer, and for integral `J` it gives `w ≥ n + 1/2 ≥ 7/2`. The Lean proof does not use this and allows `w = 3/2`, with `54/γ` for `45/γ`, so it proves more than the paper needs |
| `uniform_gap/house_style/sec6_neighbours.tex` 186 | `A/100 ≥ √B/128` does not follow from `B ≤ 2A²`; it needs `B ≤ 4A²/3`, from (17) |
| `uniform_gap/house_style/sec5_source.tex` 84, 124 | `e_w ≤ 1/(3w)` needs `w ≥ 2`. The case `w = 3/2` cannot occur, for the same reason |
| `uniform_gap/house_style/sec4_join.tex`, Lemma 4.1 | the constant `√8` uses `ρ_i ≤ 3ρ_j` on edges, which is not stated |
| `uniform_gap/sharp/sharp.tex` 225 | "strictly if `K < M`" rests on the remark on principal submatrices at line 192 |

## 3. Shorter arguments and better constants

- **Lemma D.2** (`appB_jone.tex`): the part from "The estimates" on can be replaced by a comparison with the constant `4√2`, without a computation.
- **Theorems 6.14 and 6.15**: the interval boxes can be replaced by estimates for large spins and a computation of about 13 minutes in Lean's kernel. The second claim
  of Theorem 6.14 follows from the two-chain inequality of Appendix E with the single value `τ = 3/16`, except for 41 of 55 480 tuples.
- **Theorem 5.3 (ii)**: the constant `3/8` can be `√3/4 ≈ 0.433`. With `a` first and `b` last links, `P_N² E² ≤ 2·4^(-a)·2^(-b)`, so `P_N² ‖E‖_F² ≤ 16/3`. This is not
  stated in Lean. In floating point the entry bound holds for `N ≤ 45`, and the least ratio `q_min/P_N` there is `0.712`, at `N = 3`.
- **Theorem 6.1 (h)**: the rigorous floating-point check for spins at most `19` can be replaced by an elimination in integers for the Gram matrix of one colour class
  (about 620 000 tuples with the outer spins in increasing order, and 52 million pivots). Lean's kernel needs a little over two hours for it. The other tuples have a spin `1/2`, three small legs or a closed
  colour class.
- **Theorem 6.1 (a)**: the constant for `j₁ = 1/2` is `4.5579607`, by the paper on common spin one half.
- **`sec7_large.tex` 206**, Theorem 7.4: the bound for the second family also holds with `ln K` in place of `ln n` in the numerator, which is slightly sharper.
- **Lemma H.2** holds with `√2` in place of `√3`, as the end of its proof says.
- **`sec3_row.tex` 131–136** (uniform gap): `‖Z‖ ≤ N` from the spectrum of the chain replaces the row sums `2N`; (13) then has `8HNλ` in place of `24HNλ`.
- **Theorem 9.1 and Theorem 11.2** of paper 1 have new, short proofs in `VolumeGap/RovelliSmolin.lean` and `VolumeGap/LadderSplit*.lean`.
- **`chirality.tex` 910–924**, the bound for moving triples: the condition `s - M ≥ A` is not needed.
- **`layers.tex` 228**, Lemma 2.1: only `N² ≲ B`, `N ≲ r + 1` and `N` large are used of (scale).
- **`diameter.tex`**: Section 3 has a proof without polynomials and density (a cutoff in the product eigenbasis), and Section 4 one without `ℓ⁸` bounds (a ladder in the
  bottom label).

## 4. Parts of the texts that the Lean proofs do not follow

The results are proved, but these passages were **not checked as written**, so an error in them would not have been noticed.

- Paper 1: the estimates and computations of Appendices E and F beyond their numbered statements, the end of the proof of Theorem 8.1(ii) (the closed product and the
  constant `22700`), the `6j` symbols in the proof of Proposition H.1.
- *Three-Spin Limit* (`chirality.tex`): 293–300, and the proof of Theorem A.1 (the rational change of basis).
- *Sharp Slope* (`slope.tex`): 1114–1146, 1244–1264, 1353–1395. The weight factor `1.02` (919, 939, 958) is proved as `1.05`, which is enough.
- *Lower Degrees* (`layers.tex`): 375–400, 433, 473–481, 632–653, 661–700, and Section 6 on the two endpoint weights.
- *Square-root growth*: in `growth.tex` 401 and following, 582–600, 611–858; in `diameter.tex` 161–301 (the row bounds of the first lemma), 318–381, 416–434.
- *Common spin one half*: the main theorems use discrete stability; the numbered lemmas of the text are proved separately.

## 5. Smaller remarks, not errors

None of these needs a correction. They were not part of the nineteen places.

- **`layers.tex` 1201–1204, 1265–1281**: a common spin that is half an odd number leads to vertical chains with half-integral `n`. The text covers them with short remarks that the
  integral argument carries over. That is true, but the Lean proof had to treat this case separately (`spin_lift`, `SpinData.inverse`), because the integral statement
  cannot be applied to it. A separate lemma would help the reader.
- **`sec4_normalform.tex` 75**: "up to signs" is not needed. Some relabelling gives exactly `(α, β, β, 0)` with `(α, β)` one of `(0,0)`, `(2,0)`, `(2,2)`, `(4,2)`. Lean: `normal_form`.
- **`uniform_gap/house_style/sec1_intro.tex`**, proof of Corollary 1.2: after the renaming of one vector to `5`, the signs `σ` belong to the new labels. The step is correct
  because the class is invariant under relabelling, which the text does not say. The Lean proof finds a sign `±4` for the original labels.
- **`uniform_gap/house_style/sec4_join.tex`**: the proof of the margin gives `-1/2` where the text has the weaker `+1/2`, which is enough. The last step of Lemma 4.1 uses only `BK ≥ 14`.
- **Theorem F.2 (ownership)** is correct, and the paper uses it for `j₁ = 5/2`. It does not seem to be enough for all of Theorem 6.1 (h): in a floating-point search over the
  parameters, all pairings and both colour classes, it did not reach `4.5579607` for 81 656 tuples with spins at most `19`, the first ones at `j₁ = 7/2`. This is
  why the Lean proof eliminates in the whole Gram matrix.
- **`uniform_gap/sharp/sharp.tex` 314**: the argument for `‖F_M‖ < ‖F_{M-1}‖` is stated for `M ≥ 3` and also works for `M = 2`.
- **Lemma H.3 of paper 1** is stated for odd `n ≥ 3` now. The case `n = 1`, where the determinant is not `√((n+5)/(2n+2))`, is `AppH.lemma_H3_one`.

## 6. The eighteen drafts published on 31 December 2026

Papers 8 to 25 of `PLAN.md`. The line numbers belong to commit `d31697e` of `main`. The files in `uniform_gap/archive/` are the same as
there; the others, in `uniform_gap/growth/patterns/`, have changed since. The nineteen places above do not include this list.

**False as printed, in an edge case**

- **`growth/patterns/every-common-spin/reflections.tex` 901-902**, Appendix A: "For the outer spins `½, 1, 1, J-½` it holds with `d = 2J+1`" fails for `J = 1`. The formula gives `q² = 0`
  there, and the least positive level has `q² = 224`. It holds for `J ≥ 3/2`. The paper is corrected since. Lean: `least_level_minus`, `least_level_exception`.

**Shorter arguments.** They are proved in Lean, and the passages they replace were **not checked as written**.

- **`archive/harmonic.tex`**, Sections 3 to 5: the profile, its uniqueness, its decay and the difference of the masses follow from a first-order system with an explicit flux. The
  Laplace transform and the Hille-Hardy formula are not needed. Lean: `HarmonicGap/Profile*.lean`.
- **`archive/modes.tex`**, Lemma 2.1, and **`archive/ends.tex`**, Section 3, the solutions at the right end: one integral over `(-t, t)` gives them for both parities of `λ`. The
  papers use half integrals for odd `λ` and an integral over a chord of the disk for even `λ`. The formulas are in `FreeEnd/ENDS.md`. Lean: `FreeEnd/RightWave*.lean`.
- **`archive/phase.tex`**, Sections 4 and 5: the coefficients of the Gauss and Kummer series need no analytic continuation and no Wronskian, and the asymptotics of the phase
  need no reflection `x → 1 - x`. Lean: `PhaseRule/Series*.lean`, `PhaseRule/Phase*.lean`.
- **`archive/complete.tex`**, Theorem 1.1, the part "the products span each level": the self-adjoint operator on the strip commutes with a second one, and a common
  eigenvector on the finite singular space is a product. This gives the statement at every fixed length, without the continuation in the length (Sections 2 to 6). For the
  global branches the bound for `L σ(L)` follows from a count, without the estimate for the masses (Proposition 2.1): each low pair has an integer label, two branches with the same
  label never meet, and each label has arbitrarily many low levels. Lean: `every_wave_separates`, `global_branches`.
- **`archive/crossing.tex`**, Lemma 2.1: Theorem 1.1 needs the bound for the third level only in the short interval that contains `L*`, not for all `L ≥ 11`. Lean:
  `Third.third_level`, `lowest_levels_cross`.
- **`archive/inverse.tex`**, Section 4 (the same period trace for all pairings): an integral transform over one period maps the solutions for one pairing to those for
  another. It replaces the formal series and holds for all real `ρ` and complex `E`. The first order of a branch follows from a Wronskian and one identity for `cosh w`. Lean:
  `trace_perm`, `energy_first_order`.
- **`growth/patterns/boundary/boundary.tex`**, the cost at the left end for `Y → 0`: the lower bound comes from a cut-off explicit solution of the corner equation. Lean: `left_short`.
- **`archive/transform.tex`**, Theorem 1.1: the completeness of the waves follows from exact movers, the free motion of a packet in one channel, with a Duhamel integral on `y > n`. It needs no
  complex energies, no evolution with bounds for all channels at once (Sections 2 to 4) and no estimate at the physical end (Section 5). Theorem 1.2 needs no wave transform. In Theorem 8.1 the distance
  to the zero modes is compared with explicit vectors at zero energy. Lean: `standing_waves_resolve`, `interior_defect`, `remaining_cylinder`; the proofs are in `WaveTransform/TRANSFORM.md`.
- **`growth/patterns/every-common-spin/reflections.tex`**, Lemma 2.1: the reflection at the low end has an algebraic proof on the grid, with two commuting operators, two ladders and the first moments
  of a solution. The integrals over the plane are not needed. That there are no other small levels follows by compactness. Lean: `left_solution`, `fixed_low_levels`.
- **`growth/patterns/conserved/conserved.tex`**, Theorem 1.3: the eigenvalue is read from one packet in the middle of the grid, and the exchange operators of Proposition 2.1 carry it to every order
  of the outer spins. Lean: `reading`, `order_map`. Theorem 1.4: the middle part of the state is the test vector, and an exact identity for the sum of two digamma functions in one sector
  replaces the packet and the multiplier theorem. Lean: `digamma_value`, `half_sum`.
- **`growth/patterns/three-pairings/pairings.tex`**, Theorem 1.1: the wave is used in one side pairing only. That `X₂₃ + X₃₄` tends to `1` follows from a bound for
  `log (1 + l₂₃) + log (1 + l₃₄) - L` on the state, which is the first order of Theorem 1.1 of `digammas.tex`. Lean: `Wave.d_zero`, `Wave.sum_of_order`, `one_variable`.
- **`growth/patterns/digammas/digammas.tex`**, Theorems 1.1 and 5.1: the state is compared with exact waves in each sector, for which the sum of two digamma functions is an exact multiplier; the
  exchange operators carry the result to all three pairings. The limit theorem for packets (Theorem 3.1) is not needed. Theorems 1.2 and 7.1: the levels come from an exact solution at the
  threshold and a sum of squares, without compactness. Theorem 1.3: for four equal spins the state itself is an eigenvector of the sum of the digamma functions, so the two profiles of
  Theorem 9.1 are not needed. Lean: `order_one`, `first_levels`, `conditional_mean`, `unconditional_mean`; notes in `PairingMeasurements/MULTIPLIER.md` and `PairingMeasurements/STATE.md`.
