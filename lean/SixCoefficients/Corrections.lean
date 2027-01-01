/-
"Six Coefficients of One Level" (`uniform_gap/growth/patterns/waves/six.tex`), Sections 1 to 3: the two numbers `C_r` and `b_r` of a record and
the arithmetic of `b_r`.
-/
import SixCoefficients.ZetaThree
import SixCoefficients.Moments
import PhaseRule.Phase
import SixCoefficients.CorrArgs
import SixCoefficients.CorrArith
import SixCoefficients.CorrTie

namespace SixCoefficients

open ConservedQuantity PhaseRule Set Filter Topology

/-! ### FROZEN definitions

The pattern is `(m, dn, λ)`, `R = 2r`, and `E` runs through the three doubled differences `2 D_i`. -/

/-- The three doubled differences `2 D_i = |2m + dn|, |2m - dn|, |λ|`. -/
def twoD (m dn : ℕ) (lam : ℤ) : Fin 3 → ℕ := ![2 * m + dn, (2 * m - dn : ℤ).natAbs, lam.natAbs]

open Classical in
/-- The finite part of `ψ`: at the poles `x = 0, -1, …` it is `ψ(1 - x)`. -/
noncomputable def finPsi (x : ℝ) : ℝ := if ∃ n : ℕ, x = -n then psi (1 - x) else psi x

/-- Display (3): the first correction `C_r`. -/
noncomputable def firstCorr (m dn : ℕ) (lam : ℤ) (R : ℕ) : ℝ :=
  1 / 2 * ∑ i, (finPsi ((1 + (R : ℝ) / 2 + (twoD m dn lam i : ℝ) / 2) / 2) + finPsi ((1 - (R : ℝ) / 2 + (twoD m dn lam i : ℝ) / 2) / 2)) -
    2 * psi ((R : ℝ) / 2) - 2 * psi ((R : ℝ) / 2 + 1)

/-- The six positive arguments `(1 + |D_i ± r|) / 2`. -/
noncomputable def args (m dn : ℕ) (lam : ℤ) (R : ℕ) : Multiset ℝ :=
  (Finset.univ.val.map fun i => (1 + ((twoD m dn lam i : ℝ) + R) / 2) / 2) +
    Finset.univ.val.map fun i => (1 + |(twoD m dn lam i : ℝ) - R| / 2) / 2

/-- Displays (6) and (9): the coefficient `d_h = φ_r^{(2h+1)}(0) / ((2h+1)! (2r)^{2h})`, written with polygamma values at positive arguments. -/
noncomputable def coeffD (m dn : ℕ) (lam : ℤ) (R h : ℕ) : ℝ :=
  (-1) ^ h * (2 * (iteratedDeriv (2 * h) psi ((R : ℝ) / 2) + iteratedDeriv (2 * h) psi ((R : ℝ) / 2 + 1)) -
    1 / 2 * (1 / 4) ^ h * ((args m dn lam R).map (iteratedDeriv (2 * h) psi)).sum) / ((2 * h + 1).factorial * (R : ℝ) ^ (2 * h))

/-- The second correction `b_r = d_1`. -/
noncomputable def secondCorr (m dn : ℕ) (lam : ℤ) (R : ℕ) : ℝ := coeffD m dn lam R 1

/-! ### The connection with the general forms -/

lemma Corr.coeffD_eq (m dn : ℕ) (lam : ℤ) (R h : ℕ) : coeffD m dn lam R h = Corr.coeffOf (twoD m dn lam) R h := rfl

lemma Corr.twoD_eq (m dn : ℕ) (lam : ℤ) : (fun i => (Slope.signedD m dn lam i).natAbs) = twoD m dn lam := by
  funext i
  fin_cases i <;> rfl

lemma Corr.twoD_parity {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR : R % 2 = dn % 2) (i : Fin 3) :
    twoD m dn lam i % 2 = R % 2 := by
  fin_cases i <;> simp [twoD] <;> omega

lemma Corr.finPsi_of_pos {x : ℝ} (hx : 0 < x) : finPsi x = psi x :=
  ite_eq_right (by rintro ⟨n, rfl⟩; linarith [n.cast_nonneg (α := ℝ)])

lemma Corr.finPsi_reflect (x : ℝ) (k : ℤ) (hx : 2 * x = k) : finPsi x = finPsi (1 - x) := by
  have main : ∀ (x : ℝ) (n : ℕ), x = -n → finPsi x = finPsi (1 - x) := fun x n h => by
    rw [Corr.finPsi_of_pos (x := 1 - x) (by rw [h]; linarith [n.cast_nonneg (α := ℝ)]), finPsi, ite_eq_left ⟨n, h⟩]
  by_cases h1 : ∃ n : ℕ, x = -n
  · exact main x _ h1.choose_spec
  by_cases h2 : ∃ n : ℕ, 1 - x = -n
  · rw [main _ _ h2.choose_spec, sub_sub_cancel]
  rw [finPsi, finPsi, ite_eq_right h1, ite_eq_right h2]
  rcases Int.even_or_odd' k with ⟨j, rfl | rfl⟩
  · have hj : x = j := by push_cast at hx; linarith
    rcases le_or_gt j 0 with h3 | h3
    · exact absurd ⟨(-j).toNat, by
        rw [hj, show (((-j).toNat : ℕ) : ℝ) = (((-j).toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg (by omega)]; push_cast; ring⟩ h1
    · exact absurd ⟨(j - 1).toNat, by
        rw [hj, show (((j - 1).toNat : ℕ) : ℝ) = (((j - 1).toNat : ℤ) : ℝ) by push_cast; rfl, Int.toNat_of_nonneg (by omega)]; push_cast; ring⟩ h2
  · exact (Corr.psi_reflect (by push_cast at hx; exact hx)).symm

/-- The form of the second correction with the real number `κ = 13/2 - 3h`. -/
lemma Corr.secondCorr_real {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    ∃ (q : ℚ) (h : ℕ), h ≤ 3 ∧ ((6 * (R : ℚ) ^ 2 : ℚ) : ℝ) * secondCorr m dn lam R = q + (Corr.kap R h : ℚ) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 := by
  obtain ⟨q, hq⟩ := Corr.coeffOf_one_form (twoD m dn lam) hR0 (Corr.twoD_parity hpar hR)
  refine ⟨q, (Finset.univ.filter fun i => twoD m dn lam i % 4 = R % 4).card, (Finset.card_filter_le _ _).trans (by simp), ?_⟩
  have e : ((6 * (R : ℚ) ^ 2 : ℚ) : ℝ) = 6 * (R : ℝ) ^ 2 := by push_cast; rfl
  rw [secondCorr, Corr.coeffD_eq, e, hq, Corr.zeta3, Corr.kap]
  split_ifs <;> push_cast <;> rfl

/-- The form of the second correction, with the coefficient `13/2 - 3h` in the real numbers. -/
theorem Corr.secondCorr_form_real {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    ∃ q : ℚ, 6 * (R : ℝ) ^ 2 * secondCorr m dn lam R = q +
      (if Even R then 13 / 2 - 3 * (Finset.univ.filter fun i => twoD m dn lam i % 4 = R % 4).card else 50 : ℝ) *
        ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
  Corr.coeffOf_one_form (twoD m dn lam) hR0 (Corr.twoD_parity hpar hR)

/-! ### FROZEN statements -/

variable {m dn : ℕ} {lam : ℤ} {R : ℕ}

-- The hypotheses are those of a record; the first statement does not use all of them.
set_option linter.unusedVariables false in
/-- The first coefficient is `-C_r`. -/
theorem coeffD_zero (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) : coeffD m dn lam R 0 = -firstCorr m dn lam R := by
  rw [Corr.coeffD_eq, Corr.coeffOf_zero, firstCorr]
  have h : ∀ i, finPsi ((1 + (R : ℝ) / 2 + (twoD m dn lam i : ℝ) / 2) / 2) + finPsi ((1 - (R : ℝ) / 2 + (twoD m dn lam i : ℝ) / 2) / 2) =
      psi ((1 + ((twoD m dn lam i : ℝ) + R) / 2) / 2) + psi ((1 + |(twoD m dn lam i : ℝ) - R| / 2) / 2) := fun i => by
    have h1 := Slope.pair_abs Corr.finPsi_reflect (twoD m dn lam i) R (by have := Corr.twoD_parity (m := m) hpar hR i; omega)
    rw [Int.natAbs_natCast, Int.cast_natCast] at h1
    rw [← Corr.finPsi_of_pos (Slope.args_pos _ _).1, ← Corr.finPsi_of_pos (Slope.args_pos _ _).2, ← h1]
    congr 2 <;> ring
  rw [Finset.sum_congr rfl fun i _ => h i]
  ring

/-- The Taylor expansion of the phase at zero, in the form `(R / y) φ_r(y / R) = ∑ d_h y^(2h) + O(y^(2N))`. -/
theorem phase_expansion (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) (N : ℕ) :
    (fun y : ℝ => R / y * phase (triple m dn lam) (R / 2) (y / R) - ∑ h ∈ Finset.range N, coeffD m dn lam R h * y ^ (2 * h)) =O[𝓝[>] 0]
      fun y => y ^ (2 * N) := by
  refine Corr.phase_expansion_of N hR0 fun p hp => ?_
  rw [← Corr.twoD_eq]
  exact Slope.phaseDeriv_eq_holo hpar hR hp

/-- `24 r² b_r` is a rational number plus `κ ζ(3)`: for integral `r` one has `κ = 13/2 - 3h`, where `h` is the number of `D_i` with the parity of `r`,
and `κ = 50` for half-odd `r`. -/
theorem secondCorr_form (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    ∃ q : ℚ, 6 * (R : ℝ) ^ 2 * secondCorr m dn lam R = q +
      (if Even R then 13 / 2 - 3 * (Finset.univ.filter fun i => twoD m dn lam i % 4 = R % 4).card else 50 : ℝ) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3 :=
  Corr.secondCorr_form_real hpar hR0 hR

/-- **Theorem 1.1**: `b_r` is irrational; in particular it is not zero. -/
theorem secondCorr_irrational (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) : Irrational (secondCorr m dn lam R) := by
  obtain ⟨q, h, hh, e⟩ := Corr.secondCorr_real (m := m) hpar hR0 hR
  exact Corr.irrational_of_form zeta_three_irrational (Corr.kap_ne_zero R hh) e

/-- **Theorem 1.1**: among all patterns, equal numbers `b_r` have equal frequencies. -/
theorem frequency_of_secondCorr {m' dn' : ℕ} {lam' : ℤ} {R' : ℕ} (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2)
    (hpar' : (lam' - dn') % 2 = 0) (hR0' : 0 < R') (hR' : R' % 2 = dn' % 2) (h : secondCorr m dn lam R = secondCorr m' dn' lam' R') : R = R' := by
  obtain ⟨q, k, hk, e⟩ := Corr.secondCorr_real (m := m) hpar hR0 hR
  obtain ⟨q', k', hk', e'⟩ := Corr.secondCorr_real (m := m') hpar' hR0' hR'
  rw [← h] at e'
  exact Corr.frequency_of_quotient hR0 hR0' hk hk' (Corr.quotients_eq zeta_three_irrational e e')

/-- The six sums determine the differences. -/
theorem diffs_of_coeffs {m' dn' : ℕ} {lam' : ℤ} (hR0 : 0 < R) (h : ∀ j < 6, coeffD m dn lam R j = coeffD m' dn' lam' R j) :
    Finset.univ.val.map (twoD m dn lam) = Finset.univ.val.map (twoD m' dn' lam') := by
  exact Corr.diffs_of_coeffOf hR0 h

/-- The tie of Section 3: the spins `(B - 5, B, B + 15, B + 15)` with `r = 6` and `r = 8`. The first corrections agree, and the coefficient of the
difference of the two levels is between 1874 and 1875. -/
theorem tie : firstCorr 0 10 70 12 = Real.eulerMascheroniConstant - 1749986569 / 465585120 ∧
    firstCorr 0 10 70 16 = Real.eulerMascheroniConstant - 1749986569 / 465585120 ∧
      (48 * Real.pi) ^ 3 * (secondCorr 0 10 70 16 - secondCorr 0 10 70 12) ∈ Ioo (1874 : ℝ) 1875 := by
  have h : twoD 0 10 70 = ![10, 10, 70] := by
    funext i
    fin_cases i <;> rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [← neg_eq_iff_eq_neg.2 (coeffD_zero (m := 0) (dn := 10) (lam := 70) (R := 12) (by norm_num) (by norm_num) (by norm_num)), Corr.coeffD_eq, h,
      Corr.tie_first.1, neg_neg]
  · rw [← neg_eq_iff_eq_neg.2 (coeffD_zero (m := 0) (dn := 10) (lam := 70) (R := 16) (by norm_num) (by norm_num) (by norm_num)), Corr.coeffD_eq, h,
      Corr.tie_first.2, neg_neg]
  · rw [secondCorr, secondCorr, Corr.coeffD_eq, Corr.coeffD_eq, h]
    exact Corr.tie_second

end SixCoefficients
