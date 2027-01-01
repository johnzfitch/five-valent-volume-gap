/-
"Which Wave at Zero?" (`masses.tex`), Section 2: at a free frequency the coefficients `ζ c_j(-κ)` vanish at zero energy: the hypergeometric series terminates there, so
`c_j(-κ)` stays bounded.
-/
import ZeroWaves.WaveIdent

namespace ZeroWaves.Free

open Finset Complex PhaseRule PhaseRule.Connection ZeroWaves.Coeff ZeroWaves.Series ZeroWaves.Ser ZeroWaves.Ident Filter Topology

/-- A small factor before a pole. -/
theorem growth {u : ℕ → ℝ} {K ε : ℝ} (hK : 1 ≤ K) (hε : 0 < ε) (hε' : ε ≤ 1) {i₀ j₁ : ℕ} (hi : i₀ ≤ j₁) (h0 : ∀ j, 0 ≤ u j) (u0 : u 0 ≤ 1)
    (h : ∀ j, u (j + 1) ≤ K * (if j = i₀ then ε else 1) * (if j = j₁ then ε⁻¹ else 1) * u j) (j : ℕ) : u j ≤ K ^ j * if i₀ < j ∧ j ≤ j₁ then ε else 1 := by
  have hK0 : 0 < K := by linarith
  have hεi : 0 < ε⁻¹ := by positivity
  induction j with
  | zero => simpa using u0
  | succ j ih =>
    refine (h j).trans ?_
    have hp : (0 : ℝ) < K ^ j := by positivity
    have e : ∀ s t w : ℝ, 0 ≤ s → 0 ≤ t → s * t * (if i₀ < j ∧ j ≤ j₁ then ε else 1) ≤ w → K * s * t * u j ≤ K ^ (j + 1) * w := fun s t w hs ht hw => by
      calc _ ≤ K * s * t * (K ^ j * if i₀ < j ∧ j ≤ j₁ then ε else 1) := by gcongr
        _ = K ^ (j + 1) * (s * t * (if i₀ < j ∧ j ≤ j₁ then ε else 1)) := by ring
        _ ≤ _ := by gcongr
    refine e _ _ _ (by positivity) (by positivity) ?_
    have hm : ε * ε⁻¹ = 1 := mul_inv_cancel₀ hε.ne'
    by_cases a1 : j = i₀
    · subst a1
      by_cases a2 : j = j₁
      · subst a2; simp [hm]
      · have : j < j₁ := by omega
        simp [a2, this]
    · by_cases a2 : j = j₁
      · subst a2
        have : i₀ < j := by omega
        simp [a1, this, mul_comm, hm]
      · by_cases a3 : i₀ < j ∧ j ≤ j₁
        · have : i₀ < j + 1 ∧ j + 1 ≤ j₁ := by omega
          simp [a1, a2, a3, this]
        · have : ¬(i₀ < j + 1 ∧ j + 1 ≤ j₁) := by omega
          rw [ite_eq_right a1, ite_eq_right a2, ite_eq_right a3, ite_eq_right this]; norm_num

/-- One ratio. -/
theorem ratio {j₁ : ℕ} {ε z : ℂ} (hz : z = ε - (j₁ + 1 : ℕ)) (hre : ε.re = 0) (hε : ε ≠ 0) (j : ℕ) :
    ((j : ℝ) + 1) / ‖1 + z + j‖ ≤ (j₁ + 2) * if j = j₁ then ‖ε‖⁻¹ else 1 := by
  by_cases h : j = j₁
  · subst h
    rw [ite_eq_left rfl, show 1 + z + j = ε by rw [hz]; push_cast; ring, div_eq_mul_inv]
    gcongr; linarith
  · rw [ite_eq_right h, mul_one]
    have h1 : (1 : ℝ) ≤ |(j : ℝ) - j₁| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - j₁| := Int.one_le_abs (by omega)
      exact_mod_cast this
    have h2 : |(j : ℝ) - j₁| ≤ ‖1 + z + j‖ := by
      have := abs_re_le_norm (1 + z + j)
      rwa [show (1 + z + j).re = (j : ℝ) - j₁ by rw [hz]; simp [hre]; ring] at this
    have h3 := le_abs_self ((j : ℝ) - j₁)
    have h4 : (0 : ℝ) ≤ j₁ := j₁.cast_nonneg
    rw [div_le_iff₀ (by linarith)]
    nlinarith

theorem small_factor {i₀ : ℕ} {A ε : ℂ} (hA : A = ε / 2 - i₀) (h1 : ‖ε‖ ≤ 1) (j : ℕ) : ‖A + j‖ / ((j : ℝ) + 1) ≤ (‖A‖ + 1) * if j = i₀ then ‖ε‖ else 1 := by
  by_cases h : j = i₀
  · subst h
    rw [ite_eq_left rfl, show A + j = ε / 2 by rw [hA]; ring, norm_div]
    simp only [RCLike.norm_ofNat]
    have : (0 : ℝ) ≤ j := j.cast_nonneg
    calc _ ≤ ‖ε‖ / 2 := div_le_self (by positivity) (by linarith)
      _ ≤ 1 * ‖ε‖ := by linarith [norm_nonneg ε]
      _ ≤ _ := by gcongr; linarith [norm_nonneg A]
  · rw [ite_eq_right h, mul_one]; exact lin_bound le_rfl j

/-- The three factors together. -/
theorem three {A B C : ℝ} {K₁ K₂ K₃ s t : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (h1 : A ≤ K₁ * s) (h2 : B ≤ K₂) (h3 : C ≤ K₃ * t) :
    A * B * C ≤ K₁ * K₂ * K₃ * s * t := by
  have := mul_le_mul (mul_le_mul h1 h2 hB (hA.trans h1)) h3 hC (mul_nonneg (hA.trans h1) (hB.trans h2))
  linarith

/-- The Gauss coefficients near the pole. -/
theorem gauss_bound {i₀ j₁ : ℕ} (hi : i₀ ≤ j₁) {A B z ε : ℂ} (hz : z = ε - (j₁ + 1 : ℕ)) (hre : ε.re = 0) (hε : ε ≠ 0) (h1 : ‖ε‖ ≤ 1) (hA : A = ε / 2 - i₀) {α β : ℝ}
    (hα : ‖A‖ ≤ α) (hβ : ‖B‖ ≤ β) (j : ℕ) : ‖gaussCoeff A B (1 + z) j‖ ≤ ((α + 1) * (β + 1) * (j₁ + 2)) ^ j := by
  have hα0 := (norm_nonneg A).trans hα
  have hβ0 := (norm_nonneg B).trans hβ
  have hj : (0 : ℝ) ≤ j₁ := j₁.cast_nonneg
  have hK : 1 ≤ (α + 1) * (β + 1) * (j₁ + 2) := by
    have : 1 ≤ (α + 1) * (β + 1) := by nlinarith
    nlinarith
  refine (growth hK (norm_pos_iff.2 hε) h1 hi (fun j => norm_nonneg (gaussCoeff A B (1 + z) j)) (by rw [(coeff_zero_eq A B _).1, norm_one]) (fun j => ?_) j).trans ?_
  · rw [gaussCoeff_succ, norm_mul, norm_mul, norm_div, norm_div, natCast_add_one_norm]
    have e1 := small_factor hA h1 j
    have e2 := ratio hz hre hε j
    have e3 : ‖A‖ + 1 ≤ α + 1 := by linarith
    have hj' : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have := three (by positivity) (by positivity) (by positivity) (e1.trans (mul_le_mul_of_nonneg_right e3 (by split_ifs <;> positivity))) (lin_bound hβ j) e2
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) this) (norm_nonneg _)
    field_simp
  · split_ifs
    · exact mul_le_of_le_one_right (by positivity) h1
    · rw [mul_one]

theorem kummer_bound {i₀ j₁ : ℕ} (hi : i₀ ≤ j₁) {A z ε : ℂ} (hz : z = ε - (j₁ + 1 : ℕ)) (hre : ε.re = 0) (hε : ε ≠ 0) (h1 : ‖ε‖ ≤ 1) (hA : A = ε / 2 - i₀) {α : ℝ}
    (hα : ‖A‖ ≤ α) (j : ℕ) : ‖kummerCoeff A (1 + z) j‖ ≤ ((α + 1) * 1 * (j₁ + 2)) ^ j := by
  have hα0 := (norm_nonneg A).trans hα
  have hj : (0 : ℝ) ≤ j₁ := j₁.cast_nonneg
  have hK : 1 ≤ (α + 1) * 1 * (j₁ + 2) := by nlinarith
  refine (growth hK (norm_pos_iff.2 hε) h1 hi (fun j => norm_nonneg (kummerCoeff A (1 + z) j)) (by rw [(coeff_zero_eq A 0 _).2, norm_one]) (fun j => ?_) j).trans ?_
  · rw [kummerCoeff_succ, norm_mul, norm_mul, norm_div, norm_div, natCast_add_one_norm, norm_one]
    have e1 := small_factor hA h1 j
    have e2 := ratio hz hre hε j
    have e3 : ‖A‖ + 1 ≤ α + 1 := by linarith
    have hj' : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have e4 : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one hj']; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
    have := three (by positivity) (by positivity) (by positivity) (e1.trans (mul_le_mul_of_nonneg_right e3 (by split_ifs <;> positivity))) e4 e2
    refine mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) this) (norm_nonneg _)
    field_simp
  · split_ifs
    · exact mul_le_of_le_one_right (by positivity) h1
    · rw [mul_one]

/-- The position of the small factor. -/
theorem position {E : End} (hE : E.Adm) {j₁ : ℕ} (hF : E.Freq (2 * (j₁ + 1))) (hf : E.Free (2 * (j₁ + 1))) : ∃ i₀ ≤ j₁, ∀ ε : ℂ, match E with
    | .left m dn => (1 + (ε - (j₁ + 1 : ℕ)) + m - (dn / 2 : ℝ)) / 2 = ε / 2 - i₀
    | .right lam => (1 + (ε - (j₁ + 1 : ℕ)) + (lam / 2 : ℝ)) / 2 = ε / 2 - i₀ := by
  cases E with
  | left m dn =>
    have h1 : Even dn := hF.2.1 ⟨j₁ + 1, by ring⟩
    have h2 := hE h1
    obtain ⟨N, rfl⟩ := h1
    obtain ⟨j, hj, h3⟩ := hf
    rw [abs_of_nonneg (by push_cast; omega)] at h3
    refine ⟨N - m + j, by push_cast at h3; omega, fun ε => ?_⟩
    have h4 : (j₁ : ℂ) + 1 = N - m + 1 + 2 * j := by
      have : (j₁ : ℤ) + 1 = N - m + 1 + 2 * j := by push_cast at h3; omega
      exact_mod_cast this
    push_cast [Nat.cast_sub (show m ≤ N by omega)]
    rw [h4]; ring
  | right lam =>
    have h1 : Even lam := hF.2.1 ⟨j₁ + 1, by ring⟩
    obtain ⟨k, rfl⟩ := h1
    simp only [End.Free, FreeEnd.rightFree] at hf
    rw [ite_eq_right (by omega)] at hf
    obtain ⟨j, h3⟩ := hf
    rcases le_total 0 k with h | h
    · rw [abs_of_nonneg (by omega)] at h3
      refine ⟨j, by push_cast at h3; omega, fun ε => ?_⟩
      have h4 : (j₁ : ℂ) + 1 = k + 1 + 2 * j := by
        have : (j₁ : ℤ) + 1 = k + 1 + 2 * j := by push_cast at h3; omega
        exact_mod_cast this
      push_cast
      rw [h4]; ring
    · rw [abs_of_nonpos (by omega)] at h3
      refine ⟨k.natAbs + j, by push_cast at h3; omega, fun ε => ?_⟩
      have h4 : (j₁ : ℂ) + 1 = -k + 1 + 2 * j := by
        have : (j₁ : ℤ) + 1 = -k + 1 + 2 * j := by push_cast at h3; omega
        exact_mod_cast this
      have h5 : ((k.natAbs : ℕ) : ℂ) = -k := by
        have : ((k.natAbs : ℕ) : ℤ) = -k := by omega
        rw [← Int.cast_natCast, this, Int.cast_neg]
      push_cast
      rw [h4, h5]; ring

end ZeroWaves.Free
