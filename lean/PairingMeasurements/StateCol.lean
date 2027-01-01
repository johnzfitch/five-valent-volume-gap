/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: in the middle rows the columns of the wave are almost eigenvectors of the pair `(0, 4)` (`col_eigen`).
-/
import PairingMeasurements.StateLinks
import ConservedQuantity.MiddleColumn
import TwoReflections.ModeOrth

namespace PairingMeasurements.StateSite

open Finset VolumeGap ConservedQuantity ConservedQuantity.Middle

/-- The columns are eigenvectors of `J_x`. -/
lemma jx_col {S R : ℕ} (hRS : R ≤ S) (hR : R % 2 = S % 2) {s : ℝ} (hs : s ^ 2 = 1) {D : ℤ} (hD : |D| ≤ S) (hD2 : (D - S) % 2 = 0) :
    (√((S - D : ℝ) * (S + D + 2)) : ℂ) * col S R s (D + 2) + (√((S - (D - 2) : ℝ) * (S + (D - 2) + 2)) : ℂ) * col S R s (D - 2) = 2 * s * R * col S R s D := by
  obtain ⟨n, hn, rfl⟩ : ∃ n : ℕ, n ≤ S ∧ D = 2 * n - S := by
    have := abs_le.1 hD
    exact ⟨((S + D) / 2).toNat, by omega, by omega⟩
  have he := TwoReflections.Mode.profile_eigen hRS hR n
  have hb : ∀ k ≤ S, 0 < √(S.choose k : ℝ) := fun k hk => Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hk)
  have hnS : (n : ℝ) ≤ S := by exact_mod_cast hn
  have step : ∀ k : ℕ, k + 1 ≤ S → √((S - k : ℝ) * (k + 1)) * √(S.choose (k + 1) : ℝ)⁻¹ = (k + 1) * √(S.choose k : ℝ)⁻¹ ∧ √((S - k : ℝ) * (k + 1)) * √(S.choose k : ℝ)⁻¹ = (S - k) * √(S.choose (k + 1) : ℝ)⁻¹ := by
    intro k hk
    have hk' : (k : ℝ) + 1 ≤ S := by exact_mod_cast hk
    have c1 : (S.choose (k + 1) : ℝ) * (k + 1) = S.choose k * (S - k) := by
      have := Nat.choose_succ_right_eq S k
      have h2 : ((S.choose (k + 1) * (k + 1) : ℕ) : ℝ) = ((S.choose k * (S - k) : ℕ) : ℝ) := by rw [this]
      push_cast [Nat.cast_sub (show k ≤ S by omega)] at h2
      exact h2
    have p1 : (0 : ℝ) < S.choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have p2 : (0 : ℝ) < S.choose (k + 1) := by exact_mod_cast Nat.choose_pos hk
    have p3 : (0 : ℝ) < S - k := by linarith
    have p4 : (0 : ℝ) < k + 1 := by positivity
    constructor
    · rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      rw [show ((k : ℝ) + 1) * √(S.choose k : ℝ)⁻¹ * ((k + 1) * √(S.choose k : ℝ)⁻¹) = (k + 1) ^ 2 * (√(S.choose k : ℝ)⁻¹ * √(S.choose k : ℝ)⁻¹) by ring, Real.mul_self_sqrt (by positivity)]
      field_simp
      linear_combination (-1 : ℝ) * c1
    · rw [← Real.sqrt_mul (by positivity), Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
      rw [show ((S : ℝ) - k) * √(S.choose (k + 1) : ℝ)⁻¹ * ((S - k) * √(S.choose (k + 1) : ℝ)⁻¹) = (S - k) ^ 2 * (√(S.choose (k + 1) : ℝ)⁻¹ * √(S.choose (k + 1) : ℝ)⁻¹) by ring, Real.mul_self_sqrt (by positivity)]
      field_simp
      linear_combination c1
  have two : ∀ x : ℝ, √(4 * x) = 2 * √x := fun x => by
    rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- the term above
  have t1 : √(((S : ℝ) - ((2 * n - S : ℤ) : ℝ)) * (S + ((2 * n - S : ℤ) : ℝ) + 2)) * (if n + 1 ≤ S then s ^ (n + 1) * colN S R (n + 1) else 0) =
      2 * s * s ^ n * ((n + 1) * TwoReflections.Left.profile S R (n + 1)) * (√(S.choose n))⁻¹ := by
    split_ifs with h
    · rw [show ((S : ℝ) - ((2 * n - S : ℤ) : ℝ)) * (S + ((2 * n - S : ℤ) : ℝ) + 2) = 4 * ((S - n) * (n + 1)) by push_cast; ring, two]
      unfold colN
      have := (step n h).1
      rw [Real.sqrt_inv, Real.sqrt_inv] at this
      linear_combination (2 * s ^ (n + 1) * TwoReflections.Left.profile S R (n + 1)) * this
    · rw [profile_top hRS hR (by omega : S < n + 1)]; simp
  have t2 : √(((S : ℝ) - (((2 * n - S : ℤ) : ℝ) - 2)) * (S + (((2 * n - S : ℤ) : ℝ) - 2) + 2)) * (if n = 0 then 0 else s ^ (n - 1) * colN S R (n - 1)) =
      2 * s * s ^ n * (if n = 0 then 0 else (S - n + 1 : ℝ) * TwoReflections.Left.profile S R (n - 1)) * (√(S.choose n))⁻¹ := by
    split_ifs with h
    · simp
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      rw [show ((S : ℝ) - (((2 * (k + 1 : ℕ) - S : ℤ) : ℝ) - 2)) * (S + (((2 * (k + 1 : ℕ) - S : ℤ) : ℝ) - 2) + 2) = 4 * ((S - k) * (k + 1)) by push_cast; ring, two]
      unfold colN
      have := (step k hn).2
      rw [Real.sqrt_inv, Real.sqrt_inv] at this
      simp only [Nat.add_sub_cancel]
      push_cast
      linear_combination (2 * s ^ k * TwoReflections.Left.profile S R k) * this - (2 * (S - k) * s ^ k * TwoReflections.Left.profile S R k * (√(S.choose (k + 1) : ℝ))⁻¹) * hs
  have e1 : col S R s (2 * n - S + 2) = ((if n + 1 ≤ S then s ^ (n + 1) * colN S R (n + 1) else 0 : ℝ) : ℂ) := by
    split_ifs with h
    · exact col_eq S R s h (by push_cast; ring)
    · unfold col; rw [ite_eq_right]
      · simp
      · rintro ⟨h1, -⟩; have := abs_le.1 h1; omega
  have e2 : col S R s (2 * n - S - 2) = ((if n = 0 then 0 else s ^ (n - 1) * colN S R (n - 1) : ℝ) : ℂ) := by
    split_ifs with h
    · unfold col; rw [ite_eq_right]
      · simp
      · rintro ⟨h1, -⟩; have := abs_le.1 h1; omega
    · exact col_eq S R s (by omega) (by omega)
  rw [e1, e2, col_eq S R s hn rfl]
  have t3 := congrArg₂ (· + ·) t1 t2
  have t4 : 2 * s * s ^ n * ((n + 1) * TwoReflections.Left.profile S R (n + 1)) * (√(S.choose n))⁻¹ + 2 * s * s ^ n * (if n = 0 then 0 else (S - n + 1 : ℝ) * TwoReflections.Left.profile S R (n - 1)) * (√(S.choose n))⁻¹ =
      2 * s * R * (s ^ n * colN S R n) := by
    unfold colN; linear_combination (2 * s * s ^ n * (√(S.choose n))⁻¹) * he
  exact_mod_cast t3.trans t4

end PairingMeasurements.StateSite
