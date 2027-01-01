/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy of an exact wave in one band, `‖(1 + l_B) χ_k(l_A) w‖ ≤ K n e^{-k}`.
-/
import PairingMeasurements.StateEnergy

namespace PairingMeasurements.State

open Finset Radial Wave SectorRow

/-- The hat function moves by at most the logarithm. -/
lemma hat_lip (k : ℕ) (l l' : ℝ) : |hat k l - hat k l'| ≤ |Real.log (1 + l) - Real.log (1 + l')| := by
  unfold hat
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  have h := abs_abs_sub_abs_le (Real.log (1 + l') - k) (Real.log (1 + l) - k)
  rw [show 1 - |Real.log (1 + l) - k| - (1 - |Real.log (1 + l') - k|) = |Real.log (1 + l') - k| - |Real.log (1 + l) - k| by ring]
  refine h.trans (le_of_eq ?_)
  rw [abs_sub_comm]; congr 1; ring

lemma log_step {x : ℝ} (hx : 0 < x) : Real.log (x + 1) - Real.log x ≤ 1 / x := by
  rw [← Real.log_div (by positivity) hx.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans (le_of_eq ?_)
  field_simp; ring

/-- Neighbouring labels in the hat function. -/
lemma hat_step (k : ℕ) {l l' : ℝ} (hl : 0 ≤ l) (hl' : 0 ≤ l') (h : l' = l + 1 ∨ l = l' + 1) :
    (hat k l - hat k l') ^ 2 ≤ if |Real.log (1 + l) - k| < 2 then 4 / (1 + l) ^ 2 else 0 := by
  have h1 : |Real.log (1 + l) - Real.log (1 + l')| ≤ 2 / (1 + l) := by
    rcases h with h | h
    · have h2 := log_step (x := 1 + l) (by linarith)
      rw [h, abs_sub_comm, ← add_assoc, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith)))]
      exact h2.trans (div_le_div_of_nonneg_right (by norm_num) (by linarith))
    · have h2 := log_step (x := 1 + l') (by linarith)
      rw [h, ← add_assoc, abs_of_nonneg (sub_nonneg.2 (Real.log_le_log (by linarith) (by linarith)))]
      refine h2.trans ?_
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  have h2 : (hat k l - hat k l') ^ 2 ≤ 4 / (1 + l) ^ 2 := by
    rw [← sq_abs]
    refine (pow_le_pow_left₀ (abs_nonneg _) ((hat_lip k l l').trans h1) 2).trans (le_of_eq ?_)
    rw [div_pow]; norm_num
  split_ifs with h3
  · exact h2
  · have h4 : hat k l = 0 := by
      by_contra h5
      exact h3 ((hat_supp h5).trans (by norm_num))
    have h5 : hat k l' = 0 := by
      by_contra h5
      have h6 := abs_lt.1 (hat_supp h5)
      have h7 : |Real.log (1 + l) - Real.log (1 + l')| ≤ 1 := by
        rcases h with h | h
        · have : Real.log (1 + l') ≤ Real.log (1 + l) + 1 := by
            have e := log_step (x := 1 + l) (by linarith)
            have e' : 1 / (1 + l) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            rw [h, ← add_assoc]; linarith
          have h8 := Real.log_le_log (by linarith : 0 < 1 + l) (by linarith : 1 + l ≤ 1 + l')
          rw [abs_le]; constructor <;> linarith
        · have : Real.log (1 + l) ≤ Real.log (1 + l') + 1 := by
            have e := log_step (x := 1 + l') (by linarith)
            have e' : 1 / (1 + l') ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            rw [h, ← add_assoc]; linarith
          have h8 := Real.log_le_log (by linarith : 0 < 1 + l') (by linarith : 1 + l' ≤ 1 + l)
          rw [abs_le]; constructor <;> linarith
      have h8 := abs_le.1 h7
      exact h3 (abs_lt.2 ⟨by linarith, by linarith⟩)
    rw [h4, h5]; norm_num

/-- The labels in a band, with the weight of a wave. -/
lemma band_mass (D : Dat) (k : ℕ) : ∑ i ∈ range D.n, (if |Real.log (1 + D.ell i) - k| < 2 then 1 / (1 + (i : ℝ)) else 0) ≤ 2 * (1 + D.al) * Real.exp 4 := by
  have h0 := D.al_nonneg
  rw [← sum_filter]
  have h1 : ∀ i ∈ (range D.n).filter (fun i : ℕ => |Real.log (1 + D.ell i) - k| < 2), 1 / (1 + (i : ℝ)) ≤ (1 + D.al) * Real.exp (2 - k) ∧ i < ⌈Real.exp (k + 2)⌉₊ := fun i hi => by
    have h2 := abs_lt.1 (mem_filter.1 hi).2
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have hl : 0 < 1 + D.ell i := by linarith [D.ell_nonneg i]
    have h3 : Real.exp (k - 2) ≤ 1 + D.ell i := (Real.le_log_iff_exp_le hl).1 (by linarith)
    have h4 : 1 + D.ell i < Real.exp (k + 2) := (Real.log_lt_iff_lt_exp hl).1 (by linarith)
    have h5 : D.ell i = D.al + i := rfl
    constructor
    · rw [div_le_iff₀ (by positivity)]
      have h6 : Real.exp (2 - k) * Real.exp (k - 2) = 1 := by rw [← Real.exp_add]; simp
      have h7 : 1 + D.ell i ≤ (1 + D.al) * (1 + i) := by rw [h5]; nlinarith
      have h8 := mul_le_mul_of_nonneg_left (h3.trans h7) (Real.exp_pos (2 - (k : ℝ))).le
      rw [h6] at h8; linarith
    · exact Nat.lt_ceil.2 (by linarith)
  refine (sum_le_sum fun i hi => (h1 i hi).1).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have h2 : (((range D.n).filter (fun i : ℕ => |Real.log (1 + D.ell i) - k| < 2)).card : ℝ) ≤ 2 * Real.exp (k + 2) := by
    have h3 := card_le_card (fun i hi => mem_range.2 (h1 i hi).2 : (range D.n).filter (fun i : ℕ => |Real.log (1 + D.ell i) - k| < 2) ⊆ range ⌈Real.exp (k + 2)⌉₊)
    rw [card_range] at h3
    have h4 := Nat.ceil_lt_add_one (Real.exp_pos ((k : ℝ) + 2)).le
    have h5 := Real.one_le_exp (by positivity : 0 ≤ (k : ℝ) + 2)
    have h6 : (((range D.n).filter (fun i : ℕ => |Real.log (1 + D.ell i) - k| < 2)).card : ℝ) ≤ ⌈Real.exp ((k : ℝ) + 2)⌉₊ := by exact_mod_cast h3
    linarith
  refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans (le_of_eq ?_)
  have h3 : Real.exp (k + 2) * Real.exp (2 - k) = Real.exp 4 := by rw [← Real.exp_add]; congr 1; ring
  linear_combination (2 * (1 + D.al)) * h3

end PairingMeasurements.State
