/-
The mass of a block, and the approximation of a vector by a step function: the logarithmic number of scales gives a small factor.
-/
import PairingMeasurements.FrameBessel
import PairingMeasurements.FrameJump

namespace PairingMeasurements.Frame

open Finset Wave

lemma harmonic_ico {a b : ℕ} (hab : a ≤ b) : Real.log (1 + b) - Real.log (1 + a) ≤ ∑ j ∈ Ico a b, 1 / (1 + (j : ℝ)) ∧ ∑ j ∈ Ico a b, 1 / (1 + (j : ℝ)) ≤ Real.log (1 + b) - Real.log (1 + a) + 1 / (1 + a) - 1 / (1 + b) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [sum_Ico_succ_top hab]
    have hb : (0 : ℝ) < 1 + b := by positivity
    have h1 := Real.log_le_sub_one_of_pos (show 0 < (1 + ((b + 1 : ℕ) : ℝ)) / (1 + b) by positivity)
    have h2 := Real.log_le_sub_one_of_pos (show 0 < (1 + (b : ℝ)) / (1 + ((b + 1 : ℕ) : ℝ)) by positivity)
    rw [Real.log_div (by positivity) (by positivity)] at h1 h2
    have e1 : (1 + ((b + 1 : ℕ) : ℝ)) / (1 + b) - 1 = 1 / (1 + b) := by push_cast; field_simp; ring
    have e2 : (1 + (b : ℝ)) / (1 + ((b + 1 : ℕ) : ℝ)) - 1 = -(1 / (1 + ((b + 1 : ℕ) : ℝ))) := by push_cast; field_simp; ring
    rw [e1] at h1; rw [e2] at h2
    constructor <;> linarith [ih.1, ih.2]

lemma blk_iff {ζ : ℝ} (hζ : 0 < ζ) (j r : ℕ) : blk ζ j = r ↔ r * ζ ≤ Real.log (1 + (j : ℝ)) ∧ Real.log (1 + (j : ℝ)) < (r + 1) * ζ := by
  unfold blk
  rw [Nat.floor_eq_iff (div_nonneg (u_nonneg j) hζ.le), le_div_iff₀ hζ, div_lt_iff₀ hζ]

/-- **The mass of a full block.** -/
lemma block_sum {ζ : ℝ} (hζ : 0 < ζ) {m r : ℕ} (hm : (r + 1) * ζ ≤ Real.log (1 + (m : ℝ))) :
    |∑ j ∈ range m with blk ζ j = r, 1 / (1 + (j : ℝ)) - ζ| ≤ 2 * Real.exp (-(r * ζ)) := by
  set a := Real.exp (r * ζ) with ha
  set b := Real.exp ((r + 1) * ζ) with hb
  have hrζ : 0 ≤ r * ζ := by positivity
  have ha1 : 1 ≤ a := Real.one_le_exp hrζ
  have hab : a ≤ b := Real.exp_le_exp.2 (by linarith)
  have hbm : b ≤ 1 + m := by
    have := Real.exp_le_exp.2 hm
    rwa [Real.exp_log (by positivity)] at this
  obtain ⟨u, hu⟩ : ∃ u, ⌈a⌉₊ = u + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (by linarith)).ne'
  obtain ⟨w, hw⟩ : ∃ w, ⌈b⌉₊ = w + 1 := Nat.exists_eq_succ_of_ne_zero (Nat.ceil_pos.2 (by linarith)).ne'
  have huw : u ≤ w := by have := Nat.ceil_mono hab; omega
  have hwm : w ≤ m := by
    have : ⌈b⌉₊ ≤ 1 + m := Nat.ceil_le.2 (by push_cast; exact hbm)
    omega
  have u1 : a ≤ 1 + u := by have := Nat.le_ceil a; rw [hu] at this; push_cast at this; linarith
  have u2 : 1 + u < a + 1 := by have := Nat.ceil_lt_add_one (show 0 ≤ a by linarith); rw [hu] at this; push_cast at this; linarith
  have w1 : b ≤ 1 + w := by have := Nat.le_ceil b; rw [hw] at this; push_cast at this; linarith
  have w2 : 1 + w < b + 1 := by have := Nat.ceil_lt_add_one (show 0 ≤ b by linarith); rw [hw] at this; push_cast at this; linarith
  have hset : (range m).filter (fun j => blk ζ j = r) = Ico u w := by
    ext j
    have hj : (0 : ℝ) < 1 + j := by positivity
    rw [mem_filter, mem_range, mem_Ico, blk_iff hζ, Real.le_log_iff_exp_le hj, Real.log_lt_iff_lt_exp hj, ← ha, ← hb]
    have k1 : a ≤ 1 + j ↔ u ≤ j := by
      rw [show (1 : ℝ) + j = ((j + 1 : ℕ) : ℝ) by push_cast; ring, ← Nat.ceil_le, hu]; omega
    have k2 : (1 + j : ℝ) < b ↔ j < w := by
      rw [show (1 : ℝ) + j = ((j + 1 : ℕ) : ℝ) by push_cast; ring, ← Nat.lt_ceil, hw]; omega
    rw [k1, k2]; omega
  obtain ⟨h1, h2⟩ := harmonic_ico huw
  have hap : 0 < a := by linarith
  have hbp : 0 < b := by linarith
  have la : Real.log a = r * ζ := Real.log_exp _
  have lb : Real.log b = (r + 1) * ζ := Real.log_exp _
  have l1 := Real.log_le_log hap u1
  have l2 := Real.log_le_log hbp w1
  have l3 : Real.log (1 + u) ≤ Real.log a + 1 / a := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 + (u : ℝ)) / a by positivity)
    rw [Real.log_div (by positivity) hap.ne'] at this
    have : (1 + (u : ℝ)) / a - 1 ≤ 1 / a := by rw [div_sub_one hap.ne']; exact div_le_div_of_nonneg_right (by linarith) hap.le
    linarith
  have l4 : Real.log (1 + w) ≤ Real.log b + 1 / b := by
    have := Real.log_le_sub_one_of_pos (show 0 < (1 + (w : ℝ)) / b by positivity)
    rw [Real.log_div (by positivity) hbp.ne'] at this
    have : (1 + (w : ℝ)) / b - 1 ≤ 1 / b := by rw [div_sub_one hbp.ne']; exact div_le_div_of_nonneg_right (by linarith) hbp.le
    linarith
  have l5 : 1 / b ≤ 1 / a := one_div_le_one_div_of_le hap hab
  have l6 : 1 / (1 + (u : ℝ)) ≤ 1 / a := one_div_le_one_div_of_le hap u1
  have l7 : (0 : ℝ) ≤ 1 / (1 + w) := by positivity
  have l8 : 0 < 1 / a := by positivity
  rw [hset, Real.exp_neg, ← ha, ← one_div, abs_le]
  constructor <;> linarith

lemma blk_div {ζ : ℝ} (k i : ℕ) : blk (2 ^ k * ζ) i = blk ζ i / 2 ^ k := by
  unfold blk
  rw [← Nat.floor_div_natCast, div_div, mul_comm]; push_cast; rfl

/-- The weighted mean minimises, in a weak form. -/
lemma jensen (Q : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ j, 0 ≤ w j) (f : ℕ → ℂ) (hE : 0 < ∑ j ∈ Q, w j) (z : ℂ) :
    ‖z - (∑ j ∈ Q, (w j : ℂ) * f j) / ((∑ j ∈ Q, w j : ℝ) : ℂ)‖ ^ 2 ≤ (∑ j ∈ Q, w j * ‖z - f j‖ ^ 2) / ∑ j ∈ Q, w j := by
  set E := ∑ j ∈ Q, w j with hEd
  have hE' : (E : ℂ) ≠ 0 := by exact_mod_cast hE.ne'
  have e : z - (∑ j ∈ Q, (w j : ℂ) * f j) / (E : ℂ) = (∑ j ∈ Q, (w j : ℂ) * (z - f j)) / (E : ℂ) := by
    rw [eq_div_iff hE', sub_mul, div_mul_cancel₀ _ hE']
    simp only [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, hEd]; push_cast; ring
  have h1 : ‖∑ j ∈ Q, (w j : ℂ) * (z - f j)‖ ≤ ∑ j ∈ Q, √(w j) * (√(w j) * ‖z - f j‖) := (norm_sum_le _ _).trans (sum_le_sum fun j _ => by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw j), ← mul_assoc, Real.mul_self_sqrt (hw j)])
  have h2 := sum_mul_sq_le_sq_mul_sq Q (fun j => √(w j)) fun j => √(w j) * ‖z - f j‖
  simp only [mul_pow, Real.sq_sqrt (hw _)] at h2
  rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hE, div_pow, div_le_div_iff₀ (by positivity) hE]
  have h3 := (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2
  rw [← hEd] at h3
  nlinarith

end PairingMeasurements.Frame
