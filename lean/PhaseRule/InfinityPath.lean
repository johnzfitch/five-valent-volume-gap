/-
Bounds for a linear equation `J' = λ J + e` along the path from a point of the strip `|Im w| ≤ π` to a point of the real axis:
first the vertical segment to the real axis, then the real axis. The integrating factor is assumed to decrease along the path.
-/
import Mathlib

namespace PhaseRule.InfinityAux

open Complex Set

/-- The rectangle `X ≤ Re w ≤ n`, `|Im w| ≤ π`. -/
def Rect (X n : ℝ) : Set ℂ := {w | X ≤ w.re ∧ w.re ≤ n ∧ |w.im| ≤ Real.pi}

/-- The estimate on one segment `w + t c`, `0 ≤ t ≤ T`. The function `B` is a primitive of the bound for `e`. -/
theorem damped_segment {J e lam E : ℂ → ℂ} {w c : ℂ} (hc : ‖c‖ = 1) {T : ℝ} (hT : 0 ≤ T) {B B' : ℝ → ℝ} (hB : ∀ t, HasDerivAt B (B' t) t)
    (hE0 : E w ≠ 0) (hE : ∀ z, HasDerivAt E (-lam z * E z) z) (hmono : ∀ t ∈ Icc 0 T, ‖E (w + t * c)‖ ≤ ‖E w‖)
    (hJ : ∀ t ∈ Icc 0 T, HasDerivAt J (lam (w + t * c) * J (w + t * c) + e (w + t * c)) (w + t * c))
    (he : ∀ t ∈ Icc 0 T, ‖e (w + t * c)‖ ≤ B' t) : ‖J w‖ ≤ ‖J (w + T * c)‖ + (B T - B 0) := by
  have hEn : 0 < ‖E w‖ := norm_pos_iff.2 hE0
  have hr : ∀ t ∈ Icc 0 T, ‖E (w + t * c) / E w‖ ≤ 1 := fun t ht => by
    rw [norm_div]; exact (div_le_one hEn).2 (hmono t ht)
  have hd : ∀ t ∈ Icc 0 T, HasDerivAt (fun t : ℝ => J (w + t * c) * (E (w + t * c) / E w) - J w)
      (e (w + t * c) * (E (w + t * c) / E w) * c) t := by
    intro t ht
    have h1 : HasDerivAt (fun z : ℂ => w + z * c) c (t : ℂ) := by
      simpa using ((hasDerivAt_id (t : ℂ)).mul_const c).const_add w
    have h2 := ((hJ t ht).fun_mul ((hE (w + t * c)).div_const (E w))).sub_const (J w)
    convert! (HasDerivAt.comp (t : ℂ) h2 h1).comp_ofReal using 1
    ring
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary (a := (0 : ℝ)) (b := T) (B := fun t => B t - B 0)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [hE0]) (fun t => (hB t).sub_const _)
    (fun t ht => by
      have ht' := Ico_subset_Icc_self ht
      rw [norm_mul, norm_mul, hc, mul_one]
      exact (mul_le_of_le_one_right (norm_nonneg _) (hr t ht')).trans (he t ht')) (right_mem_Icc.2 hT)
  have h3 : ‖J (w + T * c) * (E (w + T * c) / E w)‖ ≤ ‖J (w + T * c)‖ := by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hr T (right_mem_Icc.2 hT))
  have h4 := norm_sub_norm_le (J w) (J (w + T * c) * (E (w + T * c) / E w))
  rw [norm_sub_rev] at h4
  linarith

/-- The unit direction from `w` to the real axis. -/
theorem exists_direction (w : ℂ) : ∃ c : ℂ, ‖c‖ = 1 ∧ w + (|w.im| : ℝ) * c = w.re ∧
    ∀ t ∈ Icc 0 |w.im|, (w + t * c).re = w.re ∧ |(w + t * c).im| = |w.im| - t := by
  rcases le_total 0 w.im with h | h
  · refine ⟨-I, by simp, by apply Complex.ext <;> simp [abs_of_nonneg h], fun t ht => ⟨by simp, ?_⟩⟩
    rw [abs_of_nonneg h] at ht ⊢
    simp only [add_im, mul_im, ofReal_re, neg_im, I_im, ofReal_im, neg_re, I_re]
    rw [abs_of_nonneg (by linarith [ht.2])]; ring
  · refine ⟨I, by simp, by apply Complex.ext <;> simp [abs_of_nonpos h], fun t ht => ⟨by simp, ?_⟩⟩
    rw [abs_of_nonpos h] at ht ⊢
    simp only [add_im, mul_im, ofReal_re, I_im, ofReal_im, I_re]
    rw [abs_of_nonpos (by linarith [ht.2])]; ring

/-- The estimate along the path from `w` to the real axis and then to `n`. -/
theorem damped_path {X n : ℝ} {J e lam E : ℂ → ℂ} (hE0 : ∀ z, E z ≠ 0) (hE : ∀ z, HasDerivAt E (-lam z * E z) z)
    (hV : ∀ z z' : ℂ, z'.re = z.re → |z'.im| ≤ |z.im| → |z.im| ≤ Real.pi → ‖E z'‖ ≤ ‖E z‖)
    (hH : ∀ x t : ℝ, X ≤ x → x ≤ t → ‖E t‖ ≤ ‖E x‖) (hJ : ∀ z ∈ Rect X n, HasDerivAt J (lam z * J z + e z) z) {η K : ℝ} (hη : 0 ≤ η)
    (hK : 0 ≤ K) (he : ∀ z ∈ Rect X n, ‖e z‖ ≤ η + K * Real.exp (-z.re)) {w : ℂ} (hw : w ∈ Rect X n) :
    ‖J w‖ ≤ ‖J n‖ + η * (n - w.re + 4) + 5 * K * Real.exp (-w.re) := by
  obtain ⟨hw1, hw2, hw3⟩ := hw
  obtain ⟨c, hc, hc1, hc2⟩ := exists_direction w
  have hmem : ∀ t ∈ Icc 0 |w.im|, w + t * c ∈ Rect X n := by
    intro t ht
    obtain ⟨h1, h2⟩ := hc2 t ht
    refine ⟨h1 ▸ hw1, h1 ▸ hw2, ?_⟩
    rw [h2]; linarith [ht.1]
  have h1 := damped_segment (J := J) (e := e) hc (abs_nonneg w.im) (B := fun t => (η + K * Real.exp (-w.re)) * t) (B' := fun _ => η + K * Real.exp (-w.re))
    (fun t => by simpa using (hasDerivAt_id t).const_mul (η + K * Real.exp (-w.re))) (hE0 w) hE
    (fun t ht => hV _ _ (hc2 t ht).1 (by rw [(hc2 t ht).2]; linarith [ht.1]) hw3) (fun t ht => hJ _ (hmem t ht))
    (fun t ht => by have := he _ (hmem t ht); rwa [(hc2 t ht).1] at this)
  rw [hc1] at h1
  have hmem2 : ∀ t ∈ Icc 0 (n - w.re), (w.re : ℂ) + t * 1 ∈ Rect X n := by
    intro t ht
    refine ⟨?_, ?_, ?_⟩
    · simp; linarith [ht.1]
    · simp; linarith [ht.2]
    · simp [Real.pi_pos.le]
  have h2 := damped_segment (J := J) (e := e) (w := w.re) (c := 1) (by simp) (sub_nonneg.2 hw2)
    (B := fun t => η * t - K * Real.exp (-(w.re + t))) (B' := fun t => η + K * Real.exp (-(w.re + t)))
    (fun t => by
      have h3 := (((hasDerivAt_id t).const_add w.re).fun_neg).exp.const_mul K
      convert! ((hasDerivAt_id t).const_mul η).fun_sub h3 using 1
      simp) (hE0 _) hE
    (fun t ht => by have := hH w.re (w.re + t) hw1 (by linarith [ht.1]); simpa using this) (fun t ht => hJ _ (hmem2 t ht))
    (fun t ht => by have := he _ (hmem2 t ht); simpa using this)
  have h3 : (w.re : ℂ) + ((n - w.re : ℝ) : ℂ) * 1 = n := by push_cast; ring
  rw [h3] at h2
  simp only [mul_zero, add_zero, zero_sub, sub_neg_eq_add, sub_zero] at h1 h2
  have h4 : |w.im| ≤ 4 := hw3.trans Real.pi_le_four
  have h5 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ η + K * Real.exp (-w.re) by positivity)
  have h6 : 0 ≤ K * Real.exp (-(w.re + (n - w.re))) := by positivity
  nlinarith

end PhaseRule.InfinityAux
