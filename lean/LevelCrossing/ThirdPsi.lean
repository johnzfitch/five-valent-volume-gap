/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the real part of the digamma function on a vertical line, and the derivative of the phase as a
finite sum: a step of two in the frequency adds rational functions.
-/
import PhaseRule.PhaseFormula

namespace LevelCrossing.ThirdPsi

open Complex Filter Topology PhaseRule

/-- The real part of the digamma function. -/
noncomputable def ps (x y : ℝ) : ℝ := (digamma (x + y * I)).re

/-- The real part of `1 / (a + ip)`. -/
noncomputable def rh (a p : ℝ) : ℝ := a / (a ^ 2 + p ^ 2)

theorem rh_eq (a p : ℝ) : ((a + p * I : ℂ)⁻¹).re = rh a p := by
  rw [inv_re, normSq_add_mul_I]; simp [rh]

theorem line_ne {y : ℝ} (hy : y ≠ 0) (x : ℝ) (m : ℕ) : (x + y * I : ℂ) ≠ -m := fun h => hy (by simpa using congrArg im h)

theorem line_ne' {x : ℝ} (hx : 0 < x) (y : ℝ) (m : ℕ) : (x + y * I : ℂ) ≠ -m := fun h => by
  have h1 := congrArg re h
  simp at h1
  have := m.cast_nonneg (α := ℝ)
  linarith

theorem ps_succ {x y : ℝ} (h : ∀ m : ℕ, (x + y * I : ℂ) ≠ -m) : ps (x + 1) y = ps x y + rh x y := by
  unfold ps
  rw [show ((x + 1 : ℝ) : ℂ) + y * I = (x + y * I) + 1 by push_cast; ring, digamma_apply_add_one _ h, add_re, rh_eq]

theorem ps_add {x y : ℝ} (hx : 0 < x) (n : ℕ) : ps (x + n) y = ps x y + ∑ k ∈ Finset.range n, rh (x + k) y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : 0 < x + n := by positivity
    rw [show x + (n + 1 : ℕ) = x + n + 1 by push_cast; ring, ps_succ (line_ne' h y), ih, Finset.sum_range_succ]; ring

theorem rh_diff {a : ℝ} (ha : 0 < a) (y : ℝ) : 0 ≤ rh a 0 - rh a y ∧ rh a 0 - rh a y ≤ y ^ 2 * (1 / a ^ 3) := by
  have e : rh a 0 - rh a y = y ^ 2 / (a * (a ^ 2 + y ^ 2)) := by unfold rh; field_simp; ring
  rw [e]
  refine ⟨by positivity, ?_⟩
  rw [mul_one_div]
  exact div_le_div_of_nonneg_left (sq_nonneg y) (by positivity) (by nlinarith [mul_nonneg ha.le (sq_nonneg y)])

theorem cube_sum {x : ℝ} (hx : 0 < x) (n : ℕ) : ∑ k ∈ Finset.range n, 1 / (x + k) ^ 3 ≤ 1 / x ^ 3 + 1 / (2 * x * (x + 1)) := by
  have h : ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), 1 / (x + k) ^ 3 ≤ 1 / x ^ 3 + 1 / (2 * x * (x + 1)) - 1 / (2 * (x + n) * (x + n + 1)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have ha : 0 < x + n := by positivity
      have h1 : 1 / (x + (n + 1 : ℕ)) ^ 3 ≤ 1 / (2 * (x + n) * (x + n + 1)) - 1 / (2 * (x + (n + 1 : ℕ)) * (x + (n + 1 : ℕ) + 1)) := by
        push_cast
        set a := x + n
        rw [show x + ((n : ℝ) + 1) = a + 1 by simp only [a]; ring]
        have e : 1 / (2 * a * (a + 1)) - 1 / (2 * (a + 1) * (a + 1 + 1)) = 1 / (a * (a + 1) * (a + 2)) := by field_simp; ring
        rw [e]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith
  have h0 : (0 : ℝ) ≤ 1 / (2 * (x + n) * (x + n + 1)) := by positivity
  refine le_trans ?_ ((h n).trans (by linarith))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ n)) fun k _ _ => by positivity

theorem ps_far (x y : ℝ) : Tendsto (fun n : ℕ => ps (x + n) y - ps (x + n) 0) atTop (𝓝 0) := by
  have h1 : ∀ y : ℝ, Tendsto (fun n : ℕ => ps (x + n) y - Real.log (x + n)) atTop (𝓝 0) := fun y => by
    have hx : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
    have hre : ∀ n : ℕ, (((x + n : ℝ) : ℂ) + y * I).re = x + n := fun n => by simp
    have h2 : ∀ᶠ n : ℕ in atTop, 2 < x + (n : ℝ) := hx.eventually_gt_atTop 2
    have t1 : Tendsto (fun n : ℕ => PhaseAux.tail (((x + n : ℝ) : ℂ) + y * I)) atTop (𝓝 0) := by
      refine PhaseAux.tendsto_tail (h2.mono fun n hn => by rw [hre]; exact hn) fun k => ?_
      have h3 : Tendsto (fun n : ℕ => (x + (n : ℝ) + k)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ _ hx)
      refine squeeze_zero' (.of_forall fun n => norm_nonneg _) (h2.mono fun n hn => ?_) h3
      rw [norm_inv]
      refine inv_anti₀ (by positivity) ?_
      have := (le_abs_self _).trans (abs_re_le_norm (((x + n : ℝ) : ℂ) + y * I + k))
      simpa using this
    have t2 : Tendsto (fun n : ℕ => Real.log ‖((x + n : ℝ) : ℂ) + y * I‖ - Real.log (x + n)) atTop (𝓝 0) := by
      have h3 : Tendsto (fun n : ℕ => ‖(1 : ℂ) + (y * I) * (((x + n : ℝ))⁻¹ : ℝ)‖) atTop (𝓝 1) := by
        have h4 : Tendsto (fun n : ℕ => (((x + (n : ℝ))⁻¹ : ℝ) : ℂ)) atTop (𝓝 ((0 : ℝ) : ℂ)) := (continuous_ofReal.tendsto 0).comp (tendsto_inv_atTop_zero.comp hx)
        have h5 := ((h4.const_mul (y * I)).const_add 1).norm
        simpa using h5
      have h6 := (Real.continuousAt_log one_ne_zero).tendsto.comp h3
      rw [Real.log_one] at h6
      refine h6.congr' (h2.mono fun n hn => ?_)
      have h7 : 0 < x + n := by linarith
      have h8 : ‖((x + n : ℝ) : ℂ) + y * I‖ = (x + n) * ‖(1 : ℂ) + (y * I) * (((x + n : ℝ))⁻¹ : ℝ)‖ := by
        have h9 : ((x + n : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h7.ne'
        nth_rewrite 2 [← Real.norm_of_nonneg h7.le]
        rw [← norm_real (x + n), ← norm_mul, ofReal_inv]
        congr 1
        field_simp
      have h9 : ‖(1 : ℂ) + (y * I) * (((x + n : ℝ))⁻¹ : ℝ)‖ ≠ 0 := fun h => by
        have h10 := abs_re_le_norm (((x + n : ℝ) : ℂ) + y * I)
        rw [h8, h, mul_zero, hre] at h10
        linarith [le_abs_self (x + (n : ℝ))]
      simp only [Function.comp_apply]
      rw [h8, Real.log_mul h7.ne' h9]; ring
    have h3 := t2.add ((continuous_re.tendsto 0).comp t1)
    simp only [zero_re, add_zero] at h3
    refine h3.congr' (h2.mono fun n hn => ?_)
    simp only [Function.comp_apply]
    unfold ps
    rw [PhaseAux.digamma_eq_log_add_tail (by rw [hre]; exact hn), add_re, log_re]; ring
  have := (h1 y).sub (h1 0)
  rw [sub_zero] at this
  exact this.congr fun n => by ring

/-- **The real part on a vertical line.** -/
theorem ps_bound {x : ℝ} (hx : 0 < x) (y : ℝ) : ps x 0 ≤ ps x y ∧ ps x y ≤ ps x 0 + y ^ 2 * (1 / x ^ 3 + 1 / (2 * x * (x + 1))) := by
  have e : ∀ n : ℕ, ps x y - ps x 0 = (ps (x + n) y - ps (x + n) 0) + ∑ k ∈ Finset.range n, (rh (x + k) 0 - rh (x + k) y) := fun n => by
    rw [ps_add hx n, ps_add hx n, Finset.sum_sub_distrib]; ring
  have hk : ∀ k : ℕ, 0 < x + (k : ℝ) := fun k => by positivity
  constructor
  · have h : ∀ n : ℕ, ps (x + n) y - ps (x + n) 0 ≤ ps x y - ps x 0 := fun n => by
      rw [e n]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ => (rh_diff (hk k) y).1)
    linarith [le_of_tendsto' (ps_far x y) h]
  · have h : ∀ n : ℕ, ps x y - ps x 0 - y ^ 2 * (1 / x ^ 3 + 1 / (2 * x * (x + 1))) ≤ ps (x + n) y - ps (x + n) 0 := fun n => by
      have h1 : ∑ k ∈ Finset.range n, (rh (x + k) 0 - rh (x + k) y) ≤ y ^ 2 * ∑ k ∈ Finset.range n, 1 / (x + k) ^ 3 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun k _ => (rh_diff (hk k) y).2
      have h2 := mul_le_mul_of_nonneg_left (cube_sum hx n) (sq_nonneg y)
      rw [e n]; linarith
    linarith [ge_of_tendsto' (ps_far x y) h]

/-- The values at `1/2` and `1`. -/
theorem ps_half : ps (1 / 2) 0 = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  unfold ps
  have := digamma_one_half
  rw [show ((1 / 2 : ℝ) : ℂ) + (0 : ℝ) * I = 1 / 2 by push_cast; ring, this]
  have h : (log 2).re = Real.log 2 := by rw [log_re]; simp
  simp [h]

theorem ps_one : ps 1 0 = -Real.eulerMascheroniConstant := by
  unfold ps
  rw [show ((1 : ℝ) : ℂ) + (0 : ℝ) * I = 1 by push_cast; ring, digamma_one]; simp

end LevelCrossing.ThirdPsi
