/-
The right end, part 19: approximate solutions with a bound for a continuous mean.
-/
import PrescribedMean.RightDense

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {σ : ℝ} {k : ℕ}

theorem prM_bound {X : ℝ} (hX : 0 ≤ X) (m : ℕ) : ∀ G : ℝ → ℝ, Continuous G → ∀ y ∈ Icc 0 X, |(pr 0)^[m + 1] G y| ≤ X ^ m * ∫ x in (0 : ℝ)..X, |G x| := by
  induction m with
  | zero =>
    intro G hG y hy
    rw [pow_zero, one_mul]
    exact (intervalIntegral.abs_integral_le_integral_abs hy.1).trans (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 (Eventually.of_forall fun _ => abs_nonneg _)
      (hG.abs.intervalIntegrable _ _))
  | succ m ih =>
    intro G hG y hy
    rw [Function.iterate_succ_apply', pr, ← Real.norm_eq_abs]
    set N := X ^ m * ∫ x in (0 : ℝ)..X, |G x|
    have hN : 0 ≤ N := (abs_nonneg _).trans (ih G hG 0 ⟨le_rfl, hX⟩)
    calc _ ≤ N * |y - 0| := intervalIntegral.norm_integral_le_of_norm_le_const fun z hz => by
          rw [uIoc_of_le hy.1] at hz; exact ih G hG z ⟨hz.1.le, hz.2.trans hy.2⟩
      _ ≤ N * X := by rw [sub_zero, abs_of_nonneg hy.1]; gcongr; exact hy.2
      _ = _ := by simp only [N]; ring

/-- Cauchy's inequality on an interval. -/
theorem sq_int_le {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ2 : MemLp φ 2 volume) {p q : ℝ} (hpq : p < q) : (∫ s in p..q, |φ s|) ^ 2 ≤ (q - p) * ∫ s, φ s ^ 2 := by
  set m := ∫ s in p..q, |φ s|
  have hl : 0 < q - p := by linarith
  have h1 : 0 ≤ ∫ s in p..q, (|φ s| - m / (q - p)) ^ 2 := intervalIntegral.integral_nonneg hpq.le fun _ _ => sq_nonneg _
  have h2 : ∫ s in p..q, (|φ s| - m / (q - p)) ^ 2 = (∫ s in p..q, φ s ^ 2) - m ^ 2 / (q - p) := by
    have e : ∀ s, (|φ s| - m / (q - p)) ^ 2 = φ s ^ 2 - 2 * (m / (q - p)) * |φ s| + (m / (q - p)) ^ 2 := fun s => by rw [sub_sq, sq_abs]; ring
    simp only [e]
    have a1 : IntervalIntegrable (fun s => φ s ^ 2) volume p q := (hφ.pow 2).intervalIntegrable _ _
    have a2 : IntervalIntegrable (fun s => 2 * (m / (q - p)) * |φ s|) volume p q := (hφ.abs.const_mul _).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (a1.sub a2) intervalIntegrable_const, intervalIntegral.integral_sub a1 a2, intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp only [smul_eq_mul]
    field_simp; ring
  have h3 : ∫ s in p..q, φ s ^ 2 ≤ ∫ s, φ s ^ 2 := by
    rw [intervalIntegral.integral_of_le hpq.le]
    exact setIntegral_le_integral hφ2.integrable_sq (Eventually.of_forall fun s => sq_nonneg _)
  rw [h2] at h1
  have h4 : m ^ 2 / (q - p) ≤ ∫ s, φ s ^ 2 := by linarith
  rwa [div_le_iff₀ hl, mul_comm] at h4

/-- The change of variables for the first norm. -/
theorem int_xx_le {f : ℝ → ℝ} (hf : Continuous f) {φ : ℝ → ℝ} (hφ : Continuous φ) (hφ2 : MemLp φ 2 volume) {p q W : ℝ} (hpq : p < q) (hW : 0 ≤ W)
    (h0 : ∀ y ≤ xx q, f y = 0) (h : ∀ s ∈ Icc p q, |f (xx s)| ≤ W * |φ s|) :
    ∫ y in (0 : ℝ)..xx p, |f y| ≤ uu p ^ 2 * W * √(q - p) * √(∫ s, φ s ^ 2) := by
  have e0 : ∫ y in (0 : ℝ)..xx q, |f y| = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_le (xx_pos q).le] at hy
    simp only; rw [h0 y hy.2, abs_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.abs.intervalIntegrable 0 (xx q)) (hf.abs.intervalIntegrable (xx q) (xx p)), e0, zero_add]
  have hu : Continuous fun s => -uu s ^ 2 := (continuous_uu.pow 2).neg
  have e1 := intervalIntegral.integral_comp_mul_deriv (a := q) (b := p) (f := xx) (f' := fun s => -uu s ^ 2) (g := fun y => |f y|) (fun s _ => xx_deriv s) hu.continuousOn hf.abs
  rw [← e1, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  have hc1 : Continuous fun s => -(((fun y => |f y|) ∘ xx) s * -uu s ^ 2) := ((hf.abs.comp continuous_xx).mul hu).neg
  calc _ ≤ ∫ s in p..q, uu p ^ 2 * W * |φ s| := by
        refine intervalIntegral.integral_mono_on hpq.le (hc1.intervalIntegrable _ _) ((hφ.abs.const_mul _).intervalIntegrable _ _) fun s hs => ?_
        have h1 : uu s ≤ uu p := by unfold uu; have := Real.exp_le_exp.2 (show -s ≤ -p by linarith [hs.1]); linarith
        have h2 := (uu_pos s).le
        calc _ = |f (xx s)| * uu s ^ 2 := by simp only [Function.comp]; ring
          _ ≤ W * |φ s| * uu p ^ 2 := by gcongr; exact h s hs
          _ = _ := by ring
    _ = uu p ^ 2 * W * ∫ s in p..q, |φ s| := intervalIntegral.integral_const_mul _ _
    _ ≤ uu p ^ 2 * W * (√(q - p) * √(∫ s, φ s ^ 2)) := by
        gcongr
        rw [← Real.sqrt_mul (by linarith)]
        exact Real.le_sqrt_of_sq_le (sq_int_le hφ hφ2 hpq)
    _ = _ := by ring

/-- The square integral of a bounded solution. -/
theorem int_sq_le {Z : ℝ × ℝ → ℝ} {φ : ℝ → ℝ} (hφ2 : MemLp φ 2 volume) {C L b : ℝ} (h : ∀ p, |Z p| ≤ C * (|φ p.1| + L * (Iic b).indicator (fun s => (xx s)⁻¹) p.1)) :
    ∫ p, Z p ^ 2 ∂μc ≤ 2 * C ^ 2 * Real.pi * ((∫ s, φ s ^ 2) + L ^ 2 * ∫ s, (Iic b).indicator (fun s => (xx s)⁻¹) s ^ 2) := by
  have i1 := (memLp_fst hφ2).integrable_sq
  have i2 := (memLp_fst (memLp_major b)).integrable_sq
  have e : ∀ f : ℝ → ℝ, ∫ p : ℝ × ℝ, f p.1 ∂μc = Real.pi * ∫ s, f s := fun f => by
    rw [μc_eq]
    have := integral_prod_mul (μ := volume) (ν := volume.restrict (Ioo 0 Real.pi)) f fun _ => (1 : ℝ)
    simp only [mul_one] at this
    rw [this]; simp [Real.pi_pos.le, mul_comm]
  calc _ ≤ ∫ p : ℝ × ℝ, 2 * C ^ 2 * (φ p.1 ^ 2 + L ^ 2 * (Iic b).indicator (fun s => (xx s)⁻¹) p.1 ^ 2) ∂μc := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) ((i1.add (i2.const_mul _)).const_mul _) (Eventually.of_forall fun p => ?_)
        have h1 := pow_le_pow_left₀ (abs_nonneg _) (h p) 2
        rw [sq_abs] at h1
        refine h1.trans ?_
        set r := (Iic b).indicator (fun s => (xx s)⁻¹) p.1
        show _ ≤ 2 * C ^ 2 * (φ p.1 ^ 2 + L ^ 2 * r ^ 2)
        rw [← sq_abs (φ p.1)]
        nlinarith [mul_nonneg (sq_nonneg C) (sq_nonneg (|φ p.1| - L * r))]
    _ = _ := by
        rw [integral_const_mul, integral_add i1 (i2.const_mul _), integral_const_mul, e fun s => φ s ^ 2, e fun s => (Iic b).indicator (fun s => (xx s)⁻¹) s ^ 2]
        ring

end PrescribedMean.Right
