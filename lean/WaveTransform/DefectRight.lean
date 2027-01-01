/-
The defect of the mean map, part 4: the right end, one explicit zero mode near a lift. For `f` continuous with compact support the zero mode with the leading coefficient
`f(s) / √π` differs from the lift of `f` by at most `C sup |∫ f w|`: one integration by parts gains a primitive.
-/
import PrescribedMean.Right

namespace WaveTransform.Defect

open MeasureTheory Set Filter Topology PrescribedMean PrescribedMean.Right
open scoped ContDiff

variable {σ : ℝ} {k : ℕ}

/-- The cut-off of the primitive of order `M`, with the bound by the first primitive. -/
theorem cut_bound' {X : ℝ} (hX : 0 ≤ X) (M : ℕ) : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → ∃ C, 0 ≤ C ∧ ∀ (G : ℝ → ℝ) (S : ℝ), Continuous G → (∀ y ∈ Icc 0 X, |pr 0 G y| ≤ S) →
    ∀ y ∈ Icc 0 X, |iteratedDeriv M (fun y => χ y * (pr 0)^[M] G y) y - χ y * G y| ≤ C * S := by
  induction M with
  | zero => exact fun χ _ => ⟨0, le_rfl, fun G S _ _ y _ => by simp⟩
  | succ M ih =>
    intro χ hχ
    have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
    obtain ⟨C1, hC1, h1⟩ := ih χ hχ
    obtain ⟨C2, hC2, h2⟩ := cut_bound hX M (deriv χ) hχ'
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hχ'.continuous.continuousOn
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, hX⟩)
    refine ⟨C2 * X + m + C1, by positivity, fun G S hG hp y hy => ?_⟩
    have hp2 : ∫ x in (0 : ℝ)..X, |pr 0 G x| ≤ X * S := by
      calc _ ≤ ∫ x in (0 : ℝ)..X, S := intervalIntegral.integral_mono_on hX ((continuous_pr hG).abs.intervalIntegrable _ _) intervalIntegrable_const hp
        _ = X * S := by simp
    have hd : deriv (fun y => χ y * (pr 0)^[M + 1] G y) = (fun y => deriv χ y * (pr 0)^[M] (pr 0 G) y) + fun y => χ y * (pr 0)^[M] G y := by
      funext y
      have a1 := (hχ.differentiable (by simp) y).hasDerivAt
      have a2 : HasDerivAt ((pr 0)^[M + 1] G) ((pr 0)^[M] G y) y := by rw [Function.iterate_succ_apply']; exact pr_deriv (continuous_prM hG M) y
      exact (a1.mul a2).deriv
    have c1 : ContDiff ℝ M fun y => deriv χ y * (pr 0)^[M] (pr 0 G) y := (hχ'.of_le (by exact_mod_cast le_top)).mul (contDiff_prM (continuous_pr hG) M)
    have c2 : ContDiff ℝ M fun y => χ y * (pr 0)^[M] G y := (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hG M)
    rw [iteratedDeriv_succ', hd, iteratedDeriv_add c1.contDiffAt c2.contDiffAt]
    have b1 := h1 G S hG hp y hy
    have b2 := h2 (pr 0 G) (continuous_pr hG) y hy
    have b3 : |deriv χ y * pr 0 G y| ≤ m * S := by rw [abs_mul]; exact mul_le_mul (hm y hy) (hp y hy) (abs_nonneg _) hm0
    have b4 : C2 * ∫ x in (0 : ℝ)..X, |pr 0 G x| ≤ C2 * (X * S) := by gcongr
    calc _ = |(iteratedDeriv M (fun y => deriv χ y * (pr 0)^[M] (pr 0 G) y) y - deriv χ y * pr 0 G y) + deriv χ y * pr 0 G y +
          (iteratedDeriv M (fun y => χ y * (pr 0)^[M] G y) y - χ y * G y)| := by congr 1; ring
      _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)

/-- One integration by parts in the kernel. -/
theorem ibp_one {γ₁ g : ℝ → ℝ} (h1 : ∀ y, HasDerivAt γ₁ (g y) y) (hg : Continuous g) (h0 : γ₁ 0 = 0) (u v x : ℝ) :
    ∫ y in (0 : ℝ)..x, TT σ 1 0 k u v (x - y) * g y = TT σ 1 0 k u v 0 * γ₁ x - ∫ y in (0 : ℝ)..x, TT σ 2 0 k u v (x - y) * γ₁ y := by
  have hc : ∀ ν : ℤ, Continuous fun y => TT σ ν 0 k u v (x - y) := fun ν => (continuous_TT k ν 0).comp (by fun_prop : Continuous fun y : ℝ => (u, v, x - y))
  have hγ : Continuous γ₁ := continuous_iff_continuousAt.2 fun y => (h1 y).continuousAt
  have hd : ∀ y, HasDerivAt (fun y => TT σ 1 0 k u v (x - y)) (TT σ 2 0 k u v (x - y)) y := fun y =>
    ((TT_xi (σ := σ) k 1 0 u v (x - y)).comp y ((hasDerivAt_id y).const_sub _)).congr_deriv (by norm_num)
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ => hd y) (fun y _ => h1 y) ((hc 2).intervalIntegrable _ _) (hg.intervalIntegrable _ _), h0]
  simp

/-- The error in the part `x ≤ X`. -/
theorem near_bound (σ : ℝ) (k : ℕ) {U X : ℝ} (hX : 0 ≤ X) (hU : 0 ≤ U) : ∃ C, 0 ≤ C ∧ ∀ (γ₁ g : ℝ → ℝ) (S : ℝ), (∀ y, HasDerivAt γ₁ (g y) y) → Continuous g → γ₁ 0 = 0 →
    (∀ y ∈ Icc 0 X, |γ₁ y| ≤ S) → ∀ u ∈ Icc 0 U, ∀ v ∈ Icc (-1 : ℝ) 1, ∀ x ∈ Icc 0 X, |∫ y in (0 : ℝ)..x, TT σ 1 0 k u v (x - y) * g y| ≤ C * S := by
  obtain ⟨D1, h1⟩ := ((isCompact_Icc (a := 0) (b := U)).prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := 0) (b := X)))).exists_bound_of_continuousOn
    (continuous_TT (σ := σ) k 1 0).continuousOn
  obtain ⟨D2, h2⟩ := ((isCompact_Icc (a := 0) (b := U)).prod ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod (isCompact_Icc (a := 0) (b := X)))).exists_bound_of_continuousOn
    (continuous_TT (σ := σ) k 2 0).continuousOn
  have m0 : ((0, 0, 0) : ℝ × ℝ × ℝ) ∈ Icc 0 U ×ˢ Icc (-1 : ℝ) 1 ×ˢ Icc 0 X := ⟨⟨le_rfl, hU⟩, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, hX⟩⟩
  have hD1 : 0 ≤ D1 := (norm_nonneg _).trans (h1 _ m0)
  have hD2 : 0 ≤ D2 := (norm_nonneg _).trans (h2 _ m0)
  refine ⟨D1 + D2 * X, by positivity, fun γ₁ g S hd hg h0 hS u hu v hv x hx => ?_⟩
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS x hx)
  rw [ibp_one hd hg h0]
  have e1 : |TT σ 1 0 k u v 0 * γ₁ x| ≤ D1 * S := by
    rw [abs_mul]; exact mul_le_mul (h1 (u, v, 0) ⟨hu, hv, le_rfl, hX⟩) (hS x hx) (abs_nonneg _) hD1
  have e2 : |∫ y in (0 : ℝ)..x, TT σ 2 0 k u v (x - y) * γ₁ y| ≤ D2 * S * |x - 0| := by
    rw [← Real.norm_eq_abs]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
    rw [uIoc_of_le hx.1] at hy
    rw [norm_mul]
    exact mul_le_mul (h2 (u, v, x - y) ⟨hu, hv, by linarith [hy.2], by linarith [hy.1, hx.2]⟩) (hS y ⟨hy.1.le, hy.2.trans hx.2⟩) (norm_nonneg _) hD2
  rw [sub_zero, abs_of_nonneg hx.1] at e2
  have e3 : D2 * S * x ≤ D2 * S * X := by have := hx.2; gcongr
  exact (abs_sub _ _).trans (by linarith)

end WaveTransform.Defect
