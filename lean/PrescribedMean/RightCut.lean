/-
The right end, part 13: iterated primitives, their cut-offs, and integration by parts against the kernels.
-/
import PrescribedMean.RightKer

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The primitive with base point `e`. -/
noncomputable def pr (e : ℝ) (G : ℝ → ℝ) (y : ℝ) : ℝ := ∫ x in e..y, G x

variable {e : ℝ} {G : ℝ → ℝ}

theorem pr_deriv (hG : Continuous G) (y : ℝ) : HasDerivAt (pr e G) (G y) y :=
  intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _) (hG.stronglyMeasurableAtFilter _ _) hG.continuousAt

theorem continuous_pr (hG : Continuous G) : Continuous (pr e G) := continuous_iff_continuousAt.2 fun y => (pr_deriv hG y).continuousAt

theorem continuous_prM (hG : Continuous G) (M : ℕ) : Continuous ((pr e)^[M] G) := by
  induction M with
  | zero => exact hG
  | succ M ih => rw [Function.iterate_succ_apply']; exact continuous_pr ih

theorem contDiff_prM (hG : Continuous G) (M : ℕ) : ContDiff ℝ M ((pr e)^[M] G) := by
  induction M with
  | zero => exact contDiff_zero.2 hG
  | succ M ih =>
    rw [Function.iterate_succ_apply', show ((M + 1 : ℕ) : WithTop ℕ∞) = (M : WithTop ℕ∞) + 1 by push_cast; rfl, contDiff_succ_iff_deriv]
    have hd : deriv (pr e ((pr e)^[M] G)) = (pr e)^[M] G := funext fun y => (pr_deriv (continuous_prM hG M) y).deriv
    exact ⟨fun y => (pr_deriv (continuous_prM hG M) y).differentiableAt, fun h => by simp at h, by rw [hd]; exact ih⟩

/-- The primitives vanish on the side of `e` where `G` vanishes. -/
theorem prM_zero {I : Set ℝ} (hI : OrdConnected I) (he : e ∈ I) (hG : ∀ y ∈ I, G y = 0) (M : ℕ) : ∀ y ∈ I, (pr e)^[M] G y = 0 := by
  induction M with
  | zero => exact hG
  | succ M ih =>
    intro y hy
    rw [Function.iterate_succ_apply', pr, intervalIntegral.integral_congr (g := fun _ => 0) fun x hx => ih x (hI.uIcc_subset he hy hx), intervalIntegral.integral_zero]

/-- The cut-off of the primitive of order `M`: its derivative of order `M` differs from `χ G` by a bounded function. -/
theorem cut_bound {X : ℝ} (hX : 0 ≤ X) (M : ℕ) : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → ∃ C, 0 ≤ C ∧ ∀ G : ℝ → ℝ, Continuous G →
    ∀ y ∈ Icc 0 X, |iteratedDeriv M (fun y => χ y * (pr 0)^[M] G y) y - χ y * G y| ≤ C * ∫ x in (0 : ℝ)..X, |G x| := by
  induction M with
  | zero => exact fun χ _ => ⟨0, le_rfl, fun G _ y _ => by simp⟩
  | succ M ih =>
    intro χ hχ
    have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
    obtain ⟨C1, hC1, h1⟩ := ih χ hχ
    obtain ⟨C2, hC2, h2⟩ := ih (deriv χ) hχ'
    obtain ⟨m, hm⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn hχ'.continuous.continuousOn
    have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm 0 ⟨le_rfl, hX⟩)
    refine ⟨C2 * X + m + C1, by positivity, fun G hG y hy => ?_⟩
    set N := ∫ x in (0 : ℝ)..X, |G x|
    have hN : 0 ≤ N := intervalIntegral.integral_nonneg hX fun _ _ => abs_nonneg _
    have hp : ∀ y ∈ Icc 0 X, |pr 0 G y| ≤ N := fun y hy =>
      (intervalIntegral.abs_integral_le_integral_abs hy.1).trans (intervalIntegral.integral_mono_interval le_rfl hy.1 hy.2 (Eventually.of_forall fun _ => abs_nonneg _)
        (hG.abs.intervalIntegrable _ _))
    have hp2 : ∫ x in (0 : ℝ)..X, |pr 0 G x| ≤ X * N := by
      calc _ ≤ ∫ x in (0 : ℝ)..X, N := intervalIntegral.integral_mono_on hX ((continuous_pr hG).abs.intervalIntegrable _ _) intervalIntegrable_const hp
        _ = X * N := by simp
    have hd : deriv (fun y => χ y * (pr 0)^[M + 1] G y) = (fun y => deriv χ y * (pr 0)^[M] (pr 0 G) y) + fun y => χ y * (pr 0)^[M] G y := by
      funext y
      have a1 := (hχ.differentiable (by simp) y).hasDerivAt
      have a2 : HasDerivAt ((pr 0)^[M + 1] G) ((pr 0)^[M] G y) y := by rw [Function.iterate_succ_apply']; exact pr_deriv (continuous_prM hG M) y
      exact (a1.mul a2).deriv
    have c1 : ContDiff ℝ M fun y => deriv χ y * (pr 0)^[M] (pr 0 G) y := (hχ'.of_le (by exact_mod_cast le_top)).mul (contDiff_prM (continuous_pr hG) M)
    have c2 : ContDiff ℝ M fun y => χ y * (pr 0)^[M] G y := (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hG M)
    rw [iteratedDeriv_succ', hd, iteratedDeriv_add c1.contDiffAt c2.contDiffAt]
    have b1 := h1 G hG y hy
    have b2 := h2 (pr 0 G) (continuous_pr hG) y hy
    have b3 : |deriv χ y * pr 0 G y| ≤ m * N := by rw [abs_mul]; exact mul_le_mul (hm y hy) (hp y hy) (abs_nonneg _) hm0
    have b4 : C2 * ∫ x in (0 : ℝ)..X, |pr 0 G x| ≤ C2 * (X * N) := by gcongr
    calc _ = |(iteratedDeriv M (fun y => deriv χ y * (pr 0)^[M] (pr 0 G) y) y - deriv χ y * pr 0 G y) + deriv χ y * pr 0 G y +
          (iteratedDeriv M (fun y => χ y * (pr 0)^[M] G y) y - χ y * G y)| := by congr 1; ring
      _ ≤ _ := (abs_add_three _ _ _).trans (by linarith)

/-- The derivative of order `M` where the cut-off is `1`. -/
theorem iter_eq (hG : Continuous G) (M : ℕ) {χ : ℝ → ℝ} {y : ℝ} (h : ∀ᶠ y in 𝓝 y, χ y = 1) : iteratedDeriv M (fun y => χ y * (pr e)^[M] G y) y = G y := by
  have h1 : (fun y => χ y * (pr e)^[M] G y) =ᶠ[𝓝 y] (pr e)^[M] G := by filter_upwards [h] with y hy; rw [hy, one_mul]
  rw [h1.iteratedDeriv_eq]
  clear h1 h
  induction M generalizing y with
  | zero => simp
  | succ M ih =>
    rw [iteratedDeriv_succ', show deriv ((pr e)^[M + 1] G) = (pr e)^[M] G from funext fun y => by rw [Function.iterate_succ_apply']; exact (pr_deriv (continuous_prM hG M) y).deriv]
    exact ih

theorem iter_zero {γ : ℝ → ℝ} (M : ℕ) {y : ℝ} (h : ∀ᶠ y in 𝓝 y, γ y = 0) : iteratedDeriv M γ y = 0 := by
  have h1 : γ =ᶠ[𝓝 y] fun _ => 0 := h
  rw [h1.iteratedDeriv_eq, iteratedDeriv_const]; simp

/-- Integration by parts, `M` times. -/
theorem ibp {σ : ℝ} {γ : ℝ → ℝ} {a b : ℝ} (ha : ∀ᶠ y in 𝓝 a, γ y = 0) (hb : ∀ᶠ y in 𝓝 b, γ y = 0) (k : ℕ) (u v x : ℝ) (M : ℕ) : ∀ ν : ℤ, ContDiff ℝ M γ →
    ∫ y in a..b, TT σ ν 0 k u v (x - y) * iteratedDeriv M γ y = (-1) ^ M * ∫ y in a..b, TT σ (ν + M) 0 k u v (x - y) * γ y := by
  induction M with
  | zero => intro ν _; simp
  | succ M ih =>
    intro ν hγ
    have hc : ∀ ν : ℤ, Continuous fun y => TT σ ν 0 k u v (x - y) := fun ν => (continuous_TT k ν 0).comp (by fun_prop : Continuous fun y : ℝ => (u, v, x - y))
    have h1 : ∀ y, HasDerivAt (fun y => TT σ ν 0 k u v (x - y)) (TT σ (ν + 1) 0 k u v (x - y)) y := fun y => by
      have := (TT_xi (σ := σ) k ν 0 u v (x - y)).comp y ((hasDerivAt_id y).const_sub x)
      exact this.congr_deriv (by ring)
    have hγ' : ContDiff ℝ M γ := hγ.of_le (by exact_mod_cast Nat.le_succ M)
    have h2 : ∀ y, HasDerivAt (iteratedDeriv M γ) (iteratedDeriv (M + 1) γ y) y := fun y => by
      rw [iteratedDeriv_succ]
      exact (hγ.differentiable_iteratedDeriv M (by exact_mod_cast Nat.lt_succ_self M) y).hasDerivAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ => h1 y) (fun y _ => h2 y) ((hc _).intervalIntegrable _ _)
      ((hγ.continuous_iteratedDeriv (M + 1) le_rfl).intervalIntegrable _ _), iter_zero M ha, iter_zero M hb, ih (ν + 1) hγ', pow_succ]
    push_cast
    rw [show ν + 1 + (M : ℤ) = ν + (M + 1) by ring]
    ring

end PrescribedMean.Right
