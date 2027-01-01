/-
Theorem 8.1, right end, part 3: for a continuous function that vanishes for large `s` there is a source with exactly this mean (the Neumann series of the Volterra equation).
-/
import WaveTransform.RemainLow

namespace WaveTransform.RVolt

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right

variable {σ : ℝ} {k : ℕ}

theorem exists_src (hσ : |σ| = 1) (k : ℕ) {τ : ℝ → ℝ} (hτ : Continuous τ) {S : ℝ} (h0 : ∀ s, S ≤ s → τ s = 0) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ y ≤ xx S, g y = 0) ∧ ∀ s, mn σ k g 0 (xx s) = τ s := by
  set c := xx S with hc
  have hc0 : 0 < c := xx_pos S
  let φ : ℝ → ℝ := fun x => (co σ k (max x c))⁻¹ * τ (-(Real.log (8 * max x c)) / 2)
  have hφ : Continuous φ := by
    have h1 := continuous_wt (k := k) hσ hc0
    have h2 : Continuous fun x : ℝ => Real.log (8 * max x c) := Continuous.log (by fun_prop) fun x => by have := lt_max_of_lt_right (b := x) hc0; positivity
    exact h1.mul (hτ.comp (by fun_prop))
  have hlog : ∀ s, -(Real.log (8 * xx s)) / 2 = s := fun s => by rw [xx_eq, mul_div_cancel₀ _ (by norm_num : (8 : ℝ) ≠ 0), Real.log_exp]; ring
  have φ0 : ∀ x ≤ c, φ x = 0 := fun x hx => by simp only [φ]; rw [max_eq_right hx, hc, hlog, h0 S le_rfl, mul_zero]
  let a : ℕ → ℝ → ℝ := fun n => (stp σ k c 0)^[n] φ
  have ac : ∀ n, Continuous (a n) := continuous_stpn hσ hc0 hφ
  have a0 : ∀ n, ∀ x ≤ c, a n x = 0 := fun n => stpn_zero ordConnected_Iic (show (0 : ℝ) ∈ Iic c from hc0.le) φ0 n
  -- the bounds on a compact interval
  have bd : ∀ X, 0 ≤ X → ∃ b : ℕ → ℝ, Summable b ∧ ∀ n, ∀ x ∈ Icc (-X) X, |a n x| ≤ b n := fun X hX => by
    have hpc : Continuous fun p : ℝ × ℝ => (co σ k (max p.1 c))⁻¹ * pp σ k √(2 * p.1) (p.1 - p.2) :=
      ((continuous_wt (k := k) hσ hc0).comp continuous_fst).mul ((continuous_pp σ k).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (√(2 * p.1), p.1 - p.2)))
    obtain ⟨Q, hQ⟩ := ((isCompact_Icc (a := -X) (b := X)).prod (isCompact_Icc (a := -X) (b := X))).exists_bound_of_continuousOn hpc.continuousOn
    obtain ⟨R, hR⟩ := (isCompact_Icc (a := -X) (b := X)).exists_bound_of_continuousOn hφ.continuousOn
    refine ⟨fun n => |R| * ((|Q| * X) ^ n / n.factorial), (Real.summable_pow_div_factorial _).mul_left _, fun n x hx => ?_⟩
    refine (stpn_le (k := k) (c := c) (e := 0) (I := Icc (-X) X) ordConnected_Icc ⟨by linarith, hX⟩ (abs_nonneg Q) (abs_nonneg R)
      (fun x hx y hy => (hQ (x, y) ⟨hx, hy⟩).trans (le_abs_self _)) (fun x hx => (hR x hx).trans (le_abs_self _)) n x hx).trans ?_
    have : |x - 0| ≤ X := by rw [sub_zero]; exact abs_le.2 hx
    change _ ≤ |R| * ((|Q| * X) ^ n / n.factorial)
    gcongr
  let g : ℝ → ℝ := fun x => ∑' n, a n x
  have gc : Continuous g := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨b, hb, hb'⟩ := bd (|x| + 1) (by positivity)
    refine (continuousOn_tsum (s := Icc (-(|x| + 1)) (|x| + 1)) (fun n => (ac n).continuousOn) hb fun n y hy => hb' n y hy).continuousAt (Icc_mem_nhds ?_ ?_)
    · linarith [neg_abs_le x]
    · linarith [le_abs_self x]
  refine ⟨g, gc, fun y hy => by simp only [g, a0 _ y hy, tsum_zero], fun s => ?_⟩
  by_cases hs : S ≤ s
  · have hx := xx_anti hs
    rw [h0 s hs, mn, show g (xx s) = 0 by simp only [g, a0 _ _ hx, tsum_zero], intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_]
    · simp
    · rw [uIcc_of_le (xx_pos s).le] at hy
      simp only [g, a0 _ _ (hy.2.trans hx), tsum_zero, mul_zero]
  have hx : c ≤ xx s := xx_anti (not_le.1 hs).le
  set x := xx s
  have hx0 : 0 ≤ x := (xx_pos s).le
  obtain ⟨b, hb, hb'⟩ := bd x hx0
  have hsum : ∀ y ∈ Icc (-x) x, Tendsto (fun n => neu σ k c 0 φ n y) atTop (𝓝 (g y)) := fun y hy =>
    (Summable.of_norm_bounded hb fun n => hb' n y hy).hasSum.tendsto_sum_nat
  have hbn : ∀ n, ∀ y ∈ Icc (-x) x, |neu σ k c 0 φ n y| ≤ ∑' n, b n := fun n y hy =>
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hb' i y hy).trans (hb.sum_le_tsum _ fun i _ => (abs_nonneg _).trans (hb' i y hy)))
  have hq : Continuous fun y => pp σ k √(2 * x) (x - y) := (continuous_pp σ k).comp (by fun_prop : Continuous fun y : ℝ => (√(2 * x), x - y))
  have l1 : Tendsto (fun n => mn σ k (neu σ k c 0 φ n) 0 x) atTop (𝓝 (mn σ k g 0 x)) := by
    refine ((hsum x ⟨by linarith, le_rfl⟩).const_mul _).sub ?_
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun y => |pp σ k √(2 * x) (x - y)| * ∑' n, b n) (Eventually.of_forall fun n => (hq.mul (continuous_neu hσ hc0 hφ n)).aestronglyMeasurable)
      (Eventually.of_forall fun n => ae_of_all _ fun y hy => ?_) ((hq.abs.mul_const _).intervalIntegrable _ _) (ae_of_all _ fun y hy => ?_)
    · rw [uIoc_of_le hx0] at hy
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_left (hbn n y ⟨by linarith [hy.1], hy.2⟩) (abs_nonneg _)
    · rw [uIoc_of_le hx0] at hy
      exact (hsum y ⟨by linarith [hy.1], hy.2⟩).const_mul _
  have l2 : Tendsto (fun n => a n x) atTop (𝓝 0) := squeeze_zero_norm (fun n => hb' n x ⟨by linarith, le_rfl⟩) hb.tendsto_atTop_zero
  have l3 := (l2.const_mul (co σ k x)).const_sub (co σ k x * φ x)
  have l4 : (fun n => mn σ k (neu σ k c 0 φ n) 0 x) = fun n => co σ k x * φ x - co σ k x * a n x := funext fun n => mn_neu hσ hc0 hφ n hx
  rw [l4] at l1
  rw [tendsto_nhds_unique l1 l3, mul_zero, sub_zero]
  have hne := co_ne (k := k) hσ hc0 x
  simp only [φ]
  rw [max_eq_left hx] at hne ⊢
  rw [hlog, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

end WaveTransform.RVolt
