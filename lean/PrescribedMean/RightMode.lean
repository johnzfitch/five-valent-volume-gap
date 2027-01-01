/-
The right end, part 15: for `g = γ^{(M)}` with `γ` supported in `[c, X]`, `c > 0`, the explicit solution with base point `0` is square integrable, with a bound.
-/
import PrescribedMean.RightCut
import PrescribedMean.RightZero
import PrescribedMean.RightDecay

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The number of integrations by parts. -/
def MM (k : ℕ) : ℕ := 2 * (k + 1) + k

variable {σ : ℝ} {k : ℕ}

theorem abs_cos_neg_le (t : ℝ) : |-Real.cos t| ≤ 1 := by rw [abs_neg]; exact Real.abs_cos_le_one t

theorem uu_le (s : ℝ) : uu s ≤ 1 + xx s := by unfold xx; nlinarith [sq_nonneg (uu s - 1)]

theorem iter_zero_of {γ : ℝ → ℝ} {c X' : ℝ} (h1 : ∀ y ≤ c, γ y = 0) (h2 : ∀ y, X' ≤ y → γ y = 0) (M : ℕ) :
    (∀ y < c, iteratedDeriv M γ y = 0) ∧ ∀ y, X' < y → iteratedDeriv M γ y = 0 :=
  ⟨fun _ hy => iter_zero M (by filter_upwards [Iio_mem_nhds hy] with z hz using h1 z (le_of_lt hz)),
    fun _ hy => iter_zero M (by filter_upwards [Ioi_mem_nhds hy] with z hz using h2 z (le_of_lt hz))⟩

theorem ZZ_zero {g : ℝ → ℝ} {c : ℝ} (h : ∀ y < c, g y = 0) {p : ℝ × ℝ} (hp : xx p.1 < c) : ZZ σ k g 0 p = 0 := by
  rw [ZZ, h _ hp, intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_, intervalIntegral.integral_zero]; · ring
  rw [uIcc_of_le (xx_pos _).le] at hy
  simp only
  rw [h y (hy.2.trans_lt hp), mul_zero]

theorem ZZ_bound (hσ : |σ| = 1) {c X' X : ℝ} (hc : 0 < c) (hcX : c < X') (hX : X' < X) : ∃ C, 0 ≤ C ∧ ∀ (γ : ℝ → ℝ) (Q : ℝ), ContDiff ℝ (MM k) γ → (∀ y ≤ c, γ y = 0) → (∀ y, X' ≤ y → γ y = 0) →
    (∀ y ∈ Icc 0 X, |γ y| ≤ Q) → ∫ y in (0 : ℝ)..X, |iteratedDeriv (MM k) γ y| ≤ Q → ∀ p : ℝ × ℝ,
      |ZZ σ k (iteratedDeriv (MM k) γ) 0 p| ≤ C * (|iteratedDeriv (MM k) γ (xx p.1)| + Q / xx p.1) := by
  have hX0 : 0 < X := by linarith
  obtain ⟨D, hD, hDb⟩ := TT_bound (σ := σ) hσ (k + 1) k (B := 0) le_rfl
  obtain ⟨T, hT⟩ := ((isCompact_Icc (a := 0) (b := 1 + X)).prod ((isCompact_Icc (a := -1) (b := 1)).prod (isCompact_Icc (a := 0) (b := X)))).exists_bound_of_continuousOn
    (continuous_TT (σ := σ) k 1 0).continuousOn
  have hT0 : 0 ≤ T := (norm_nonneg _).trans (hT (0, 0, 0) ⟨⟨le_rfl, by linarith⟩, ⟨by norm_num, by norm_num⟩, ⟨le_rfl, hX0.le⟩⟩)
  set A := D * 2 ^ k * (1 + X) ^ (k + 1) * X with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨(1 + X) ^ k + T * X + A, by positivity, fun γ Q hγ h1 h2 h3 h4 p => ?_⟩
  obtain ⟨z1, z2⟩ := iter_zero_of h1 h2 (MM k)
  set g := iteratedDeriv (MM k) γ with hg
  have hgc : Continuous g := hγ.continuous_iteratedDeriv _ le_rfl
  have hQ : 0 ≤ Q := (abs_nonneg _).trans (h3 0 ⟨le_rfl, hX0.le⟩)
  set x := xx p.1 with hx
  have hx0 : 0 < x := xx_pos _
  set u := uu p.1 with hu
  have hu0 : 0 < u := uu_pos _
  have hux : u ≤ 1 + x := uu_le _
  set v := -Real.cos p.2 with hv
  have hv1 : |v| ≤ 1 := abs_cos_neg_le _
  have hQx : 0 ≤ Q / x := by positivity
  have hZ : ZZ σ k g 0 p = (-σ * u / 2) ^ k * g x - ∫ y in (0 : ℝ)..x, TT σ 1 0 k u v (x - y) * g y := rfl
  have hpre : |(-σ * u / 2) ^ k| ≤ u ^ k := by
    rw [abs_pow, abs_div, abs_mul, abs_neg, hσ, one_mul, abs_two, abs_of_pos hu0]; gcongr; linarith
  rw [hZ]
  by_cases hxX : x ≤ X
  · have b1 : |∫ y in (0 : ℝ)..x, TT σ 1 0 k u v (x - y) * g y| ≤ T * Q := by
      calc _ ≤ ∫ y in (0 : ℝ)..x, |TT σ 1 0 k u v (x - y) * g y| := intervalIntegral.abs_integral_le_integral_abs hx0.le
        _ ≤ ∫ y in (0 : ℝ)..x, T * |g y| := by
            refine intervalIntegral.integral_mono_on hx0.le ((((continuous_TT k 1 0).comp (by fun_prop : Continuous fun y : ℝ => (u, v, x - y))).mul hgc).abs.intervalIntegrable _ _)
              ((hgc.abs.const_mul T).intervalIntegrable _ _) fun y hy => ?_
            rw [abs_mul]
            gcongr
            exact hT (u, v, x - y) ⟨⟨hu0.le, by linarith⟩, abs_le.1 hv1, ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
        _ ≤ T * ∫ y in (0 : ℝ)..X, |g y| := by
            rw [intervalIntegral.integral_const_mul]; gcongr
            exact intervalIntegral.integral_mono_interval le_rfl hx0.le hxX (Eventually.of_forall fun _ => abs_nonneg _) (hgc.abs.intervalIntegrable _ _)
        _ ≤ T * Q := by gcongr
    have b2 : T * Q ≤ T * X * (Q / x) := by
      rw [mul_div_assoc', le_div_iff₀ hx0]
      calc T * Q * x ≤ T * Q * X := by gcongr
        _ = _ := by ring
    have b3 : |(-σ * u / 2) ^ k| ≤ (1 + X) ^ k := hpre.trans (by gcongr; linarith)
    calc _ ≤ |(-σ * u / 2) ^ k * g x| + |∫ y in (0 : ℝ)..x, TT σ 1 0 k u v (x - y) * g y| := abs_sub _ _
      _ ≤ (1 + X) ^ k * |g x| + T * X * (Q / x) := by rw [abs_mul]; gcongr; exact b1.trans b2
      _ ≤ ((1 + X) ^ k + T * X + A) * |g x| + ((1 + X) ^ k + T * X + A) * (Q / x) := by
          have : 0 ≤ T * X := by positivity
          have : 0 ≤ (1 + X) ^ k := by positivity
          gcongr <;> linarith
      _ = _ := by ring
  · have hxX' := not_le.1 hxX
    rw [z2 x (hX.trans hxX'), mul_zero, zero_sub, abs_neg, abs_zero, zero_add,
      ibp (by filter_upwards [Iio_mem_nhds hc] with y hy using h1 y (le_of_lt hy)) (by filter_upwards [Ioi_mem_nhds (hX.trans hxX')] with y hy using h2 y (le_of_lt hy)) k u v x (MM k) 1 hγ]
    have hc1 : Continuous fun y => TT σ (1 + (MM k : ℕ)) 0 k u v (x - y) * γ y := ((continuous_TT k _ 0).comp (by fun_prop : Continuous fun y : ℝ => (u, v, x - y))).mul hγ.continuous
    have e1 : ∫ y in X..x, TT σ (1 + (MM k : ℕ)) 0 k u v (x - y) * γ y = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le hxX'.le] at hy
      simp only
      rw [h2 y (hX.le.trans hy.1), mul_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc1.intervalIntegrable 0 X) (hc1.intervalIntegrable X x), e1, add_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have b4 : ∀ y ∈ uIoc 0 X, ‖TT σ (1 + (MM k : ℕ)) 0 k u v (x - y) * γ y‖ ≤ D * 2 ^ k * (1 + X) ^ (k + 1) / (1 + x) * Q := by
      intro y hy
      rw [uIoc_of_le hX0.le] at hy
      have hξ : 0 ≤ x - y := by linarith [hy.2]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      refine mul_le_mul ((hDb _ u v (x - y) (by simp only [MM]; push_cast; linarith) hu0.le hv1 (by linarith)).trans ?_) (h3 y ⟨hy.1.le, hy.2⟩) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg hξ, div_le_div_iff₀ (by positivity) (by positivity)]
      have c1 : 1 + x ≤ (1 + X) * (1 + (x - y)) := by nlinarith [mul_nonneg hX0.le hξ, hy.2]
      have c2 : 1 + u ≤ 2 * (1 + x) := by linarith
      calc D * (1 + u) ^ k * (1 + x) ≤ D * (2 * (1 + x)) ^ k * (1 + x) := by gcongr
        _ = D * 2 ^ k * (1 + x) ^ (k + 1) := by rw [mul_pow]; ring
        _ ≤ D * 2 ^ k * ((1 + X) * (1 + (x - y))) ^ (k + 1) := by gcongr
        _ = _ := by rw [mul_pow]; ring
    refine (intervalIntegral.norm_integral_le_of_norm_le_const b4).trans ?_
    rw [sub_zero, abs_of_pos hX0]
    calc _ = A * (Q / (1 + x)) := by rw [hA]; ring
      _ ≤ A * (Q / x) := by gcongr; linarith
      _ ≤ _ := by gcongr; linarith [show 0 ≤ (1 + X) ^ k + T * X by positivity]

theorem xx_eq (s : ℝ) : xx s = Real.exp (-2 * s) / 8 := by
  rw [xx, uu, div_pow, ← Real.exp_nat_mul]; push_cast; rw [show 2 * -s = -2 * s by ring]; ring

theorem xx_anti {s s' : ℝ} (h : s ≤ s') : xx s' ≤ xx s := by
  rw [xx_eq, xx_eq]; have := Real.exp_le_exp.2 (show -2 * s' ≤ -2 * s by linarith); linarith

theorem xx_strict {s s' : ℝ} (h : s < s') : xx s' < xx s := by
  rw [xx_eq, xx_eq]; have := Real.exp_lt_exp.2 (show -2 * s' < -2 * s by linarith); linarith

theorem le_of_xx {s s' : ℝ} (h : xx s' ≤ xx s) : s ≤ s' := by by_contra h'; exact absurd h (not_le.2 (xx_strict (not_le.1 h')))

/-- Every positive number is a value of `x`. -/
theorem exists_xx {c : ℝ} (hc : 0 < c) : ∃ b, xx b = c := by
  refine ⟨-(Real.log (8 * c) / 2), ?_⟩
  rw [xx_eq, show -2 * -(Real.log (8 * c) / 2) = Real.log (8 * c) by ring, Real.exp_log (by positivity)]; ring

/-- The majorant in `s`. -/
theorem memLp_major (b : ℝ) : MemLp ((Iic b).indicator fun s => (xx s)⁻¹) 2 volume := by
  refine (memLp_indicator_iff_restrict measurableSet_Iic.nullMeasurableSet).2 ?_
  have hc : Continuous fun s => (xx s)⁻¹ := continuous_xx.inv₀ fun s => (xx_pos s).ne'
  refine (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).2 ?_
  have : IntegrableOn (fun s : ℝ => 64 * Real.exp (4 * s)) (Iic b) := (integrableOn_exp_mul_Iic (by norm_num) _).const_mul _
  refine this.congr (Eventually.of_forall fun s => ?_)
  simp only
  rw [xx_eq, inv_div, div_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-2 * s) = -(4 * s) by push_cast; ring, Real.exp_neg]
  field_simp; norm_num

/-- Square integrability. -/
theorem ZZ_memLp (hσ : |σ| = 1) {c X' : ℝ} (hc : 0 < c) {γ : ℝ → ℝ} (hγ : ContDiff ℝ (MM k) γ) (h1 : ∀ y ≤ c, γ y = 0) (h2 : ∀ y, X' ≤ y → γ y = 0) :
    MemLp (ZZ σ k (iteratedDeriv (MM k) γ) 0) 2 μc := by
  set X'' := max X' (c + 1)
  have h2' : ∀ y, X'' ≤ y → γ y = 0 := fun y hy => h2 y ((le_max_left _ _).trans hy)
  obtain ⟨C, hC, hb⟩ := ZZ_bound (k := k) hσ hc (show c < X'' from lt_max_of_lt_right (by linarith)) (show X'' < X'' + 1 by linarith)
  obtain ⟨Q1, hQ1⟩ := (isCompact_Icc (a := 0) (b := X'' + 1)).exists_bound_of_continuousOn hγ.continuous.continuousOn
  set g := iteratedDeriv (MM k) γ
  have hgc : Continuous g := hγ.continuous_iteratedDeriv _ le_rfl
  obtain ⟨z1, z2⟩ := iter_zero_of h1 h2' (MM k)
  have hb' := hb γ (max Q1 (∫ y in (0 : ℝ)..(X'' + 1), |g y|)) hγ h1 h2' (fun y hy => (hQ1 y hy).trans (le_max_left _ _)) (le_max_right _ _)
  set Q := max Q1 (∫ y in (0 : ℝ)..(X'' + 1), |g y|)
  have hQ : 0 ≤ Q := le_max_of_le_left ((norm_nonneg _).trans (hQ1 0 ⟨le_rfl, by have := le_max_right X' (c + 1); linarith⟩))
  obtain ⟨b, hbc⟩ := exists_xx hc
  obtain ⟨a, haX⟩ := exists_xx (show 0 < X'' + 1 by have := le_max_right X' (c + 1); linarith)
  have hg2 : MemLp (fun s => g (xx s)) 2 volume := by
    refine (hgc.comp continuous_xx).memLp_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := a) (b := b)) fun s hs => ?_)
    by_cases h : a ≤ s
    · exact z1 _ (hbc ▸ xx_strict (not_le.1 fun h' => hs ⟨h, h'⟩))
    · exact z2 _ (lt_trans (by linarith) (haX ▸ xx_strict (not_le.1 h)))
  have hmaj := ((memLp_fst hg2).norm.add ((memLp_fst (memLp_major b)).const_mul Q)).const_mul C
  refine hmaj.mono (continuous_ZZ hgc).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  refine le_trans ?_ (le_abs_self _)
  by_cases h : p.1 ≤ b
  · simp only [Pi.add_apply]
    rw [indicator_of_mem (show p.1 ∈ Iic b from h)]
    exact hb' p
  · rw [ZZ_zero z1 (hbc ▸ xx_strict (not_le.1 h)), norm_zero]
    simp only [Pi.add_apply]
    rw [indicator_of_notMem (show p.1 ∉ Iic b from h)]
    positivity

end PrescribedMean.Right
