/-
For Theorem 3.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the difference quotients of the means over a period, in the length and in the
energy, and the coefficients of a pair of solutions.
-/
import HearingSpins.PeriodMean
import HearingSpins.PeriodCont

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

/-- The displacement, kept between `-1/2` and `1/2`. -/
noncomputable def cut (δ : ℝ) : ℝ := max (-(1 / 2)) (min (1 / 2) δ)

theorem cut_eq {δ : ℝ} (h : |δ| ≤ 1 / 2) : cut δ = δ := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [cut, min_eq_right h2, max_eq_right h1]

theorem cut_abs (δ : ℝ) : |cut δ| ≤ 1 / 2 := abs_le.2 ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem cut_cont : Continuous cut := by unfold cut; fun_prop

/-- The point on the line `Re w = 2`, displaced by `s δ`. -/
theorem slide_mem (t δ s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ((2 : ℝ) : ℂ) + t * I - s * cut δ ∈ RH := by
  have h1 := abs_le.1 (cut_abs δ)
  show 0 < (((2 : ℝ) : ℂ) + t * I - s * cut δ).re
  have h2 : |s * cut δ| ≤ 1 / 2 := by
    rw [abs_mul, abs_of_nonneg hs.1]
    calc s * |cut δ| ≤ 1 * (1 / 2) := mul_le_mul hs.2 (cut_abs δ) (abs_nonneg _) zero_le_one
      _ = 1 / 2 := by ring
  have h3 := (abs_le.1 h2).2
  simp; linarith

/-- The mean of a displaced family of functions minus the mean of the family, divided by the displacement, is a continuous function. -/
theorem slide_limit {P : Type*} [TopologicalSpace P] {y : P → ℂ → ℂ} (hy : Cont y) (hd : ∀ p, DifferentiableOn ℂ (y p) RH) {g : ℂ → ℂ} (hg : ContinuousOn g RH) :
    ∃ J : P × ℝ → ℂ, Continuous J ∧ (∀ p, J (p, 0) = avg (fun w => deriv (y p) w * g w) 2) ∧
      ∀ (p : P) (δ : ℝ), |δ| ≤ 1 / 2 → avg (fun w => y p (w - δ) * g w) 2 - avg (fun w => y p w * g w) 2 = -δ * J (p, δ) := by
  -- the variable of the inner integral, kept in `[0, 1]`
  let c : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hc : Continuous c := by fun_prop
  have hc1 : ∀ s, c s ∈ Icc (0 : ℝ) 1 := fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hc2 : ∀ s ∈ Icc (0 : ℝ) 1, c s = s := fun s hs => by simp only [c]; rw [min_eq_right hs.2, max_eq_right hs.1]
  have h2 : ∀ t : ℝ, ((2 : ℝ) : ℂ) + t * I ∈ RH := fun t => show 0 < (((2 : ℝ) : ℂ) + t * I).re by simp
  let D : (P × ℝ) × ℝ → ℝ → ℂ := fun q s => deriv (y q.1.1) (((2 : ℝ) : ℂ) + q.2 * I - c s * cut q.1.2)
  have hD : Continuous (Function.uncurry D) := by
    have : Continuous fun r : ((P × ℝ) × ℝ) × ℝ => (r.1.1.1, ((2 : ℝ) : ℂ) + r.1.2 * I - c r.2 * cut r.1.1.2) := by
      have := cut_cont
      fun_prop
    exact hy.2.comp_continuous this fun r => ⟨mem_univ _, slide_mem _ _ _ (hc1 _)⟩
  have hin : Continuous fun q : (P × ℝ) × ℝ => ∫ s in (0 : ℝ)..1, D q s := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hD 0 1
  have hgl : Continuous fun t : ℝ => g (((2 : ℝ) : ℂ) + t * I) := hg.comp_continuous (by fun_prop) h2
  refine ⟨fun q => ∫ t in (0 : ℝ)..2 * Real.pi, (∫ s in (0 : ℝ)..1, D (q, t) s) * g (((2 : ℝ) : ℂ) + t * I), ?_, fun p => ?_, fun p δ hδ => ?_⟩
  · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (q : P × ℝ) (t : ℝ) => (∫ s in (0 : ℝ)..1, D (q, t) s) * g (((2 : ℝ) : ℂ) + t * I)) ?_ 0 _
    exact hin.mul (hgl.comp continuous_snd)
  · unfold avg
    refine intervalIntegral.integral_congr fun t _ => ?_
    simp only [D, cut_eq (show |(0 : ℝ)| ≤ 1 / 2 by norm_num), ofReal_zero, mul_zero, sub_zero, intervalIntegral.integral_const, one_smul]
  · have key : ∀ t : ℝ, y p (((2 : ℝ) : ℂ) + t * I - δ) - y p (((2 : ℝ) : ℂ) + t * I) = -δ * ∫ s in (0 : ℝ)..1, D ((p, δ), t) s := fun t => by
      have h3 : ∀ s ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => y p (((2 : ℝ) : ℂ) + t * I - s * δ)) (-δ * D ((p, δ), t) s) s := fun s hs => by
        rw [uIcc_of_le zero_le_one] at hs
        have h4 := slide_mem t δ s hs
        rw [cut_eq hδ] at h4
        have h5 : HasDerivAt (fun s : ℝ => ((2 : ℝ) : ℂ) + t * I - s * δ) (-δ : ℂ) s := by
          simpa using ((ofRealCLM.hasDerivAt (x := s)).mul_const (δ : ℂ)).const_sub (((2 : ℝ) : ℂ) + t * I)
        have h6 := (hd1 (hd p) h4).comp s h5
        simp only [D, hc2 s hs, cut_eq hδ]
        exact h6.congr_deriv (mul_comm _ _)
      have hDs : Continuous fun s => D ((p, δ), t) s := hD.comp (f := fun s : ℝ => (((p, δ), t), s)) (by fun_prop)
      have h7 := intervalIntegral.integral_eq_sub_of_hasDerivAt h3 ((continuous_const.mul hDs).intervalIntegrable _ _)
      rw [intervalIntegral.integral_const_mul] at h7
      rw [h7]; simp
    have hy1 : Continuous fun t : ℝ => y p (((2 : ℝ) : ℂ) + t * I) := (hd p).continuousOn.comp_continuous (by fun_prop) h2
    have hy2 : Continuous fun t : ℝ => y p (((2 : ℝ) : ℂ) + t * I - δ) := (hd p).continuousOn.comp_continuous (by fun_prop) fun t => by
      have := slide_mem t δ 1 ⟨zero_le_one, le_rfl⟩
      rwa [cut_eq hδ, ofReal_one, one_mul] at this
    unfold avg
    beta_reduce
    refine (intervalIntegral.integral_sub (Continuous.intervalIntegrable (hy2.fun_mul hgl) _ _) (Continuous.intervalIntegrable (hy1.fun_mul hgl) _ _)).symm.trans ?_
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    beta_reduce
    rw [← sub_mul, key t]; ring

/-- The mean of a product with a continuous family is continuous. -/
theorem avg_cont {P : Type*} [TopologicalSpace P] {y : P → ℂ → ℂ} (hy : Cont y) {g : ℂ → ℂ} (hg : ContinuousOn g RH) : Continuous fun p => avg (fun w => y p w * g w) 2 := by
  have h2 : ∀ t : ℝ, ((2 : ℝ) : ℂ) + t * I ∈ RH := fun t => show 0 < (((2 : ℝ) : ℂ) + t * I).re by simp
  have hgl : Continuous fun t : ℝ => g (((2 : ℝ) : ℂ) + t * I) := hg.comp_continuous (by fun_prop) h2
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (p : P) (t : ℝ) => y p (((2 : ℝ) : ℂ) + t * I) * g (((2 : ℝ) : ℂ) + t * I)) ?_ 0 _
  exact (hy.1.comp_continuous (f := fun r : P × ℝ => (r.1, ((2 : ℝ) : ℂ) + r.2 * I)) (by fun_prop) fun r => ⟨mem_univ _, h2 _⟩).mul (hgl.comp continuous_snd)

/-! ### The coefficients of two solutions with inverse multipliers -/

variable {n lam ρ : ℝ} {m : ℕ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

theorem SingularAt.eqOn {b : ℂ} (hf : SingularAt m f b) (h : EqOn g f RH) : SingularAt m g b :=
  Tendsto.congr' (by filter_upwards [self_mem_nhdsWithin] with x hx; rw [h (real_mem hx)]) hf

/-- Two solutions with the multipliers `μ, 1/μ` off the unit circle extend to a pair on the larger region, with coefficients that are not zero. -/
theorem full_pair (hρ : 0 < ρ) (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) (hf : IsSol m n lam ρ E f) (hg : IsSol m n lam ρ E g) (mf : HasMultiplier μ f)
    (mg : HasMultiplier μ' g) (hf0 : ∃ w ∈ RH, f w ≠ 0) (hg0 : ∃ w ∈ RH, g w ≠ 0) :
    ∃ (F G : ℂ → ℂ) (b b' B B' : ℂ), EqOn F f RH ∧ EqOn G g RH ∧ LinearTest.Pair m n lam ρ E μ μ' F G ∧ b ≠ 0 ∧ b' ≠ 0 ∧ B ≠ 0 ∧ B' ≠ 0 ∧
      SingularAt m F b ∧ SingularAt m G b' ∧ GrowsLike lam ρ F B ∧ GrowsLike lam ρ G B' := by
  have hq := LinearTest.differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)
  obtain ⟨F, sF, eF, -⟩ := LinearTest.exists_extension hq (f := f) hf
  obtain ⟨G, sG, eG, -⟩ := LinearTest.exists_extension hq (f := g) hg
  have hper : ∀ w ∈ RH, w + 2 * Real.pi * I ∈ RH := fun w hw => per_mem hw
  have mF : ∀ w ∈ RH, F (w + 2 * Real.pi * I) = μ * F w := fun w hw => by rw [eF (hper w hw), eF hw]; exact mf w hw
  have mG : ∀ w ∈ RH, G (w + 2 * Real.pi * I) = μ' * G w := fun w hw => by rw [eG (hper w hw), eG hw]; exact mg w hw
  obtain ⟨w₁, hw₁, h1⟩ := hf0
  obtain ⟨w₂, hw₂, h2⟩ := hg0
  have P : LinearTest.Pair m n lam ρ E μ μ' F G := ⟨sF, sG, mF, mG, LinearTest.wr_ne_of_multipliers hq sF sG (ne_of_norm hμμ hμ1) mF mG
    ⟨w₁, hw₁, by rwa [eF hw₁]⟩ ⟨w₂, hw₂, by rwa [eG hw₂]⟩⟩
  have hsub := LinearTest.Hp_sub.trans LinearTest.Rp_sub
  obtain ⟨b, hb⟩ := exists_sing (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E) (f := F) (sF.mono LinearTest.Rp_sub)
  obtain ⟨b', hb'⟩ := exists_sing (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E) (f := G) (sG.mono LinearTest.Rp_sub)
  obtain ⟨B, hB⟩ := exists_grow hρ (sF.mono hsub)
  obtain ⟨B', hB'⟩ := exists_grow hρ (sG.mono hsub)
  exact ⟨F, G, b, b', B, B', eF, eG, P, sing_ne hμμ hμ1 P hb, sing_ne (by rw [mul_comm]; exact hμμ) (norm_ne_swap hμμ hμ1) (Pair.swap P) hb',
    grow_ne hρ hμ1 P hB, grow_ne hρ (norm_ne_swap hμμ hμ1) (Pair.swap P) hB', hb, hb', hB, hB'⟩

/-- A solution with the multiplier `μ` is a multiple of any other one that is not zero. -/
theorem mult_prop (hμμ : μ * μ' = 1) (hμ1 : ‖μ‖ ≠ 1) {f₁ : ℂ → ℂ} (hf : IsSol m n lam ρ E f) (hf₁ : IsSol m n lam ρ E f₁) (hg : IsSol m n lam ρ E g) (mf : HasMultiplier μ f)
    (mf₁ : HasMultiplier μ f₁) (mg : HasMultiplier μ' g) (hf0 : (f ((1 : ℝ) : ℂ), deriv f ((1 : ℝ) : ℂ)) ≠ 0) (hg0 : (g ((1 : ℝ) : ℂ), deriv g ((1 : ℝ) : ℂ)) ≠ 0) :
    ∃ a : ℂ, EqOn f₁ (fun w => a * f w) RH := by
  have hsm := real_mem one_pos
  have hq := qL_diff m n lam ρ E
  have hW := wronskian_ne_zero hq hf hg mf mg (ne_of_norm hμμ hμ1) hsm hf0 hg0
  obtain ⟨a, b, hab⟩ := ode_combination isOpen_RH convex_RH.isPreconnected hq hf.1 hg.1 hf₁.1 hf.2 hg.2 hf₁.2 hsm hW
  refine ⟨a, fun w hw => ?_⟩
  have h1 := hab w hw
  have h2 := hab _ (per_mem hw)
  have e1 : f (w + per) = μ * f w := mf w hw
  have e2 : g (w + per) = μ' * g w := mg w hw
  have e3 : f₁ (w + per) = μ * f₁ w := mf₁ w hw
  rw [e1, e2, e3, h1] at h2
  have h3 : (μ - μ') * (b * g w) = 0 := by linear_combination h2
  rw [h1, (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (ne_of_norm hμμ hμ1)), add_zero]

end HearingSpins.Period
