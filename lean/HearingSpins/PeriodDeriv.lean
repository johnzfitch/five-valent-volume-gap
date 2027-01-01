/-
"Hearing the Four Outer Spins" (`phase/inverse.tex`), Theorem 3.1: the derivative of a level branch in `κ`, the derivative of the ratio in the length, and
the exact relation between them.
-/
import HearingSpins.PeriodLimit

namespace HearingSpins.Period

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

variable {m n lam ρ : ℝ} {E E₁ μ μ' μ₁ : ℂ} {f g f₁ : ℂ → ℂ}

theorem line_mem (t : ℝ) : ((2 : ℝ) : ℂ) + t * I ∈ RH := show 0 < (((2 : ℝ) : ℂ) + t * I).re by simp

/-- The change of the Wronskian of solutions at two energies over a period. -/
theorem energy_mean (hf₁ : Sol (qL m n lam ρ E₁) f₁) (hg : Sol (qL m n lam ρ E) g) (mf : HasMultiplier μ₁ f₁) (mg : HasMultiplier μ' g) :
    (μ₁ * μ' - 1) * (deriv f₁ ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) - f₁ ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ)) = I * (E₁ - E) * avg (fun w => f₁ w * g w) 2 := by
  have h0 : ((2 : ℝ) : ℂ) ∈ RH := real_mem two_pos
  have h1 : ∀ w ∈ RH, HasDerivAt (fun w => deriv f₁ w * g w - f₁ w * deriv g w) ((E₁ - E) * (f₁ w * g w)) w := fun w hw => by
    have := ((hd2 hf₁.1 hw).mul (hd1 hg.1 hw)).sub ((hd1 hf₁.1 hw).mul (hd2 hg.1 hw))
    refine this.congr_deriv ?_
    rw [hf₁.2 w hw, hg.2 w hw]; unfold qL; ring
  have h2 : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t : ℝ => deriv f₁ (((2 : ℝ) : ℂ) + t * I) * g (((2 : ℝ) : ℂ) + t * I) -
      f₁ (((2 : ℝ) : ℂ) + t * I) * deriv g (((2 : ℝ) : ℂ) + t * I)) (I * (E₁ - E) * (f₁ (((2 : ℝ) : ℂ) + t * I) * g (((2 : ℝ) : ℂ) + t * I))) t := fun t _ => by
    have h4 : HasDerivAt (fun t : ℝ => ((2 : ℝ) : ℂ) + t * I) I t := by
      simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add ((2 : ℝ) : ℂ)
    have h6 := (h1 _ (line_mem t)).comp t h4
    exact h6.congr_deriv (by ring)
  have hc : Continuous fun t : ℝ => f₁ (((2 : ℝ) : ℂ) + t * I) * g (((2 : ℝ) : ℂ) + t * I) :=
    (hf₁.1.continuousOn.comp_continuous (by fun_prop) line_mem).mul (hg.1.continuousOn.comp_continuous (by fun_prop) line_mem)
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h5
  have e : ((2 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I = ((2 : ℝ) : ℂ) + per := by unfold per; push_cast; ring
  rw [e, mult_deriv mf h0, mult_deriv mg h0, show f₁ (((2 : ℝ) : ℂ) + per) = μ₁ * f₁ ((2 : ℝ) : ℂ) from mf _ h0, show g (((2 : ℝ) : ℂ) + per) = μ' * g ((2 : ℝ) : ℂ) from mg _ h0] at h5
  unfold avg
  beta_reduce
  rw [h5]; simp; ring

/-- If `Δ ∘ E` has a derivative and `Δ' ≠ 0`, the continuous function `E` has one. -/
theorem hasDeriv_of_comp {Δ E h : ℂ → ℂ} {κ d : ℂ} (hE : ContinuousAt E κ) (hΔ : deriv Δ (E κ) ≠ 0) (hh : HasDerivAt h d κ) (he : ∀ᶠ z in 𝓝 κ, Δ (E z) = h z) :
    HasDerivAt E (d * (deriv Δ (E κ))⁻¹) κ := by
  have hd : DifferentiableAt ℂ Δ (E κ) := by
    by_contra h1; exact hΔ (deriv_zero_of_not_differentiableAt h1)
  have h1 : ContinuousAt (fun z => dslope Δ (E κ) (E z)) κ := ContinuousAt.comp (g := dslope Δ (E κ)) (continuousAt_dslope_same.2 hd) hE
  have h2 : Tendsto (fun z => (dslope Δ (E κ) (E z))⁻¹) (𝓝 κ) (𝓝 (deriv Δ (E κ))⁻¹) := by
    have := h1.tendsto.inv₀ (by rwa [dslope_same])
    rwa [dslope_same] at this
  have h3 : ∀ᶠ z in 𝓝 κ, dslope Δ (E κ) (E z) ≠ 0 := h1.eventually_ne (by rwa [dslope_same])
  rw [hasDerivAt_iff_tendsto_slope] at hh ⊢
  refine (hh.mul (h2.mono_left nhdsWithin_le_nhds)).congr' ?_
  filter_upwards [nhdsWithin_le_nhds h3, nhdsWithin_le_nhds he, self_mem_nhdsWithin] with z a1 a2 a3
  have a4 := sub_smul_dslope Δ (E κ) (E z)
  have a5 : z - κ ≠ 0 := sub_ne_zero.2 a3
  rw [slope_def_field, slope_def_field, ← a2, ← he.self_of_nhds, ← a4, smul_eq_mul]
  field_simp

/-- The relation between the derivative of a branch and the Wronskian, for a branch that has a derivative. -/
theorem energy_deriv_of {κ : ℂ} {Ek : ℂ → ℂ} {E' : ℂ} (hd : HasDerivAt Ek E' κ)
    (htr : ∀ᶠ z in 𝓝 κ, TR m n lam one_pos ρ (Ek z) = 2 * cos (Real.pi * z)) (e : ℂ × ℂ)
    (hg : Sol (qL m n lam ρ (Ek κ)) g) (mg : HasMultiplier (exp (-(Real.pi * I * κ))) g) :
    E' * avg (fun w => eig m n lam e ((ρ, Ek κ), exp (-(Real.pi * I * κ))) w * g w) 2 =
      Real.pi * (deriv (eig m n lam e ((ρ, Ek κ), exp (-(Real.pi * I * κ)))) ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) -
        eig m n lam e ((ρ, Ek κ), exp (-(Real.pi * I * κ))) ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ)) := by
  have hE := hd.continuousAt
  let q : ℂ → (ℝ × ℂ) × ℂ := fun z => ((ρ, Ek z), exp (-(Real.pi * I * z)))
  have hq : ContinuousAt q κ := (continuousAt_const.prodMk hE).prodMk (by fun_prop)
  have hc := eig_cont m n lam e
  have hgc := hg.1.continuousOn
  have h2 := real_mem two_pos
  -- the two sides divided by the displacement
  have l1 : Tendsto (fun z => slope Ek κ z * (I * avg (fun w => eig m n lam e (q z) w * g w) 2)) (𝓝[≠] κ) (𝓝 (E' * (I * avg (fun w => eig m n lam e (q κ) w * g w) 2))) :=
    (hasDerivAt_iff_tendsto_slope.1 hd).mul (((((avg_cont hc hgc).continuousAt (x := q κ)).comp hq).tendsto.mono_left nhdsWithin_le_nhds).const_mul I)
  have hexp : HasDerivAt (fun z : ℂ => exp (Real.pi * I * z) * exp (-(Real.pi * I * κ))) (Real.pi * I) κ := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi * I : ℂ) * z) (Real.pi * I) κ := by simpa using (hasDerivAt_id κ).const_mul (Real.pi * I : ℂ)
    refine (h1.cexp.mul_const _).congr_deriv ?_
    rw [mul_right_comm, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have l2 : Tendsto (fun z => slope (fun z : ℂ => exp (Real.pi * I * z) * exp (-(Real.pi * I * κ))) κ z *
      (deriv (eig m n lam e (q z)) ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) - eig m n lam e (q z) ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ))) (𝓝[≠] κ)
      (𝓝 (Real.pi * I * (deriv (eig m n lam e (q κ)) ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) - eig m n lam e (q κ) ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ)))) := by
    refine (hasDerivAt_iff_tendsto_slope.1 hexp).mul (Tendsto.mono_left ?_ nhdsWithin_le_nhds)
    obtain ⟨c1, c2⟩ := hc.at h2
    exact (((c2.continuousAt (x := q κ)).comp hq).tendsto.mul_const _).sub (((c1.continuousAt (x := q κ)).comp hq).tendsto.mul_const _)
  have key : ∀ᶠ z in 𝓝[≠] κ, slope Ek κ z * (I * avg (fun w => eig m n lam e (q z) w * g w) 2) =
      slope (fun z : ℂ => exp (Real.pi * I * z) * exp (-(Real.pi * I * κ))) κ z *
        (deriv (eig m n lam e (q z)) ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) - eig m n lam e (q z) ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ)) := by
    filter_upwards [nhdsWithin_le_nhds htr, self_mem_nhdsWithin] with z a1 a2
    have a3 : z - κ ≠ 0 := sub_ne_zero.2 a2
    have hμ : exp (Real.pi * I * z) * exp (-(Real.pi * I * z)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have a4 : TR m n lam one_pos ρ (Ek z) = exp (Real.pi * I * z) + exp (-(Real.pi * I * z)) := by
      rw [a1, two_cos, show (Real.pi * z * I : ℂ) = Real.pi * I * z by ring, show (-(Real.pi * z) * I : ℂ) = -(Real.pi * I * z) by ring]
    have a5 := energy_mean (eig_sol (m := m) (n := n) (lam := lam) e (q z)) hg (eig_mult hμ a4) mg
    have a6 : exp (Real.pi * I * κ) * exp (-(Real.pi * I * κ)) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    rw [slope_def_field, slope_def_field, a6, div_mul_eq_mul_div, div_mul_eq_mul_div]
    congr 1
    linear_combination -a5
  have h3 := tendsto_nhds_unique (l1.congr' key) l2
  refine mul_left_cancel₀ I_ne_zero ?_
  linear_combination h3

/-- **The derivative in `κ`**: `∂_κ E ⟨f g⟩ = W / 2`; here `avg` is the integral over the period. -/
theorem energy_deriv {κ : ℂ} (hκ : κ.im ≠ 0) {Ek : ℂ → ℂ} (hE : ContinuousAt Ek κ)
    (htr : ∀ᶠ z in 𝓝 κ, TR m n lam one_pos ρ (Ek z) = 2 * cos (Real.pi * z)) (hne : deriv (TR m n lam one_pos ρ) (Ek κ) ≠ 0) (e : ℂ × ℂ)
    (hg : Sol (qL m n lam ρ (Ek κ)) g) (mg : HasMultiplier (exp (-(Real.pi * I * κ))) g) :
    ∃ E' : ℂ, HasDerivAt Ek E' κ ∧ E' * avg (fun w => eig m n lam e ((ρ, Ek κ), exp (-(Real.pi * I * κ))) w * g w) 2 =
      Real.pi * (deriv (eig m n lam e ((ρ, Ek κ), exp (-(Real.pi * I * κ)))) ((2 : ℝ) : ℂ) * g ((2 : ℝ) : ℂ) -
        eig m n lam e ((ρ, Ek κ), exp (-(Real.pi * I * κ))) ((2 : ℝ) : ℂ) * deriv g ((2 : ℝ) : ℂ)) := by
  have _ := hκ
  have hh : HasDerivAt (fun z : ℂ => 2 * cos (Real.pi * z)) (2 * (-sin (Real.pi * κ) * Real.pi)) κ := by
    have h1 : HasDerivAt (fun z : ℂ => (Real.pi : ℂ) * z) Real.pi κ := by simpa using (hasDerivAt_id κ).const_mul (Real.pi : ℂ)
    exact (h1.ccos).const_mul 2
  have hd := hasDeriv_of_comp hE hne hh htr
  exact ⟨_, hd, energy_deriv_of hd htr e hg mg⟩

end HearingSpins.Period
