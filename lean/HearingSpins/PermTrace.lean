/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the trace over a period is an entire function of `E`, and each solution
satisfies the characteristic equation of the translation by `2πi`.
-/
import HearingSpins.PeriodCont

namespace HearingSpins.Perm

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

variable {m n lam ρ : ℝ} {E : ℂ}

theorem line_mem {w : ℂ} (hw : w ∈ RH) (t : ℝ) : w + t * I ∈ RH := by
  have h : 0 < w.re := hw
  show 0 < (w + t * I).re
  simpa using h

theorem line_deriv (w : ℂ) (t : ℝ) : HasDerivAt (fun t : ℝ => w + t * I) I t := by
  simpa using ((ofRealCLM.hasDerivAt (x := t)).mul_const I).const_add w

theorem one_mem : ((1 : ℝ) : ℂ) ∈ RH := real_mem one_pos

/-- The Wronskian of two solutions at two energies over a period. -/
theorem wronskian_period {E₁ : ℂ} {f g : ℂ → ℂ} (hf : Sol (qL m n lam ρ E₁) f) (hg : Sol (qL m n lam ρ E) g) :
    (deriv f (((1 : ℝ) : ℂ) + per) * g (((1 : ℝ) : ℂ) + per) - f (((1 : ℝ) : ℂ) + per) * deriv g (((1 : ℝ) : ℂ) + per)) -
      (deriv f ((1 : ℝ) : ℂ) * g ((1 : ℝ) : ℂ) - f ((1 : ℝ) : ℂ) * deriv g ((1 : ℝ) : ℂ)) =
      (E₁ - E) * (I * ∫ t in (0 : ℝ)..2 * Real.pi, f (((1 : ℝ) : ℂ) + t * I) * g (((1 : ℝ) : ℂ) + t * I)) := by
  have h1 : ∀ w ∈ RH, HasDerivAt (fun w => deriv f w * g w - f w * deriv g w) ((E₁ - E) * (f w * g w)) w := fun w hw => by
    have := ((hd2 hf.1 hw).mul (hd1 hg.1 hw)).sub ((hd1 hf.1 hw).mul (hd2 hg.1 hw))
    refine this.congr_deriv ?_
    rw [hf.2 w hw, hg.2 w hw]; unfold qL; ring
  have h2 : ∀ t ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt (fun t : ℝ => deriv f (((1 : ℝ) : ℂ) + t * I) * g (((1 : ℝ) : ℂ) + t * I) -
      f (((1 : ℝ) : ℂ) + t * I) * deriv g (((1 : ℝ) : ℂ) + t * I)) ((E₁ - E) * I * (f (((1 : ℝ) : ℂ) + t * I) * g (((1 : ℝ) : ℂ) + t * I))) t := fun t _ => by
    have := (h1 _ (line_mem one_mem t)).comp t (line_deriv ((1 : ℝ) : ℂ) t)
    exact this.congr_deriv (by ring)
  have hc : Continuous fun t : ℝ => f (((1 : ℝ) : ℂ) + t * I) * g (((1 : ℝ) : ℂ) + t * I) :=
    (hf.1.continuousOn.comp_continuous (by fun_prop) (line_mem one_mem)).mul (hg.1.continuousOn.comp_continuous (by fun_prop) (line_mem one_mem))
  have h5 := intervalIntegral.integral_eq_sub_of_hasDerivAt h2 ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul] at h5
  have e : ((1 : ℝ) : ℂ) + ((2 * Real.pi : ℝ) : ℂ) * I = ((1 : ℝ) : ℂ) + per := by unfold per; push_cast; ring
  rw [e, show ((1 : ℝ) : ℂ) + ((0 : ℝ) : ℂ) * I = ((1 : ℝ) : ℂ) by simp] at h5
  rw [← mul_assoc, h5]

/-- A linear functional of the data after a period is an entire function of `E`. -/
theorem data_diff (m n lam ρ : ℝ) (a b c d : ℂ) : Differentiable ℂ fun E =>
    c * deriv (fund m n lam one_pos ρ E a b) (((1 : ℝ) : ℂ) + per) - d * fund m n lam one_pos ρ E a b (((1 : ℝ) : ℂ) + per) := by
  intro E₀
  obtain ⟨g, hg, g0, g1⟩ := exists_sol (qL_diff m n lam ρ E₀) (per_mem one_mem) c d
  have spec := fun E => fund_spec m n lam one_pos ρ E a b
  let J : ℂ → ℂ := fun E => I * ∫ t in (0 : ℝ)..2 * Real.pi, fund m n lam one_pos ρ E a b (((1 : ℝ) : ℂ) + t * I) * g (((1 : ℝ) : ℂ) + t * I)
  have hJ : Continuous J := by
    refine continuous_const.mul (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ _ _)
    refine Continuous.mul ?_ ((hg.1.continuousOn.comp_continuous (by fun_prop) (line_mem one_mem)).comp continuous_snd)
    exact (Period.fund_cont m n lam a b).1.comp_continuous (f := fun q : ℂ × ℝ => ((ρ, q.1), ((1 : ℝ) : ℂ) + q.2 * I)) (by fun_prop) fun q => ⟨mem_univ _, line_mem one_mem _⟩
  have key : ∀ E, c * deriv (fund m n lam one_pos ρ E a b) (((1 : ℝ) : ℂ) + per) - d * fund m n lam one_pos ρ E a b (((1 : ℝ) : ℂ) + per) =
      (b * g ((1 : ℝ) : ℂ) - a * deriv g ((1 : ℝ) : ℂ)) + (E - E₀) * J E := fun E => by
    have := wronskian_period (spec E).1 hg
    rw [g0, g1, (spec E).2.1, (spec E).2.2] at this
    linear_combination this
  have h : HasDerivAt (fun E => (b * g ((1 : ℝ) : ℂ) - a * deriv g ((1 : ℝ) : ℂ)) + (E - E₀) * J E) (J E₀) E₀ := by
    refine HasDerivAt.const_add _ (hasDerivAt_iff_tendsto_slope.2 ?_)
    refine (hJ.tendsto E₀ |>.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with E hE
    have : E - E₀ ≠ 0 := sub_ne_zero.2 hE
    simp [slope_def_field, this]
  exact (h.congr_of_eventuallyEq (Eventually.of_forall key)).differentiableAt

/-- The trace is an entire function of `E`. -/
theorem trace_diff (m n lam ρ : ℝ) : Differentiable ℂ (TR m n lam one_pos ρ) := by
  have h1 := data_diff m n lam ρ 1 0 0 (-1)
  have h2 := data_diff m n lam ρ 0 1 1 0
  have e : TR m n lam one_pos ρ = fun E => (0 * deriv (fund m n lam one_pos ρ E 1 0) (((1 : ℝ) : ℂ) + per) - (-1) * fund m n lam one_pos ρ E 1 0 (((1 : ℝ) : ℂ) + per)) +
      (1 * deriv (fund m n lam one_pos ρ E 0 1) (((1 : ℝ) : ℂ) + per) - 0 * fund m n lam one_pos ρ E 0 1 (((1 : ℝ) : ℂ) + per)) := by
    funext E; unfold TR; ring
  rw [e]
  exact h1.fun_add h2

/-- The translate of a solution by a period. -/
theorem sol_per {f : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) : Sol (qL m n lam ρ E) fun w => f (w + per) := by
  have := hf.translate per_re.ge
  simpa only [qL_per] using this

/-- The characteristic equation of the translation. -/
theorem cayley {f : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) {w : ℂ} (hw : w ∈ RH) :
    f (w + per + per) - TR m n lam one_pos ρ E * f (w + per) + f w = 0 := by
  have h1 := sol_per hf
  have h2 := sol_per h1
  have hsm := one_mem
  have hdet := wronskian_const isOpen_RH convex_RH.isPreconnected (fund_spec m n lam one_pos ρ E 1 0).1.1 (fund_spec m n lam one_pos ρ E 0 1).1.1
    (fund_spec m n lam one_pos ρ E 1 0).1.2 (fund_spec m n lam one_pos ρ E 0 1).1.2 (per_mem hsm) hsm
  rw [(fund_spec m n lam one_pos ρ E 1 0).2.1, (fund_spec m n lam one_pos ρ E 1 0).2.2, (fund_spec m n lam one_pos ρ E 0 1).2.1,
    (fund_spec m n lam one_pos ρ E 0 1).2.2] at hdet
  obtain ⟨a1, a2⟩ := fund_comb one_pos hf
  obtain ⟨b1, b2⟩ := fund_comb one_pos h1
  have dd : ∀ z, deriv (fun w => f (w + per)) z = deriv f (z + per) := fun z => deriv_comp_add_const f per z
  have dd2 : ∀ z, deriv (fun w => f (w + per + per)) z = deriv f (z + per + per) := fun z => by
    rw [deriv_comp_add_const (fun w => f (w + per)) per z, dd]
  rw [dd] at b1 b2
  rw [dd] at b2
  have hE := Sol.unique (qL_diff m n lam ρ E) (h2.comb h1 1 (-TR m n lam one_pos ρ E)) (hf.smul (-1)) hsm
    (by
      rw [b1, a1, a2]; unfold TR; linear_combination (-f ((1 : ℝ) : ℂ)) * hdet)
    (by
      rw [deriv_comb h2.1 h1.1 _ _ hsm, deriv_smul, dd2, dd, b2, a1, a2]; unfold TR; linear_combination (-deriv f ((1 : ℝ) : ℂ)) * hdet)
  have := hE hw
  beta_reduce at this
  linear_combination this

/-- A linear map between the solutions of two equations that commutes with the translation by `2πi` and is not zero: the traces agree. -/
theorem trace_eq_of_map {m' n' lam' ρ' : ℝ} {E' : ℂ} (T : (ℂ → ℂ) → ℂ → ℂ)
    (hsol : ∀ f, Sol (qL m n lam ρ E) f → Sol (qL m' n' lam' ρ' E') (T f))
    (hshift : ∀ f, ∀ w ∈ RH, T f (w + per) = T (fun z => f (z + per)) w)
    (hlin : ∀ f₁ f₂ f₃, Sol (qL m n lam ρ E) f₁ → Sol (qL m n lam ρ E) f₂ → Sol (qL m n lam ρ E) f₃ → ∀ c : ℂ, (∀ w ∈ RH, f₁ w - c * f₂ w + f₃ w = 0) →
      ∀ w ∈ RH, T f₁ w - c * T f₂ w + T f₃ w = 0)
    {f : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) {w₀ : ℂ} (h0 : w₀ ∈ RH) (hne : T f w₀ ≠ 0) :
    TR m n lam one_pos ρ E = TR m' n' lam' one_pos ρ' E' := by
  have h1 := sol_per hf
  by_contra hT
  have key : ∀ w ∈ RH, T f (w + per) = 0 := fun w hw => by
    have h2 := hlin _ _ _ (sol_per h1) h1 hf (TR m n lam one_pos ρ E) (fun w hw => cayley hf hw) w hw
    have h3 := cayley (hsol f hf) hw
    rw [hshift f _ (per_mem hw), hshift _ _ hw, hshift f _ hw] at h3
    rw [hshift f _ hw]
    refine (mul_eq_zero.1 ?_).resolve_left (sub_ne_zero.2 hT)
    linear_combination h3 - h2
  have h3 := cayley (hsol f hf) h0
  rw [key _ (per_mem h0), key _ h0] at h3
  exact hne (by linear_combination h3)

end HearingSpins.Perm
