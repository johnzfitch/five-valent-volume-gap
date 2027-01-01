/-
"Which Wave at Zero?" (`masses.tex`), uniqueness of the waves, part 6: two wave families are the same, up to a sign for every frequency.
-/
import ZeroWaves.WaveUniq

namespace ZeroWaves.Same

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Rg ZeroWaves.Fun
open scoped ContDiff

variable {E : End}

/-- A combination of two solutions is a solution. -/
theorem comb {σ k : ℝ} {F G F' G' : ℝ × ℝ → ℝ} (h : IsPairSolution E σ (F, G)) (h' : IsPairSolution E σ (F', G')) :
    IsPairSolution E σ (fun p => F p - k * F' p, fun p => G p - k * G' p) := by
  have hO := rad_open E
  obtain ⟨Fy, Ft, Fyt, hF⟩ := reg_of_smooth hO h.smooth.1
  obtain ⟨Gy, Gt, Gyt, hG⟩ := reg_of_smooth hO h.smooth.2
  obtain ⟨Fy', Ft', Fyt', hF'⟩ := reg_of_smooth hO h'.smooth.1
  obtain ⟨Gy', Gt', Gyt', hG'⟩ := reg_of_smooth hO h'.smooth.2
  replace hF : Reg E.rad F Fy Ft Fyt := hF
  replace hG : Reg E.rad G Gy Gt Gyt := hG
  replace hF' : Reg E.rad F' Fy' Ft' Fyt' := hF'
  replace hG' : Reg E.rad G' Gy' Gt' Gyt' := hG'
  have cF := hF.comb hF' k
  have cG := hG.comb hG' k
  have ed : ∀ {A Ay At Ayt : ℝ × ℝ → ℝ}, Reg E.rad A Ay At Ayt → ∀ p ∈ cyl E.rad, dt A p = At p := fun hA p hp => (hA.dt p.1 hp.1 p.2 hp.2).deriv
  have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
  refine ⟨⟨h.smooth.1.sub (contDiffOn_const.mul h'.smooth.1), h.smooth.2.sub (contDiffOn_const.mul h'.smooth.2)⟩, fun p hp => ?_, fun χ h1 h2 => ?_⟩
  · have e1 := h.equation p hp
    have e2 := h'.equation p hp
    simp only at e1 e2 ⊢
    rw [hF.op hO _ hp, hG.op hO _ hp] at e1
    rw [hF'.op hO _ hp, hG'.op hO _ hp] at e2
    rw [cF.op hO _ hp, cG.op hO _ hp]
    exact ⟨by linear_combination e1.1 - k * e2.1, by linear_combination e1.2 - k * e2.2⟩
  · obtain ⟨⟨q, q1, q2, q3⟩, u, v, u1, u2, u3⟩ := h.cutoff χ h1 h2
    obtain ⟨⟨q', q1', q2', q3'⟩, u', v', u1', u2', u3'⟩ := h'.cutoff χ h1 h2
    have lc : ∀ a b : Cyl E.rad, ((a - k • b : Cyl E.rad) : ℝ × ℝ → ℝ) =ᵐ[volume.restrict (cyl E.rad)] fun p => a p - k * b p := fun a b => by
      filter_upwards [Lp.coeFn_sub a (k • b), Lp.coeFn_smul k b] with p h1 h2
      rw [h1, Pi.sub_apply, h2]; rfl
    refine ⟨⟨(q.1 - k • q'.1, q.2 - k • q'.2), E.graph.sub_mem q1 (E.graph.smul_mem k q1'), ?_, ?_⟩, u - k • u', v - k • v', ?_, ?_, fun x hx => ?_⟩
    · filter_upwards [lc q.1 q'.1, q2, q2'] with p a b c
      rw [a, b, c]; ring
    · filter_upwards [lc q.2 q'.2, q3, q3', mem] with p a b c d
      rw [a, b, c, ed cF p d, ed hF p d, ed hF' p d]; ring
    · filter_upwards [lc u u', u1, u1'] with p a b c
      rw [a, b, c]; ring
    · filter_upwards [lc v v', u2, u2', mem] with p a b c d
      rw [a, b, c, ed cG p d, ed hG p d, ed hG' p d]; ring
    · rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, u3 x hx, u3' x hx]

/-- The norm of a combination. -/
theorem sob_comb {k : ℝ} (hk : k ^ 2 = 1) {F G F' G' : ℝ × ℝ → ℝ} (h : ContDiffOn ℝ ∞ F (E.rad ×ˢ Icc 0 Real.pi)) (h1 : ContDiffOn ℝ ∞ G (E.rad ×ˢ Icc 0 Real.pi))
    (h' : ContDiffOn ℝ ∞ F' (E.rad ×ˢ Icc 0 Real.pi)) (h1' : ContDiffOn ℝ ∞ G' (E.rad ×ˢ Icc 0 Real.pi)) {y : ℝ} (hy : y ∈ E.rad) :
    sobolev (fun p => F p - k * F' p, fun p => G p - k * G' p) y ≤ 2 * sobolev (F, G) y + 2 * sobolev (F', G') y := by
  have hO := rad_open E
  obtain ⟨Fy, Ft, Fyt, hF⟩ := reg_of_smooth hO h
  obtain ⟨Gy, Gt, Gyt, hG⟩ := reg_of_smooth hO h1
  obtain ⟨Fy', Ft', Fyt', hF'⟩ := reg_of_smooth hO h'
  obtain ⟨Gy', Gt', Gyt', hG'⟩ := reg_of_smooth hO h1'
  have key : ∀ {A Ay At Ayt B By Bt Byt : ℝ × ℝ → ℝ}, Reg E.rad A Ay At Ayt → Reg E.rad B By Bt Byt →
      IntegrableOn (fun t => A (y, t) ^ 2 + At (y, t) ^ 2 + B (y, t) ^ 2 + Bt (y, t) ^ 2) (Ioo 0 Real.pi) ∧
      sobolev (A, B) y = ∫ t in Ioo 0 Real.pi, (A (y, t) ^ 2 + At (y, t) ^ 2 + B (y, t) ^ 2 + Bt (y, t) ^ 2) := fun hA hB => by
    refine ⟨((((Uniq.row hA.c hy).pow 2).add ((Uniq.row hA.ct hy).pow 2)).add ((Uniq.row hB.c hy).pow 2) |>.add ((Uniq.row hB.ct hy).pow 2)).integrableOn_compact isCompact_Icc
      |>.mono_set Ioo_subset_Icc_self, setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_⟩
    simp only
    rw [show dt _ (y, t) = _ from (hA.dt y hy t ht).deriv, show dt _ (y, t) = _ from (hB.dt y hy t ht).deriv]
  obtain ⟨i1, e1⟩ := key hF hG
  obtain ⟨i2, e2⟩ := key hF' hG'
  obtain ⟨i3, e3⟩ := key (hF.comb hF' k) (hG.comb hG' k)
  rw [e1, e2, e3, ← integral_const_mul, ← integral_const_mul, ← integral_add (i1.const_mul 2) (i2.const_mul 2)]
  refine setIntegral_mono_on i3 ((i1.const_mul 2).add (i2.const_mul 2)) measurableSet_Ioo fun t _ => ?_
  have q : ∀ a b : ℝ, (a - k * b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b => by
    have : (a + k * b) ^ 2 + (a - k * b) ^ 2 = 2 * a ^ 2 + 2 * b ^ 2 := by linear_combination (2 * b ^ 2) * hk
    linarith [sq_nonneg (a + k * b)]
  linarith [q (F (y, t)) (F' (y, t)), q (Ft (y, t)) (Ft' (y, t)), q (G (y, t)) (G' (y, t)), q (Gt (y, t)) (Gt' (y, t))]

theorem free_smooth (R : ℕ) (σ θ : ℝ) : ContDiff ℝ ∞ (freeWave R σ θ).1 ∧ ContDiff ℝ ∞ (freeWave R σ θ).2 := by
  constructor <;> · simp only [freeWave]; fun_prop

/-- **Uniqueness.** -/
theorem same {U V : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ θ' : ℕ → ℝ → ℝ} (hU : IsWaveFamily E U θ) (hV : IsWaveFamily E V θ') {R : ℕ} (hR : E.Freq R) :
    ∃ k c : ℝ, k ^ 2 = 1 ∧ Real.sin c = 0 ∧ Real.cos c = k ∧ (∀ σ, θ R σ = θ' R σ + c) ∧
      ∀ σ, ∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, (U R σ).1 p = k * (V R σ).1 p ∧ (U R σ).2 p = k * (V R σ).2 p := by
  have a1 := hU.phase_analytic R hR
  have a2 := hV.phase_analytic R hR
  let d : ℝ → ℝ := fun σ => θ R σ - θ' R σ
  have dd : Differentiable ℝ d := fun σ => (a1 σ trivial).differentiableAt.sub (a2 σ trivial).differentiableAt
  have s0 : ∀ σ, Real.sin (d σ) = 0 := by
    have h1 : (fun σ => Real.sin (d σ)) = fun _ => 0 := (Real.continuous_sin.comp dd.continuous).ext_on (dense_compl_singleton 0) continuous_const fun σ hσ => by
      have h2 := (hU.phase R hR σ hσ).trans (hV.phase R hR σ hσ).symm
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h2
      have h3 : d σ = n * Real.pi := by
        have h4 : (2 * Complex.I) * ((θ R σ - θ' R σ : ℝ) : ℂ) = (2 * Complex.I) * ((n * Real.pi : ℝ) : ℂ) := by push_cast; linear_combination hn
        exact_mod_cast mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) h4
      show Real.sin (d σ) = 0
      rw [h3, Real.sin_int_mul_pi]
    exact fun σ => congrFun h1 σ
  have d0 : ∀ σ, deriv d σ = 0 := fun σ => by
    have h1 := (dd σ).hasDerivAt.sin
    have h2 := h1.unique ((hasDerivAt_const σ (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall s0))
    refine (mul_eq_zero.1 h2).resolve_left fun h3 => ?_
    have := Real.sin_sq_add_cos_sq (d σ); rw [s0, h3] at this; norm_num at this
  have hc : ∀ σ, d σ = d 0 := fun σ => is_const_of_deriv_eq_zero dd d0 σ 0
  set c := d 0 with hcd
  have hθ : ∀ σ, θ R σ = θ' R σ + c := fun σ => by rw [← hc σ]; simp [d]
  set k := Real.cos c with hk
  have hk2 : k ^ 2 = 1 := by have := Real.sin_sq_add_cos_sq c; rw [hcd, s0] at this; rw [hk, hcd]; linarith
  have fr : ∀ σ p, (freeWave R σ (θ R σ)).1 p = k * (freeWave R σ (θ' R σ)).1 p ∧ (freeWave R σ (θ R σ)).2 p = k * (freeWave R σ (θ' R σ)).2 p := fun σ p => by
    simp only [freeWave, hθ, ← add_assoc, Real.sin_add _ c, Real.cos_add _ c, show Real.sin c = 0 from s0 0]
    constructor <;> ring
  refine ⟨k, c, hk2, s0 0, rfl, hθ, ?_⟩
  have main : ∀ σ ≠ 0, ∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, (U R σ).1 p - k * (V R σ).1 p = 0 ∧ (U R σ).2 p - k * (V R σ).2 p = 0 := fun σ hσ => by
    refine Uniq.uniq hσ (comb (k := k) (hU.solution R hR σ) (hV.solution R hR σ)) ?_
    obtain ⟨C, hC⟩ := hU.norm R hR 0 |σ|
    obtain ⟨C', hC'⟩ := hV.norm R hR 0 |σ|
    have hm : σ ∈ Icc (-|σ|) |σ| := ⟨neg_abs_le σ, le_abs_self σ⟩
    refine ⟨2 * C + 2 * C', fun y hy => ?_⟩
    have h1 := hC σ hm y hy
    have h2 := hC' σ hm y hy
    simp only [iteratedDeriv_zero] at h1 h2
    obtain ⟨f1, f2⟩ := free_smooth R σ (θ R σ)
    obtain ⟨f1', f2'⟩ := free_smooth R σ (θ' R σ)
    have h3 := sob_comb (E := E) hk2 ((hU.solution R hR σ).smooth.1.sub f1.contDiffOn) ((hU.solution R hR σ).smooth.2.sub f2.contDiffOn)
      ((hV.solution R hR σ).smooth.1.sub f1'.contDiffOn) ((hV.solution R hR σ).smooth.2.sub f2'.contDiffOn) (rad_pos (by linarith : 0 < y))
    have e : ((fun p => (U R σ).1 p - k * (V R σ).1 p, fun p => (U R σ).2 p - k * (V R σ).2 p) : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) =
        (fun p => ((U R σ).1 p - (freeWave R σ (θ R σ)).1 p) - k * ((V R σ).1 p - (freeWave R σ (θ' R σ)).1 p),
          fun p => ((U R σ).2 p - (freeWave R σ (θ R σ)).2 p) - k * ((V R σ).2 p - (freeWave R σ (θ' R σ)).2 p)) :=
      Prod.ext (funext fun p => by simp only; rw [(fr σ p).1]; ring) (funext fun p => by simp only; rw [(fr σ p).2]; ring)
    rw [e]
    refine h3.trans ?_
    linarith
  intro σ p hp
  have cU := hU.analytic R hR p hp
  have cV := hV.analytic R hR p hp
  have cc : ∀ {f : ℝ → ℝ}, AnalyticOnNhd ℝ f univ → Continuous f := fun h => continuousOn_univ.1 h.continuousOn
  constructor
  · exact congrFun ((cc cU.1).ext_on (dense_compl_singleton 0) ((cc cV.1).const_mul k) fun s hs => sub_eq_zero.1 (main s hs p hp).1) σ
  · exact congrFun ((cc cU.2).ext_on (dense_compl_singleton 0) ((cc cV.2).const_mul k) fun s hs => sub_eq_zero.1 (main s hs p hp).2) σ

end ZeroWaves.Same
