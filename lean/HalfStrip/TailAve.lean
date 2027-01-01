/-
Averages over the unit disk: integrals `∫ Q(q, z) cos(κ q) Γ((Y + δ z) / (1 - 2 δ)) dq dz`. The change of variables to the kernel in `t'`,
the integration by parts, and the invariance of a radial `Q` under rotations.
-/
import HalfStrip.TailAngle
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff Convolution

/-- The square that contains the disk. -/
def sq : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1

theorem isCompact_sq : IsCompact sq := isCompact_Icc.prod isCompact_Icc

/-- A continuous function that vanishes outside the open square. -/
def IsDisc (Q : ℝ × ℝ → ℝ) : Prop := Continuous Q ∧ ∀ w : ℝ × ℝ, 1 ≤ |w.1| ∨ 1 ≤ |w.2| → Q w = 0

theorem IsDisc.off {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) {w : ℝ × ℝ} (hw : w ∉ sq) : Q w = 0 := by
  refine hQ.2 w ?_
  by_contra h
  push Not at h
  exact hw ⟨abs_le.1 h.1.le, abs_le.1 h.2.le⟩

theorem IsDisc.mul {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) {f : ℝ × ℝ → ℝ} (hf : Continuous f) : IsDisc fun w => Q w * f w :=
  ⟨hQ.1.mul hf, fun w hw => by simp only; rw [hQ.2 w hw, zero_mul]⟩

theorem IsDisc.integrable {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) : Integrable Q :=
  hQ.1.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_sq fun _ hw => hQ.off hw)

theorem IsDisc.bound {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) : ∃ M, 0 ≤ M ∧ ∀ w, |Q w| ≤ M := by
  obtain ⟨M, hM⟩ := hQ.1.bounded_above_of_compact_support (HasCompactSupport.intro isCompact_sq fun _ hw => hQ.off hw)
  exact ⟨M, (norm_nonneg _).trans (hM 0), hM⟩

/-- The integral over `q`. -/
noncomputable def cosker (Q : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ := ∫ q in (-1 : ℝ)..1, Q (q, x.1) * Real.cos (x.2 * q)

theorem continuous_cosker {Q : ℝ × ℝ → ℝ} (hQ : Continuous Q) : Continuous (cosker Q) := by
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun (x : ℝ × ℝ) (q : ℝ) => Q (q, x.1) * Real.cos (x.2 * q)) ?_ _ _
  fun_prop

theorem cosker_zero {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) (x : ℝ × ℝ) (hx : 1 < |x.1|) : cosker Q x = 0 := by
  unfold cosker
  simp_rw [hQ.2 (_, x.1) (.inr hx.le)]; simp

theorem cosker_bound {Q : ℝ × ℝ → ℝ} {M : ℝ} (hM : ∀ w, |Q w| ≤ M) (x : ℝ × ℝ) : |cosker Q x| ≤ 2 * M := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := -1) (b := 1) (C := M) (f := fun q => Q (q, x.1) * Real.cos (x.2 * q))
    fun q _ => by
      rw [Real.norm_eq_abs, abs_mul]
      calc _ ≤ M * 1 := mul_le_mul (hM _) (Real.abs_cos_le_one _) (abs_nonneg _) ((abs_nonneg _).trans (hM (q, x.1)))
        _ = M := mul_one _
  refine this.trans_eq ?_
  norm_num; ring

/-- The average. -/
noncomputable def ave (Q : ℝ × ℝ → ℝ) (δ : ℝ) (Γ : ℝ → ℝ) (κ Y : ℝ) : ℝ :=
  ∫ w : ℝ × ℝ, Q w * (Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ)))

/-- The average is the integral against the kernel. -/
theorem ker_eq_ave {Q : ℝ × ℝ → ℝ} (hQ : IsDisc Q) {δ : ℝ} (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) (μ : ℝ) {Γ : ℝ → ℝ} (hΓ : Continuous Γ)
    (h0 : ∀ y, 1 ≤ |y| → Γ y = 0) (p : ℝ × ℝ) :
    ∫ t', ker (cosker Q) δ μ (p, t') * (Real.sin t' * Γ (Real.cos t')) ∂nu = ave Q δ Γ (μ * Real.cosh p.1) (Real.cos p.2) := by
  set κ := μ * Real.cosh p.1 with hκ
  set Y := Real.cos p.2 with hY
  have hr : 0 < 1 - 2 * δ := by linarith
  set G : ℝ → ℝ := fun z => cosker Q (z, κ) * Γ ((Y + δ * z) / (1 - 2 * δ)) with hG
  have e1 : ave Q δ Γ κ Y = ∫ z, G z := by
    have hd := hQ.mul (f := fun w => Real.cos (κ * w.1) * Γ ((Y + δ * w.2) / (1 - 2 * δ))) (by fun_prop)
    unfold ave
    rw [Measure.volume_eq_prod, integral_prod_symm _ (by rw [← Measure.volume_eq_prod]; exact hd.integrable)]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [hG, cosker]
    rw [← intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le (by norm_num),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-1) 1)]
    · exact integral_congr_ae (.of_forall fun q => by ring)
    · intro q hq
      rw [hQ.2 (q, z) (.inl ?_), zero_mul]
      by_contra h
      have := abs_lt.1 (not_le.1 h)
      exact hq ⟨this.1, this.2.le⟩
  have e2 : ∫ z, G z = ∫ y, (1 - 2 * δ) / δ * G (((1 - 2 * δ) * y - Y) / δ) := by
    have h3 := Measure.integral_comp_mul_left (fun x => G (x - Y / δ)) ((1 - 2 * δ) / δ)
    rw [integral_sub_right_eq_self G (Y / δ), smul_eq_mul, abs_of_pos (by positivity)] at h3
    rw [integral_const_mul, show (fun y => G (((1 - 2 * δ) * y - Y) / δ)) = fun y => G ((1 - 2 * δ) / δ * y - Y / δ) from
      funext fun y => by congr 1; ring, h3]
    field_simp
  have e3 : ∀ y, G (((1 - 2 * δ) * y - Y) / δ) = cosker Q (((1 - 2 * δ) * y - Y) / δ, κ) * Γ y := fun y => by
    simp only [hG]
    rw [mul_div_cancel₀ _ h1.ne', add_sub_cancel, mul_div_cancel_left₀ _ hr.ne']
  rw [e1, e2]
  simp_rw [e3]
  symm
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-1) 1), ← image_cos,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt) injOn_cos]
  · refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [ker, smul_eq_mul, abs_neg, abs_of_pos (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)]
    ring
  · intro y hy
    rw [h0 y ?_, mul_zero, mul_zero]
    by_contra h
    exact hy (abs_lt.1 (not_le.1 h))

theorem int_dz {Ψ Ψ' : ℝ × ℝ → ℝ} (h1 : IsDisc Ψ) (h2 : IsDisc Ψ') (hd : ∀ q z, HasDerivAt (fun z => Ψ (q, z)) (Ψ' (q, z)) z) :
    ∫ w, Ψ' w = 0 := by
  have hs : ∀ Q : ℝ × ℝ → ℝ, IsDisc Q → ∀ q, Integrable fun z => Q (q, z) := fun Q hQ q =>
    (show Continuous fun z => Q (q, z) from hQ.1.comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.intro (isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun z hz => hQ.off fun h => hz h.2)
  rw [Measure.volume_eq_prod, integral_prod _ (by rw [← Measure.volume_eq_prod]; exact h2.integrable)]
  simp_rw [fun q => integral_eq_zero_of_hasDerivAt_of_integrable (hd q) (hs _ h2 q) (hs _ h1 q)]
  simp

theorem int_dq {Ψ Ψ' : ℝ × ℝ → ℝ} (h1 : IsDisc Ψ) (h2 : IsDisc Ψ') (hd : ∀ q z, HasDerivAt (fun q => Ψ (q, z)) (Ψ' (q, z)) q) :
    ∫ w, Ψ' w = 0 := by
  have hs : ∀ Q : ℝ × ℝ → ℝ, IsDisc Q → IsDisc (Q ∘ Prod.swap) := fun Q hQ =>
    ⟨hQ.1.comp continuous_swap, fun w hw => hQ.2 _ hw.symm⟩
  have := int_dz (hs _ h1) (hs _ h2) fun q z => hd z q
  rw [← this, Measure.volume_eq_prod]
  exact (integral_prod_swap (μ := volume) (ν := volume) Ψ').symm

/-- The derivative of a parametric integral over the square. -/
theorem deriv_param {G G' : ℝ → ℝ × ℝ → ℝ} (h1 : Continuous fun x : ℝ × (ℝ × ℝ) => G x.1 x.2) (h2 : Continuous fun x : ℝ × (ℝ × ℝ) => G' x.1 x.2)
    (h3 : ∀ x w, w ∉ sq → G x w = 0) (h4 : ∀ x w, w ∉ sq → G' x w = 0) (hd : ∀ x w, HasDerivAt (fun x => G x w) (G' x w) x) (x₀ : ℝ) :
    HasDerivAt (fun x => ∫ w, G x w) (∫ w, G' x₀ w) x₀ := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := x₀ - 1) (b := x₀ + 1)).prod isCompact_sq).exists_bound_of_continuousOn h2.continuousOn
  have hc : ∀ x, Continuous (G x) := fun x => h1.comp (by fun_prop : Continuous fun w : ℝ × ℝ => (x, w))
  have hi : Integrable (sq.indicator fun _ : ℝ × ℝ => C) :=
    (integrable_indicator_iff isCompact_sq.measurableSet).2 (integrableOn_const isCompact_sq.measure_lt_top.ne)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G) (F' := G') (bound := sq.indicator fun _ => C)
    (Icc_mem_nhds (by linarith : x₀ - 1 < x₀) (by linarith : x₀ < x₀ + 1)) (.of_forall fun x => (hc x).aestronglyMeasurable)
    ((hc x₀).integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_sq (h3 x₀)))
    (h2.comp (by fun_prop : Continuous fun w : ℝ × ℝ => (x₀, w))).aestronglyMeasurable (.of_forall fun w x hx => ?_) hi
    (.of_forall fun w x _ => hd x w)).2
  by_cases hw : w ∈ sq
  · rw [indicator_of_mem hw]; exact hC (x, w) ⟨hx, hw⟩
  · rw [indicator_of_notMem hw, h4 x w hw, norm_zero]

/-- A parametric integral of a smooth function over the square is smooth. -/
theorem contDiff_param {G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hG : ContDiff ℝ ∞ G) (h0 : ∀ x w, w ∉ sq → G (x, w) = 0) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ => ∫ w, G (x, w) := by
  have h1 := contDiffOn_convolution_right_with_param (μ := (volume : Measure (ℝ × ℝ))) (n := ⊤) (f := fun _ : ℝ × ℝ => (1 : ℝ))
    (ContinuousLinearMap.mul ℝ ℝ) (g := fun (x : ℝ × ℝ) (w : ℝ × ℝ) => G (x, w)) (s := univ) (k := sq) isOpen_univ isCompact_sq
    (fun x w _ hw => h0 x w hw) (locallyIntegrable_const _) hG.contDiffOn
  rw [univ_prod_univ, contDiffOn_univ] at h1
  have h2 := h1.comp (contDiff_id.prodMk contDiff_const : ContDiff ℝ ∞ fun x : ℝ × ℝ => (x, (0 : ℝ × ℝ)))
  refine (funext fun x => ?_ : (fun x : ℝ × ℝ => ∫ w, G (x, w)) = _) ▸ h2
  simp only [Function.comp_apply, convolution, ContinuousLinearMap.mul_apply', one_mul, zero_sub]
  exact (integral_neg_eq_self (fun w => G (x, w)) volume).symm

end HalfStrip.Tail
