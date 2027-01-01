/-
The forward half of "Completeness of Separation", regularity: rules for the derivative `∂_w` and the equation of a cut-off solution with a source.
-/
import Separation.Cauchy
import PhaseRule.LinearTestSol

namespace Separation.Wirt

open MeasureTheory Set Filter Topology Complex Separation.Cauchy PhaseRule.LinearTest

variable {u v : ℝ × ℝ → ℂ} {p : ℝ × ℝ}

lemma pd_congr (h : u =ᶠ[𝓝 p] v) : pd u p = pd v p := by unfold pd; rw [h.fderiv_eq]

lemma pd_add (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) : pd (fun x => u x + v x) p = pd u p + pd v p := by
  unfold pd; rw [fderiv_fun_add hu hv]; simp only [add_apply]; ring

lemma pd_sub (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) : pd (fun x => u x - v x) p = pd u p - pd v p := by
  unfold pd; rw [fderiv_fun_sub hu hv]; simp only [sub_apply]; ring

lemma pd_mul (hu : DifferentiableAt ℝ u p) (hv : DifferentiableAt ℝ v p) : pd (fun x => u x * v x) p = pd u p * v p + u p * pd v p := by
  unfold pd; rw [fderiv_fun_mul hu hv]; simp only [add_apply, smul_apply, smul_eq_mul]; ring

lemma pd_const (a : ℂ) : pd (fun _ => a) p = 0 := by unfold pd; simp

lemma hasFDerivAt_wc (p : ℝ × ℝ) : HasFDerivAt wc (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℝ) + (I : ℂ) • ofRealCLM.comp (ContinuousLinearMap.snd ℝ ℝ ℝ)) p := by
  have h1 := (ofRealCLM.hasFDerivAt (x := p.1)).comp p hasFDerivAt_fst
  have h2 := ((ofRealCLM.hasFDerivAt (x := p.2)).comp p hasFDerivAt_snd).const_mul I
  refine (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun q => ?_)
  simp [wc, mul_comm]

lemma wc_smooth : ContDiff ℝ (⊤ : ℕ∞) wc := by unfold wc; exact (ofRealCLM.contDiff.comp contDiff_fst).add ((ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)

/-- A holomorphic function of the complex coordinate. -/
lemma holo {f : ℂ → ℂ} {f' : ℂ} (h : HasDerivAt f f' (wc p)) : DifferentiableAt ℝ (fun q => f (wc q)) p ∧ pd (fun q => f (wc q)) p = f' := by
  have h1 := (h.hasFDerivAt.restrictScalars ℝ).comp p (hasFDerivAt_wc p)
  refine ⟨h1.differentiableAt, ?_⟩
  unfold pd
  have h2 : fderiv ℝ (fun q => f (wc q)) p = _ := h1.fderiv
  rw [h2]
  simp
  linear_combination (-f' / 2) * I_sq

lemma holo_smooth {f : ℂ → ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (h : DifferentiableOn ℂ f Ω) (hp : wc p ∈ Ω) : ContDiffAt ℝ (⊤ : ℕ∞) (fun q => f (wc q)) p :=
  (((h.contDiffOn (n := (⊤ : ℕ∞)) hΩ).contDiffAt (hΩ.mem_nhds hp)).restrict_scalars ℝ).comp p wc_smooth.contDiffAt

/-- `∂_w` of a smooth function. -/
lemma pd_smooth (hu : ContDiffAt ℝ (⊤ : ℕ∞) u p) : ContDiffAt ℝ (⊤ : ℕ∞) (pd u) p := by
  have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ u) p := hu.fderiv_right (by simp)
  unfold pd
  exact ((h1.clm_apply contDiffAt_const).sub (contDiffAt_const.mul (h1.clm_apply contDiffAt_const))).div_const 2

lemma pd_supp : tsupport (pd u) ⊆ tsupport u := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport u)
  by_contra h
  refine hp ?_
  have : fderiv ℝ u p = 0 := by by_contra hne; exact h (support_fderiv_subset ℝ hne)
  unfold pd; rw [this]; simp

/-- A product with a function that is smooth on the support of the other one. -/
lemma cut_smooth {η : ℝ × ℝ → ℂ} {U : Set (ℝ × ℝ)} (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hs : tsupport η ⊆ U) (hv : ∀ p ∈ U, ContDiffAt ℝ (⊤ : ℕ∞) v p) :
    ContDiff ℝ (⊤ : ℕ∞) fun p => η p * v p := by
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases h : p ∈ tsupport η
  · exact hη.contDiffAt.mul (hv p (hs h))
  · refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds h] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]

/-- **The cut-off solution.** `Φ = f₂ T(f₁ χ) - f₁ T(f₂ χ)` solves `Φ'' = q Φ + χ`. -/
theorem source {Ω : Set ℂ} (hΩ : IsOpen Ω) {q f₁ f₂ : ℂ → ℂ} (h1 : Sol Ω q f₁) (h2 : Sol Ω q f₂) (hw : ∀ w ∈ Ω, wr f₁ f₂ w = 1) {η χ C₁ C₂ : ℝ × ℝ → ℂ}
    (hη : ContDiff ℝ (⊤ : ℕ∞) η) (hC1 : ContDiff ℝ (⊤ : ℕ∞) C₁) (hC2 : ContDiff ℝ (⊤ : ℕ∞) C₂)
    (e1 : ∀ p, pd C₁ p = f₁ (wc p) * χ p) (e2 : ∀ p, pd C₂ p = f₂ (wc p) * χ p) (hs : ∀ p, η p * χ p = χ p) (hp : wc p ∈ Ω) :
    pd (pd fun p => η p * (f₂ (wc p) * C₁ p - f₁ (wc p) * C₂ p)) p - q (wc p) * (η p * (f₂ (wc p) * C₁ p - f₁ (wc p) * C₂ p)) =
      (pd (pd η) p * f₂ (wc p) + 2 * pd η p * deriv f₂ (wc p)) * C₁ p - (pd (pd η) p * f₁ (wc p) + 2 * pd η p * deriv f₁ (wc p)) * C₂ p + χ p := by
  have dη : ∀ p, DifferentiableAt ℝ η p := fun p => (hη.differentiable (by simp)).differentiableAt
  have dη' : ∀ p, DifferentiableAt ℝ (pd η) p := fun p => (pd_smooth hη.contDiffAt).differentiableAt (by simp)
  have dC1 : ∀ p, DifferentiableAt ℝ C₁ p := fun p => (hC1.differentiable (by simp)).differentiableAt
  have dC2 : ∀ p, DifferentiableAt ℝ C₂ p := fun p => (hC2.differentiable (by simp)).differentiableAt
  have H1 := fun p (hp : wc p ∈ Ω) => holo (h1.hasDerivAt hΩ hp)
  have H2 := fun p (hp : wc p ∈ Ω) => holo (h2.hasDerivAt hΩ hp)
  have H1' := fun p (hp : wc p ∈ Ω) => holo (h1.hasDerivAt' hΩ hp)
  have H2' := fun p (hp : wc p ∈ Ω) => holo (h2.hasDerivAt' hΩ hp)
  -- the first derivative
  have a1 : ∀ p, wc p ∈ Ω → pd (fun p => η p * (f₂ (wc p) * C₁ p - f₁ (wc p) * C₂ p)) p =
      pd η p * (f₂ (wc p) * C₁ p - f₁ (wc p) * C₂ p) + η p * (deriv f₂ (wc p) * C₁ p - deriv f₁ (wc p) * C₂ p) := fun p hp => by
    rw [pd_mul (dη p) (((H2 p hp).1.fun_mul (dC1 p)).fun_sub ((H1 p hp).1.fun_mul (dC2 p))), pd_sub ((H2 p hp).1.fun_mul (dC1 p)) ((H1 p hp).1.fun_mul (dC2 p)),
      pd_mul (H2 p hp).1 (dC1 p), pd_mul (H1 p hp).1 (dC2 p), (H1 p hp).2, (H2 p hp).2, e1, e2]
    ring
  have hev : ∀ᶠ p' in 𝓝 p, wc p' ∈ Ω := continuous_wc.continuousAt.eventually (hΩ.mem_nhds hp)
  rw [pd_congr (hev.mono a1)]
  have d1 := ((H2 p hp).1.fun_mul (dC1 p)).fun_sub ((H1 p hp).1.fun_mul (dC2 p))
  have d2 := ((H2' p hp).1.fun_mul (dC1 p)).fun_sub ((H1' p hp).1.fun_mul (dC2 p))
  rw [pd_add ((dη' p).fun_mul d1) ((dη p).fun_mul d2), pd_mul (dη' p) d1, pd_mul (dη p) d2, pd_sub ((H2 p hp).1.fun_mul (dC1 p)) ((H1 p hp).1.fun_mul (dC2 p)),
    pd_sub ((H2' p hp).1.fun_mul (dC1 p)) ((H1' p hp).1.fun_mul (dC2 p)), pd_mul (H2 p hp).1 (dC1 p), pd_mul (H1 p hp).1 (dC2 p), pd_mul (H2' p hp).1 (dC1 p),
    pd_mul (H1' p hp).1 (dC2 p), (H1 p hp).2, (H2 p hp).2, (H1' p hp).2, (H2' p hp).2, e1, e2]
  have h3 := hw _ hp
  unfold wr at h3
  linear_combination (η p * χ p) * h3 + hs p

end Separation.Wirt
