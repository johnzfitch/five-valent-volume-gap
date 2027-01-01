/-
The forward half of "Completeness of Separation": the two weak equations of a joint limit, and the two Hermitian matrices.
-/
import Separation.WeakK

namespace Separation.WeakEq

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim PhaseRule PhaseRule.LinearTest Separation.Cauchy Separation.Wirt ComplexConjugate

variable {φ : ℝ × ℝ → ℝ} {m n lam c : ℝ} {E : ℂ}

/-- `∂_w` and the reflection. -/
lemma pd_rf {u : ℝ × ℝ → ℂ} {p : ℝ × ℝ} (hu : DifferentiableAt ℝ u (rf p)) : pd (fun q => conj (u (rf q))) p = conj (pd u (rf p)) := by
  have h1 : HasFDerivAt rf ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) p := hasFDerivAt_fst.prodMk hasFDerivAt_snd.fun_neg
  have h2 := (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt (x := u (rf p))).comp p (hu.hasFDerivAt.comp p h1)
  unfold pd
  rw [show fderiv ℝ (fun q => conj (u (rf q))) p = _ from h2.fderiv]
  have h3 : fderiv ℝ u (rf p) (0, -1) = -fderiv ℝ u (rf p) (0, 1) := by rw [← map_neg]; simp
  simp [h3]
  rw [show conj (2 : ℂ) = 2 from map_ofNat _ 2]

/-- The equation on the strip. -/
theorem weak_up {k : H} {α μ : ℝ} (h1 : ∀ φ, IsTst φ → ∫ p in strip, k p * stripL m n lam c φ p = α * ∫ p in strip, k p * φ p)
    (h2 : ∀ φ, IsTst φ → ∫ p in strip, k p * aOp m n lam c φ p = μ * ∫ p in strip, k p * φ p) (hE : 4 * E = ((μ - c0 m n lam c : ℝ) : ℂ) - Complex.I * α) :
    Rep.Weak m n lam (c ^ 2) E strip k :=
  weak_of_real strip_sub (loc_of_memLp Tst.isOpen_strip (Lp.memLp k)) fun φ a1 a2 a3 => by
    have hφ : IsTst φ := ⟨a1, a2, a3⟩
    rw [← real_eq hφ (h1 φ hφ) (h2 φ hφ) hE]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun h => hp (tst_sub hφ (pd_supp (pd_supp h))), image_eq_zero_of_notMem_tsupport fun h => hp (a3 h)]; simp

/-- The equation on the lower strip. -/
theorem weak_down {k : H} {α μ : ℝ} (h1 : ∀ φ, IsTst φ → ∫ p in strip, k p * stripL m n lam c φ p = α * ∫ p in strip, k p * φ p)
    (h2 : ∀ φ, IsTst φ → ∫ p in strip, k p * aOp m n lam c φ p = μ * ∫ p in strip, k p * φ p) (hE : 4 * E = ((μ - c0 m n lam c : ℝ) : ℂ) + Complex.I * α) :
    Rep.Weak m n lam (c ^ 2) E lstrip fun p => k (rf p) := by
  have hE' : 4 * conj E = ((μ - c0 m n lam c : ℝ) : ℂ) - Complex.I * α := by
    have := congrArg conj hE
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I, map_ofNat] at this
    rw [this]; ring
  refine weak_of_real lstrip_sub (loc_of_memLp isOpen_lstrip ((Lp.memLp k).comp_measurePreserving rf_mps)) fun φ a1 a2 a3 => ?_
  have hφ : IsTst fun p => φ (rf p) := by
    refine ⟨a1.comp (by unfold rf; fun_prop), a2.comp_homeomorph (Homeomorph.mk ⟨rf, rf, rf_rf, rf_rf⟩ rf_cont rf_cont), fun p hp => ?_⟩
    have h3 : rf p ∈ tsupport φ := tsupport_comp_subset_preimage φ rf_cont hp
    have h4 := a3 h3
    unfold lstrip at h4
    rwa [mem_preimage, rf_rf] at h4
  have h3 := real_eq hφ (h1 _ hφ) (h2 _ hφ) hE'
  have h4 : ∫ p in strip, (k p : ℂ) * (pd (pd fun p => (φ (rf p) : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + conj E) * φ (rf p)) =
      ∫ p, (k p : ℂ) * (pd (pd fun p => (φ (rf p) : ℂ)) p - (coeff m n lam (c ^ 2) (wc p) + conj E) * φ (rf p)) := by
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => ?_
    rw [image_eq_zero_of_notMem_tsupport fun h => hp (tst_sub hφ (pd_supp (pd_supp h))), image_eq_zero_of_notMem_tsupport (f := fun p => φ (rf p)) fun h => hp (hφ.sub h)]; simp
  rw [h4] at h3
  have h5 := congrArg conj h3
  rw [← integral_conj, map_zero] at h5
  rw [← h5, ← rf_mp.integral_comp rf_emb]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  dsimp only
  have b1 : ContDiff ℝ (⊤ : ℕ∞) fun p => (φ (rf p) : ℂ) := Complex.ofRealCLM.contDiff.comp hφ.smooth
  have b2 : ContDiff ℝ (⊤ : ℕ∞) (pd fun p => (φ (rf p) : ℂ)) := contDiff_iff_contDiffAt.2 fun p => pd_smooth b1.contDiffAt
  have e1 : (fun p => (φ p : ℂ)) = fun p => conj ((fun p => (φ (rf p) : ℂ)) (rf p)) := by funext p; simp
  have e2 : (pd fun p => (φ p : ℂ)) = fun p => conj ((pd fun p => (φ (rf p) : ℂ)) (rf p)) := by
    funext p; rw [e1, pd_rf ((b1.differentiable (by simp)) _)]
  rw [e2, pd_rf ((b2.differentiable (by simp)) _), rf_rf, wc_rf, coeff_conj]
  simp

end Separation.WeakEq
