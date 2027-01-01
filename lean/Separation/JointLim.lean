/-
The forward half of "Completeness of Separation": near each vector of the singular space there is a pair in the domain that solves the equations of the singular space (for `A* A`)
and is an eigenvector of the limit of `Q` in the sense of distributions.
-/
import Separation.TstPsi
import Separation.Joint
import Separation.Wirt
import PhaseRule.LinearTestGraph

namespace Separation.JointLim

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Op Separation.Cons Separation.Tst PhaseRule PhaseRule.LinearTest VolumeGap UniformGap

/-- A real test function on the strip. -/
structure IsTst (φ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ (⊤ : ℕ∞) φ
  cpt : HasCompactSupport φ
  sub : tsupport φ ⊆ strip

variable {φ : ℝ × ℝ → ℝ} {m n lam c : ℝ}

lemma strip_sub : strip ⊆ Cauchy.wc ⁻¹' Om := fun p hp => Rp_sub (by have h : 0 < p.1 := hp.1; simpa [Rp, Cauchy.wc] using h)

lemma aOp_cont (hφ : IsTst φ) : Continuous (aOp m n lam c φ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (φ p : ℂ) * (coeff m n lam (c ^ 2) (Cauchy.wc p) + 0) := by
    refine Wirt.cut_smooth (U := strip) (Complex.ofRealCLM.contDiff.comp hφ.smooth) ?_ fun p hp => Wirt.holo_smooth isOpen_Om differentiableOn_coeff (strip_sub hp)
    exact (closure_mono fun p hp => by rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])).trans hφ.sub
  have h2 : Continuous fun p => rc m n lam c p * φ p := by
    refine Continuous.congr (f := fun p => 4 * ((φ p : ℂ) * (coeff m n lam (c ^ 2) (Cauchy.wc p) + 0)).re) (continuous_const.mul (Complex.continuous_re.comp h1.continuous)) fun p => ?_
    simp only [Complex.re_ofReal_mul, add_zero]
    unfold rc Cauchy.wc; ring
  exact (((d1_smooth (d1_smooth hφ.smooth)).continuous.sub (d2_smooth (d2_smooth hφ.smooth)).continuous).sub h2).add (continuous_const.mul hφ.smooth.continuous)

lemma d1_supp (u : ℝ × ℝ → ℝ) : tsupport (d1 u) ⊆ tsupport u := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport u)
  by_contra h
  exact hp (by unfold d1; rw [show fderiv ℝ u p = 0 by by_contra hne; exact h (support_fderiv_subset ℝ hne)]; rfl)
lemma d2_supp (u : ℝ × ℝ → ℝ) : tsupport (d2 u) ⊆ tsupport u := by
  refine closure_minimal (fun p hp => ?_) (isClosed_tsupport u)
  by_contra h
  exact hp (by unfold d2; rw [show fderiv ℝ u p = 0 by by_contra hne; exact h (support_fderiv_subset ℝ hne)]; rfl)

lemma aOp_supp (hφ : IsTst φ) : HasCompactSupport (aOp m n lam c φ) := by
  refine HasCompactSupport.intro hφ.cpt.isCompact fun p hp => ?_
  unfold aOp
  rw [image_eq_zero_of_notMem_tsupport fun h => hp (d1_supp _ (d1_supp _ h)), image_eq_zero_of_notMem_tsupport fun h => hp (d2_supp _ (d2_supp _ h)), image_eq_zero_of_notMem_tsupport hp]
  ring

/-- The class of a continuous function with compact support. -/
lemma exists_cls {g : ℝ × ℝ → ℝ} (h1 : Continuous g) (h2 : HasCompactSupport g) : ∃ q : H, q =ᵐ[volume.restrict strip] g :=
  ⟨(h1.memLp_of_hasCompactSupport h2).toLp g, MemLp.coeFn_toLp _⟩

/-- A nonzero vector is seen by a test function. -/
lemma exists_tst {x : H} (hx : x ≠ 0) : ∃ φ, IsTst φ ∧ ∫ p in strip, x p * φ p ≠ 0 := by
  by_contra! h
  refine hx (Lp.ext (EventuallyEq.trans ?_ (Lp.coeFn_zero _ _ _).symm))
  have h1 : LocallyIntegrableOn x strip := fun p hp => by
    have := ((Lp.memLp x).locallyIntegrable (by norm_num)) p
    rw [IntegrableAtFilter] at this ⊢
    obtain ⟨s, hs, h3⟩ := this
    refine ⟨s ∩ strip, inter_mem (mem_nhdsWithin_of_mem_nhds hs) self_mem_nhdsWithin, ?_⟩
    rw [IntegrableOn, Measure.restrict_restrict' Tst.isOpen_strip.measurableSet] at h3
    exact h3
  have h2 := Tst.isOpen_strip.ae_eq_zero_of_integral_contDiff_smul_eq_zero h1 fun g g1 g2 g3 => by
    have h4 := h g ⟨g1, g2, g3⟩
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [image_eq_zero_of_notMem_tsupport fun h => hp (g3 h), mul_zero]] at h4
    rw [← h4]; exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  exact (ae_restrict_iff' Tst.isOpen_strip.measurableSet).2 h2

/-- `Q` on one colour, in the inner product. -/
lemma inner_q {S o₂ o₃ o₄ o₅ : ℕ} {b : Bool} {ξ : ℤ × ℤ → ℝ} {μ : ℝ} (h : ∀ p ∈ gridSite S o₂ o₃ o₄ o₅, isSource S p = b → Grid.qOp S o₂ o₃ o₄ o₅ ξ p = μ * ξ p) (η : ℤ × ℤ → ℝ) :
    inner ℝ (stepCls S (gridSite S o₂ o₃ o₄ o₅) b ξ) (stepCls S (gridSite S o₂ o₃ o₄ o₅) b (Grid.qOp S o₂ o₃ o₄ o₅ η)) =
      μ * inner ℝ (stepCls S (gridSite S o₂ o₃ o₄ o₅) b ξ) (stepCls S (gridSite S o₂ o₃ o₄ o₅) b η) := by
  have e : ∀ ζ : ℤ × ℤ → ℝ, Joint.res S o₂ o₃ o₄ o₅ b (Grid.qOp S o₂ o₃ o₄ o₅ ζ) = Joint.qL S o₂ o₃ o₄ o₅ b (Joint.res S o₂ o₃ o₄ o₅ b ζ) := fun ζ => by
    ext p
    exact (Joint.qOp_congr (fun q h1 h2 => Joint.ext_res h1 h2) (Finset.mem_filter.1 p.2).2).symm
  have e2 : Joint.res S o₂ o₃ o₄ o₅ b (Grid.qOp S o₂ o₃ o₄ o₅ ξ) = μ • Joint.res S o₂ o₃ o₄ o₅ b ξ := by
    ext p
    exact h p.1 (Finset.mem_filter.1 p.2).1 (Finset.mem_filter.1 p.2).2
  rw [← Joint.em_res, ← Joint.em_res, ← Joint.em_res, LinearIsometry.inner_map_map, LinearIsometry.inner_map_map, e, ← Joint.qL_symm, ← e, e2, real_inner_smul_left]

lemma inner_sc {S : ℕ} {o : Fin 4 → ℕ} {b : Bool} {ξ : ℤ × ℤ → ℝ} {μ : ℝ}
    (h : ∀ p ∈ gridSite S (o 0) (o 1) (o 2) (o 3), isSource S p = b → Grid.qOp S (o 0) (o 1) (o 2) (o 3) ξ p = μ * ξ p) (ψ : ℝ × ℝ → ℝ) :
    inner ℝ (stepCls S (gridSite S (o 0) (o 1) (o 2) (o 3)) b ξ) (stepCls S (gridSite S (o 0) (o 1) (o 2) (o 3)) b (qSc S o m n ψ)) =
      (8 / pairSum (o 0) (o 1) ^ 2 * μ - sh (HalfStrip.Sampling.kk S) (pairSum (o 0) (o 1)) (pairSum (o 2) (o 3)) m n) *
        inner ℝ (stepCls S (gridSite S (o 0) (o 1) (o 2) (o 3)) b ξ) (stepCls S (gridSite S (o 0) (o 1) (o 2) (o 3)) b (samp S ψ)) := by
  have e : qSc S o m n ψ = (8 / pairSum (o 0) (o 1) ^ 2) • Grid.qOp S (o 0) (o 1) (o 2) (o 3) (samp S ψ) -
      sh (HalfStrip.Sampling.kk S) (pairSum (o 0) (o 1)) (pairSum (o 2) (o 3)) m n • samp S ψ := by
    funext p; rfl
  rw [e, map_sub, map_smul, map_smul, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_q h]
  ring

end Separation.JointLim
