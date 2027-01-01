/-
The forward half of "Completeness of Separation": the equations of a pair in the graph and in the adjoint graph, in the sense of distributions.
-/
import Separation.JointLim

namespace Separation.WeakEq

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim PhaseRule PhaseRule.LinearTest

variable {φ : ℝ × ℝ → ℝ} {m n lam c : ℝ}

lemma symm12 {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (p : ℝ × ℝ) : d2 (d1 F) p = d1 (d2 F) p := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) p := ((hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).differentiable (by simp)) p
  have h2 := (hF.contDiffAt (x := p)).isSymmSndFDerivAt (by simp)
  have h3 := h2.eq (0, 1) (1, 0)
  unfold d1 d2
  rw [fderiv_clm_apply h1 (differentiableAt_const _), fderiv_clm_apply h1 (differentiableAt_const _)]
  simpa using h3

lemma stripL_eq (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (p : ℝ × ℝ) : stripL m n lam c φ p = 2 * d1 (d2 φ) p + potential m n lam c p * φ p := by
  unfold stripL
  rw [show (fun s => deriv (fun t => φ (s, t)) p.2) = fun s => d2 φ (s, p.2) from funext fun s => (has_d2 hφ s p.2).deriv, (has_d1 (d2_smooth hφ) p.1 p.2).deriv]

lemma pot_im {p : ℝ × ℝ} (hp : p ∈ strip) : potential m n lam c p = 4 * (coeff m n lam (c ^ 2) (p.1 + p.2 * Complex.I)).im := by
  exact potential_eq (strip_sub hp)

lemma tst_sub (hφ : IsTst φ) : tsupport (fun p => (φ p : ℂ)) ⊆ strip :=
  (closure_mono fun p hp => by rw [Function.mem_support] at hp ⊢; exact fun h => hp (by simp [h])).trans hφ.sub

lemma stripL_cont (hφ : IsTst φ) : Continuous (stripL m n lam c φ) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) fun p : ℝ × ℝ => (φ p : ℂ) * (coeff m n lam (c ^ 2) (Cauchy.wc p) + 0) :=
    Wirt.cut_smooth (U := strip) (Complex.ofRealCLM.contDiff.comp hφ.smooth) (tst_sub hφ) fun p hp => Wirt.holo_smooth isOpen_Om differentiableOn_coeff (strip_sub hp)
  have h2 : Continuous fun p => 4 * ((φ p : ℂ) * (coeff m n lam (c ^ 2) (Cauchy.wc p) + 0)).im := continuous_const.mul (Complex.continuous_im.comp h1.continuous)
  have h3 : Continuous fun p => 2 * d1 (d2 φ) p + 4 * ((φ p : ℂ) * (coeff m n lam (c ^ 2) (Cauchy.wc p) + 0)).im := (continuous_const.mul (d1_smooth (d2_smooth hφ.smooth)).continuous).add h2
  refine h3.congr fun p => ?_
  rw [stripL_eq hφ.smooth]
  by_cases hp : p ∈ strip
  · rw [pot_im hp, Complex.im_ofReal_mul, add_zero]; unfold Cauchy.wc; ring
  · rw [image_eq_zero_of_notMem_tsupport fun h => hp (hφ.sub h)]; simp

lemma stripL_supp (hφ : IsTst φ) : HasCompactSupport (stripL m n lam c φ) := by
  refine HasCompactSupport.intro hφ.cpt.isCompact fun p hp => ?_
  rw [stripL_eq hφ.smooth, image_eq_zero_of_notMem_tsupport fun h => hp (d2_supp _ (d1_supp _ h)), image_eq_zero_of_notMem_tsupport hp]
  ring

/-- A test function belongs to the core. -/
lemma tst_core (hφ : IsTst φ) (cl : Prop) : IsCore cl φ := by
  have z : ∀ p, p ∉ strip → φ p = 0 := fun p hp => image_eq_zero_of_notMem_tsupport fun h => hp (hφ.sub h)
  have near : ∀ q : ℝ × ℝ, q ∉ strip → ∃ r > 0, ∀ p, dist p q < r → φ p = 0 := fun q hq => by
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.1 (isClosed_tsupport φ).isOpen_compl q fun h => hq (hφ.sub h)
    exact ⟨r, hr, fun p hp => image_eq_zero_of_notMem_tsupport (h hp)⟩
  refine ⟨hφ.smooth, ?_, ?_, fun t _ => z _ fun h => lt_irrefl (0 : ℝ) h.1, fun s _ => z _ fun h => lt_irrefl (0 : ℝ) h.2.1, fun _ s _ => z _ fun h => lt_irrefl Real.pi h.2.2⟩
  · obtain ⟨R, hR⟩ := hφ.cpt.isCompact.isBounded.subset_ball 0
    refine ⟨R, fun p _ hp => image_eq_zero_of_notMem_tsupport fun h => ?_⟩
    have h1 := mem_ball_zero_iff.1 (hR h)
    have h2 := (norm_fst_le p).trans_lt h1
    rw [Real.norm_eq_abs] at h2
    linarith [le_abs_self p.1]
  · obtain ⟨r, hr, h1⟩ := near (0, 0) fun h => lt_irrefl (0 : ℝ) h.1
    obtain ⟨r', hr', h2⟩ := near (0, Real.pi) fun h => lt_irrefl (0 : ℝ) h.1
    exact ⟨min r r', lt_min hr hr', fun p _ hp => hp.elim (fun h => h1 p (h.trans_le (min_le_left _ _))) fun h => h2 p (h.trans_le (min_le_right _ _))⟩

/-- Integration by parts, twice. -/
lemma parts {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hc : HasCompactSupport φ) : ∫ p, F p * d1 (d2 φ) p = ∫ p, d1 (d2 F) p * φ p := by
  have c1 : HasCompactSupport (d1 φ) := hc.mono' (subset_closure.trans (d1_supp φ))
  have c2 : HasCompactSupport (d2 φ) := hc.mono' (subset_closure.trans (d2_supp φ))
  have c12 : HasCompactSupport (d1 (d2 φ)) := c2.mono' (subset_closure.trans (d1_supp _))
  have I : ∀ {u v : ℝ × ℝ → ℝ}, Continuous u → Continuous v → HasCompactSupport v → Integrable fun p => u p * v p := fun hu hv h => (hu.mul hv).integrable_of_hasCompactSupport h.mul_left
  have df : ∀ {u : ℝ × ℝ → ℝ}, ContDiff ℝ (⊤ : ℕ∞) u → Differentiable ℝ u := fun hu => hu.differentiable (by simp)
  have e1 : ∫ p, F p * d1 (d2 φ) p = -∫ p, d1 F p * d2 φ p := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (I (d1_smooth hF).continuous (d2_smooth hφ).continuous c2) (I hF.continuous (d1_smooth (d2_smooth hφ)).continuous c12) (I hF.continuous (d2_smooth hφ).continuous c2) (fun p _ => df hF p) (fun p _ => df (d2_smooth hφ) p)
  have e2 : ∫ p, d1 F p * d2 φ p = -∫ p, d2 (d1 F) p * φ p := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (I (d2_smooth (d1_smooth hF)).continuous hφ.continuous hc) (I (d1_smooth hF).continuous (d2_smooth hφ).continuous c2) (I (d1_smooth hF).continuous hφ.continuous hc) (fun p _ => df (d1_smooth hF) p) (fun p _ => df hφ p)
  rw [e1, e2, neg_neg]
  exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; rw [symm12 hF])

end Separation.WeakEq
