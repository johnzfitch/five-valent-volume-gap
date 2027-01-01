/-
Test functions with compact support in the open half-strip: integration by parts against them, and the closability of `ℒ`.
-/
import HalfStrip.Cells
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Calculus.ContDiff.Basic

namespace HalfStrip.Op

open MeasureTheory Set Filter Topology
open scoped ContDiff

lemma isOpen_strip : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo

/-- Smooth with compact support in the open half-strip. -/
structure IsInner (φ : ℝ × ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  compact : HasCompactSupport φ
  subset : tsupport φ ⊆ strip

lemma IsInner.zero {φ : ℝ × ℝ → ℝ} (h : IsInner φ) {p : ℝ × ℝ} (hp : p ∉ strip) : φ p = 0 :=
  image_eq_zero_of_notMem_tsupport fun h' => hp (h.subset h')

/-- The derivative in the direction `v`. -/
noncomputable def dv (v : ℝ × ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p v

lemma dv_smooth {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (v : ℝ × ℝ) : ContDiff ℝ ∞ (dv v F) :=
  (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

lemma dv_compact {F : ℝ × ℝ → ℝ} (h : HasCompactSupport F) (v : ℝ × ℝ) : HasCompactSupport (dv v F) := h.fderiv_apply ℝ v

lemma stripL_eq {F : ℝ × ℝ → ℝ} (h : ContDiff ℝ ∞ F) (m n lam c : ℝ) (p : ℝ × ℝ) :
    stripL m n lam c F p = 2 * dv (1, 0) (dv (0, 1) F) p + potential m n lam c p * F p := by
  have h1 : ∀ s, deriv (fun t => F (s, t)) p.2 = dv (0, 1) F (s, p.2) := fun s => by
    have h2 : HasFDerivAt F (fderiv ℝ F (s, p.2)) (s, p.2) := (h.differentiable (by simp) _).hasFDerivAt
    exact (h2.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 s).prodMk (hasDerivAt_id p.2))).deriv
  have h3 : deriv (fun s => dv (0, 1) F (s, p.2)) p.1 = dv (1, 0) (dv (0, 1) F) p := by
    have h2 : HasFDerivAt (dv (0, 1) F) (fderiv ℝ (dv (0, 1) F) (p.1, p.2)) (p.1, p.2) :=
      ((dv_smooth h _).differentiable (by simp) _).hasFDerivAt
    exact (h2.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  unfold stripL
  simp only [h1, h3]

lemma potential_continuousAt (m n lam c : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : ContinuousAt (potential m n lam c) p := by
  have h1 : 1 < Real.cosh p.1 := Real.one_lt_cosh.2 (ne_of_gt hp.1)
  have h2 : (Real.cosh p.1 - Real.cos p.2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Real.cos_le_one p.2])
  have h3 : (Real.cosh p.1 + Real.cos p.2) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [Real.neg_one_le_cos p.2])
  unfold potential
  fun_prop (disch := assumption)

lemma potential_mul (m n lam c : ℝ) {φ : ℝ × ℝ → ℝ} (h : IsInner φ) :
    Continuous (fun p => potential m n lam c p * φ p) ∧ HasCompactSupport (fun p => potential m n lam c p * φ p) := by
  refine ⟨continuous_of_tsupport fun x hx => ?_, h.compact.mul_left⟩
  have h1 : x ∈ tsupport φ := tsupport_mul_subset_right hx
  exact (potential_continuousAt m n lam c (h.subset h1)).mul h.smooth.continuous.continuousAt

lemma stripL_inner (m n lam c : ℝ) {φ : ℝ × ℝ → ℝ} (h : IsInner φ) : MemLp (stripL m n lam c φ) 2 (volume.restrict strip) := by
  have e : stripL m n lam c φ = fun p => 2 * dv (1, 0) (dv (0, 1) φ) p + potential m n lam c p * φ p :=
    funext fun p => stripL_eq h.smooth m n lam c p
  obtain ⟨h1, h2⟩ := potential_mul m n lam c h
  rw [e]
  exact (((dv_smooth (dv_smooth h.smooth _) _).continuous.const_mul 2).add h1).memLp_of_hasCompactSupport
    ((dv_compact (dv_compact h.compact _) _).mul_left.add h2) |>.restrict _

lemma inner_memLp {φ : ℝ × ℝ → ℝ} (h : IsInner φ) : MemLp φ 2 (volume.restrict strip) :=
  (h.smooth.continuous.memLp_of_hasCompactSupport h.compact).restrict _

/-- The adjoint expression, with the derivatives in the other order. -/
noncomputable def adj (m n lam c : ℝ) (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * dv (0, 1) (dv (1, 0) φ) p + potential m n lam c p * φ p

lemma adj_memLp (m n lam c : ℝ) {φ : ℝ × ℝ → ℝ} (h : IsInner φ) : MemLp (adj m n lam c φ) 2 (volume.restrict strip) := by
  obtain ⟨h1, h2⟩ := potential_mul m n lam c h
  exact (((dv_smooth (dv_smooth h.smooth _) _).continuous.const_mul 2).add h1).memLp_of_hasCompactSupport
    ((dv_compact (dv_compact h.compact _) _).mul_left.add h2) |>.restrict _

/-- Two integrations by parts. -/
lemma parts {F φ : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (v w : ℝ × ℝ) :
    ∫ p, φ p * dv v (dv w F) p = ∫ p, dv w (dv v φ) p * F p := by
  have hi : ∀ {f g : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → HasCompactSupport f → Integrable fun p => f p * g p :=
    fun hf hg hc => (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_right
  have hd : ∀ {f : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ∀ x, DifferentiableAt ℝ f x := fun hf x => hf.differentiable (by simp) x
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := φ) (g := dv w F) (v := v)
    (hi (dv_smooth h v) (dv_smooth hF w) (dv_compact hc v)) (hi h (dv_smooth (dv_smooth hF w) v) hc) (hi h (dv_smooth hF w) hc)
    (fun x _ => hd h x) fun x _ => hd (dv_smooth hF w) x
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (f := dv v φ) (g := F) (v := w)
    (hi (dv_smooth (dv_smooth h v) w) hF (dv_compact (dv_compact hc v) w)) (hi (dv_smooth h v) (dv_smooth hF w) (dv_compact hc v))
    (hi (dv_smooth h v) hF (dv_compact hc v)) (fun x _ => hd (dv_smooth h v) x) fun x _ => hd hF x
  refine h1.trans ?_
  change -∫ p, dv v φ p * fderiv ℝ F p w = _
  rw [h2, neg_neg]
  rfl

/-- The pairing of `ℒ F` with a test function of compact support. -/
theorem pairing (m n lam c : ℝ) {F φ : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (h : IsInner φ) :
    ∫ p in strip, φ p * stripL m n lam c F p = ∫ p in strip, adj m n lam c φ p * F p := by
  obtain ⟨h1, h2⟩ := potential_mul m n lam c h
  have hd : ∀ v, ∀ p ∉ strip, dv v φ p = 0 := fun v p hp => by
    have : p ∉ tsupport φ := fun h' => hp (h.subset h')
    unfold dv
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) this]; rfl
  have hdd : ∀ v w, ∀ p ∉ strip, dv w (dv v φ) p = 0 := fun v w p hp => by
    have : p ∉ tsupport (dv v φ) := fun h' => hp (h.subset (tsupport_fderiv_apply_subset ℝ v h'))
    unfold dv at this ⊢
    rw [fderiv_of_notMem_tsupport (𝕜 := ℝ) this]; rfl
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by rw [h.zero hp, zero_mul],
    setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp => by unfold adj; rw [hdd _ _ p hp, h.zero hp]; ring]
  have hV : Integrable fun p => potential m n lam c p * φ p * F p :=
    (h1.mul hF.continuous).integrable_of_hasCompactSupport h2.mul_right
  have i1 : Integrable fun p => φ p * dv (1, 0) (dv (0, 1) F) p :=
    (h.smooth.continuous.mul (dv_smooth (dv_smooth hF _) _).continuous).integrable_of_hasCompactSupport h.compact.mul_right
  have i2 : Integrable fun p => dv (0, 1) (dv (1, 0) φ) p * F p :=
    ((dv_smooth (dv_smooth h.smooth _) _).continuous.mul hF.continuous).integrable_of_hasCompactSupport
      (dv_compact (dv_compact h.compact _) _).mul_right
  have e1 : (fun p => φ p * stripL m n lam c F p) =
      fun p => 2 * (φ p * dv (1, 0) (dv (0, 1) F) p) + potential m n lam c p * φ p * F p := by
    funext p; rw [stripL_eq hF]; ring
  have e2 : (fun p => adj m n lam c φ p * F p) =
      fun p => 2 * (dv (0, 1) (dv (1, 0) φ) p * F p) + potential m n lam c p * φ p * F p := by
    funext p; unfold adj; ring
  rw [e1, e2, integral_add (i1.const_mul 2) hV, integral_add (i2.const_mul 2) hV, integral_const_mul, integral_const_mul,
    parts hF h.smooth h.compact]

/-- The pairing passes to the closed graph. -/
theorem graph_pairing {m n lam c : ℝ} {closed : Prop} {q : H × H} (hq : q ∈ stripGraph m n lam c closed) {φ : ℝ × ℝ → ℝ} (h : IsInner φ) :
    inner ℝ ((inner_memLp h).toLp φ) q.2 = inner ℝ ((adj_memLp m n lam c h).toLp (adj m n lam c φ)) q.1 := by
  let P : Submodule ℝ (H × H) := LinearMap.ker (((innerSL ℝ ((inner_memLp h).toLp φ)).comp (ContinuousLinearMap.snd ℝ H H) -
    (innerSL ℝ ((adj_memLp m n lam c h).toLp (adj m n lam c φ))).comp (ContinuousLinearMap.fst ℝ H H) : H × H →L[ℝ] ℝ) : H × H →ₗ[ℝ] ℝ)
  have hP : ∀ q, q ∈ P ↔ inner ℝ ((inner_memLp h).toLp φ) q.2 = inner ℝ ((adj_memLp m n lam c h).toLp (adj m n lam c φ)) q.1 :=
    fun q => by rw [← sub_eq_zero]; rfl
  have hc : IsClosed (P : Set (H × H)) := ContinuousLinearMap.isClosed_ker _
  refine (hP q).1 (Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hc hq)
  rintro p ⟨F, hF, h1, h2⟩
  refine (hP p).2 ?_
  rw [L2.inner_def, L2.inner_def]
  refine Eq.trans ?_ ((pairing m n lam c hF.1 h).trans ?_)
  · refine integral_congr_ae ?_
    filter_upwards [(inner_memLp h).coeFn_toLp, h2] with x a1 a2
    rw [a1, a2]; simp [mul_comm]
  · refine integral_congr_ae ?_
    filter_upwards [(adj_memLp m n lam c h).coeFn_toLp, h1] with x a1 a2
    rw [a1, a2]; simp [mul_comm]

theorem stripGraph_closable' (m n lam c : ℝ) (closed : Prop) {g : H} (hg : ((0 : H), g) ∈ stripGraph m n lam c closed) : g = 0 := by
  have h1 : ∀ᵐ x ∂(volume : Measure (ℝ × ℝ)), x ∈ strip → g x = 0 := by
    refine isOpen_strip.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun φ h1 h2 h3 => ?_
    · exact locallyIntegrableOn_of_locallyIntegrable_restrict ((Lp.memLp g).locallyIntegrable (by norm_num))
    · have h : IsInner φ := ⟨h1, h2, h3⟩
      have h4 := graph_pairing hg h
      rw [inner_zero_right, L2.inner_def] at h4
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := strip) fun p hp => by rw [h.zero hp, zero_smul], ← h4]
      refine integral_congr_ae ?_
      filter_upwards [(inner_memLp h).coeFn_toLp] with x a1
      rw [a1]; simp [mul_comm]
  exact (Lp.eq_zero_iff_ae_eq_zero).2 ((ae_restrict_iff' isOpen_strip.measurableSet).2 h1)

end HalfStrip.Op
