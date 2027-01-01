/-
The forward half of "Completeness of Separation", the free wall `t = π`: the even part is constant on it.
-/
import Separation.WallsTwo
import Separation.FreeOne

namespace Separation.Free

open MeasureTheory Set Filter Topology HalfStrip Separation.Tst Separation.JointLim Separation.WeakEq Separation.Walls PhaseRule PhaseRule.LinearTest Separation.Rep Separation.Cauchy Separation.Ext Matrix

variable {m n lam c σ δ : ℝ} {E : ℂ} {F : Fin 2 → ℂ → ℂ} {x y : H} {a : ℝ → ℝ} {C : Matrix (Fin 2) (Fin 2) ℂ}

/-- The test function. -/
noncomputable def tf (a : ℝ → ℝ) (δ : ℝ) (p : ℝ × ℝ) : ℝ := a p.1 * psi δ p.2

lemma tf_smooth (ha : ContDiff ℝ (⊤ : ℕ∞) a) (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (tf a δ) := (ha.comp contDiff_fst).mul ((psi_smooth δ).comp contDiff_snd)

lemma tf_core (ha : ContDiff ℝ (⊤ : ℕ∞) a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ Ioi 0) (hδ : 0 < δ) (h1 : δ < 1) : IsCore False (tf a δ) := by
  have h0 : (0 : ℝ) ∉ tsupport a := fun h => lt_irrefl (0 : ℝ) (hs h)
  obtain ⟨r, hr, hb⟩ := Metric.isOpen_iff.1 (isClosed_tsupport a).isOpen_compl 0 h0
  obtain ⟨s₀, hs0⟩ := hc.isCompact.bddAbove
  have a0 : a 0 = 0 := image_eq_zero_of_notMem_tsupport h0
  refine ⟨tf_smooth ha δ, ⟨s₀ + 1, fun p _ h => ?_⟩, ⟨r, hr, fun p _ h => ?_⟩, fun t _ => ?_, fun s _ => ?_, fun h => h.elim⟩
  · unfold tf; rw [image_eq_zero_of_notMem_tsupport (f := a) fun hp => by linarith [hs0 hp], zero_mul]
  · have : dist p.1 0 < r := by
      rcases h with h | h
      · exact (le_max_left _ _).trans_lt h
      · exact (le_max_left _ _).trans_lt h
    unfold tf; rw [image_eq_zero_of_notMem_tsupport (hb this), zero_mul]
  · unfold tf; rw [a0, zero_mul]
  · unfold tf; rw [psi_low hδ (by linarith [Real.pi_gt_three]), mul_zero]

/-- The potential for all `s > 0`. -/
noncomputable def vv (m n lam c : ℝ) (p : ℝ × ℝ) : ℝ := 4 * (coeff m n lam (c ^ 2) (wc p)).im

lemma wc_half {p : ℝ × ℝ} (h : p ∈ Prod.fst ⁻¹' Ioi (0 : ℝ)) : wc p ∈ Om := Rp_sub (by have h : 0 < p.1 := h; simpa [Rp, wc] using h)

lemma vv_cont : ContinuousOn (vv m n lam c) (Prod.fst ⁻¹' Ioi 0) := by
  have h : ContinuousOn (fun w => coeff m n lam (c ^ 2) w + 0) Om := differentiableOn_coeff.continuousOn
  have h2 := h.comp continuous_wc.continuousOn (fun p hp => wc_half hp)
  refine ((continuousOn_const (c := (4 : ℝ))).mul (Complex.continuous_im.comp_continuousOn h2)).congr fun p _ => ?_
  simp only [add_zero, vv]; rfl

lemma ends_cont (hF : Basis m n lam (c ^ 2) E F) (C : Matrix (Fin 2) (Fin 2) ℂ) : ContinuousOn (even C F) (Prod.fst ⁻¹' Ioi 0) ∧ ContinuousOn (odd C F) (Prod.fst ⁻¹' Ioi 0) := by
  have h1 : ∀ p ∈ Prod.fst ⁻¹' Ioi (0 : ℝ), ContinuousAt (fun p => (fm C F (wc p)).re) p := fun p hp => re_at hF C (wc_half hp)
  have h2 : ∀ p ∈ Prod.fst ⁻¹' Ioi (0 : ℝ), ContinuousAt (fun p => (fm C F (wc (rf p))).re) p := fun p hp => (h1 (rf p) hp).comp (f := rf) rf_cont.continuousAt
  exact ⟨fun p hp => (((h2 p hp).add (h1 p hp)).div_const 2).continuousWithinAt, fun p hp => (((h2 p hp).sub (h1 p hp)).div_const 2).continuousWithinAt⟩

lemma tf_strip (ha : ContDiff ℝ (⊤ : ℕ∞) a) {p : ℝ × ℝ} (hp : p ∈ strip) : stripL m n lam c (tf a δ) p = deriv a p.1 * (2 * deriv (psi δ) p.2) + a p.1 * vv m n lam c p * psi δ p.2 := by
  have h1 : (fun s => deriv (fun t => tf a δ (s, t)) p.2) = fun s => a s * deriv (psi δ) p.2 := by
    funext s; exact (((psi_smooth δ).differentiable (by simp)) p.2).hasDerivAt.const_mul (a s) |>.deriv
  unfold stripL
  rw [h1, ((ha.differentiable (by simp)) p.1).hasDerivAt.mul_const _ |>.deriv, pot_im hp]
  unfold vv tf wc; ring

lemma cpt_prod {g : ℝ × ℝ → ℝ} (hc : HasCompactSupport a) (δ : ℝ) (h : ∀ p, p.1 ∉ tsupport a ∨ p.2 ∉ Icc (Real.pi - δ) (Real.pi + 2) → g p = 0) : HasCompactSupport g :=
  HasCompactSupport.intro (hc.isCompact.prod (isCompact_Icc (a := Real.pi - δ) (b := Real.pi + 2))) fun p hp => h p (not_and_or.1 hp)

lemma psi_out (hδ : 0 < δ) {t : ℝ} (ht : t ∉ Icc (Real.pi - δ) (Real.pi + 2)) : psi δ t = 0 ∧ deriv (psi δ) t = 0 := by
  have h : ∀ t ∉ Icc (Real.pi - δ) (Real.pi + 2), psi δ t = 0 := fun t ht => by
    by_cases h : t ≤ Real.pi - δ
    · exact psi_low hδ h
    · exact psi_high (by by_contra h2; exact ht ⟨(not_le.1 h).le, (not_le.1 h2).le⟩)
  refine ⟨h t ht, ?_⟩
  have : psi δ =ᶠ[𝓝 t] fun _ => 0 := by filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds ht] with x hx using h x hx
  rw [this.deriv_eq, deriv_const]

/-- The relation for the test functions that do not vanish at the free wall. -/
theorem wall_rel (hσ : 0 < σ) (hx : ∀ᵐ p, p ∈ strip → x p = odd C F p) (hy : ∀ᵐ p, p ∈ strip → σ⁻¹ * y p = even C F p)
    (ha : ∀ p ∈ stripGraph m n lam c False, inner ℝ p.2 y = σ ^ 2 * inner ℝ p.1 x) (h1 : ContDiff ℝ (⊤ : ℕ∞) a) (hc : HasCompactSupport a) (hs : tsupport a ⊆ Ioi 0) (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∫ p in strip, (deriv a p.1 * (2 * even C F p) * deriv (psi δ) p.2 + a p.1 * (vv m n lam c p * even C F p - σ * odd C F p) * psi δ p.2) = 0 := by
  have cg : Continuous fun p : ℝ × ℝ => deriv a p.1 * (2 * deriv (psi δ) p.2) + a p.1 * vv m n lam c p * psi δ p.2 :=
    (((h1.continuous_deriv (by simp)).comp continuous_fst).mul (continuous_const.mul (((psi_smooth δ).continuous_deriv (by simp)).comp continuous_snd))).add
      ((cut_cont h1.continuous hs continuous_fst vv_cont).mul ((psi_smooth δ).continuous.comp continuous_snd))
  have ts : tsupport (deriv a) ⊆ tsupport a := closure_minimal support_deriv_subset (isClosed_tsupport a)
  have sg : HasCompactSupport fun p : ℝ × ℝ => deriv a p.1 * (2 * deriv (psi δ) p.2) + a p.1 * vv m n lam c p * psi δ p.2 := cpt_prod hc δ fun p hp => by
    rcases hp with hp | hp
    · rw [image_eq_zero_of_notMem_tsupport hp, image_eq_zero_of_notMem_tsupport fun h => hp (ts h)]; ring
    · rw [(psi_out hδ hp).1, (psi_out hδ hp).2]; ring
  have sf : HasCompactSupport (tf a δ) := cpt_prod hc δ fun p hp => by
    rcases hp with hp | hp
    · unfold tf; rw [image_eq_zero_of_notMem_tsupport hp, zero_mul]
    · unfold tf; rw [(psi_out hδ hp).1, mul_zero]
  obtain ⟨q₀, e0⟩ := exists_cls (tf_smooth h1 δ).continuous sf
  obtain ⟨q₁, e1⟩ := exists_cls cg sg
  have mem : (q₀, q₁) ∈ stripGraph m n lam c False := Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨tf a δ, tf_core h1 hc hs hδ hδ1, e0, by
    filter_upwards [e1, ae_restrict_mem Tst.isOpen_strip.measurableSet] with p e hp
    rw [e, tf_strip h1 hp]⟩)
  have r := ha _ mem
  dsimp only at r
  rw [real_inner_comm, real_inner_comm x q₀, inner_eq y q₁ EventuallyEq.rfl e1, inner_eq x q₀ EventuallyEq.rfl e0, ← integral_const_mul] at r
  have i1 := int_mul y cg sg
  have i2 : IntegrableOn (fun p => σ ^ 2 * (x p * tf a δ p)) strip := (int_mul x (tf_smooth h1 δ).continuous sf).const_mul _
  have r2 : ∫ p in strip, (y p * (deriv a p.1 * (2 * deriv (psi δ) p.2) + a p.1 * vv m n lam c p * psi δ p.2) - σ ^ 2 * (x p * tf a δ p)) = 0 := by
    rw [integral_sub i1 i2, r, sub_self]
  have r3 := congrArg (fun z => σ⁻¹ * z) r2
  simp only [mul_zero, ← integral_const_mul] at r3
  rw [← r3]
  refine integral_congr_ae ?_
  filter_upwards [(ae_restrict_iff' Tst.isOpen_strip.measurableSet).2 hx, (ae_restrict_iff' Tst.isOpen_strip.measurableSet).2 hy] with p e2 e3
  rw [← e2, ← e3]
  unfold tf
  field_simp; ring

end Separation.Free
