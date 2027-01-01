/-
"Which Wave at Zero?" (`masses.tex`), uniqueness of the waves, part 2: test functions `η(y) a(t)`.
-/
import ZeroWaves.WaveReg

namespace ZeroWaves.Wall

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Rg ZeroWaves.Fun ZeroWaves.LeftC
open scoped ContDiff

variable {E : End}

theorem pot_cont (E : End) : ContinuousOn E.pot (E.rad ×ˢ Icc 0 Real.pi) := by
  cases E with
  | left m dn =>
    intro p hp
    have h0 : (0 : ℝ) < p.1 := hp.1
    refine (HalfStrip.Corner.continuousAt_potential ⟨h0.le, hp.2⟩ (fun h => ?_) fun h => ?_).continuousWithinAt
    all_goals rw [h] at h0; exact lt_irrefl _ h0
  | right lam => exact (Right.continuous_rightV lam).continuousOn

/-- A radial test function with support in `(c, d)`. -/
structure Tst (E : End) (η : ℝ → ℝ) (c d : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ η
  lt : c < d
  mem : c ∈ E.rad
  zero : ∀ y, y ∉ Ioo c d → η y = 0

namespace Tst
variable {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d)
include h

theorem hd (y : ℝ) : HasDerivAt η (deriv η y) y := (h.smooth.differentiable (by simp) y).hasDerivAt
theorem cd : Continuous (deriv η) := h.smooth.continuous_deriv (by simp)

theorem dz {y : ℝ} (hy : y ∉ Icc c d) : deriv η y = 0 := by
  have h1 : η =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with x hx using h.zero x fun h2 => hx (Ioo_subset_Icc_self h2)
  rw [h1.deriv_eq, deriv_const]

theorem sub : Icc c d ⊆ E.rad := fun _ hy => rad_up h.mem hy.1

theorem reg {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) : Reg E.rad (fun p => η p.1 * a p.2) (fun p => deriv η p.1 * a p.2) (fun p => η p.1 * deriv a p.2) (fun p => deriv η p.1 * deriv a p.2) := by
  have c1 := h.smooth.continuous
  have c2 := h.cd
  have c3 := ha.continuous
  have c4 : Continuous (deriv a) := ha.continuous_deriv (by simp)
  have da : ∀ t, HasDerivAt a (deriv a t) t := fun t => (ha.differentiable (by simp) t).hasDerivAt
  exact ⟨by fun_prop, by fun_prop, by fun_prop, by fun_prop, fun y _ t _ => (h.hd y).mul_const (a t), fun y _ t _ => (h.hd y).mul_const (deriv a t),
    fun y _ t _ => (da t).const_mul (η y), fun y _ t _ => (da t).const_mul (deriv η y)⟩
end Tst

theorem box_ae (c d : ℝ) : (Icc c d ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] Icc c d ×ˢ Icc 0 Real.pi := by
  rw [Measure.volume_eq_prod]
  exact Measure.set_prod_ae_eq (ae_eq_refl _) Ioo_ae_eq_Icc

/-- An integral over the strip of a function with support in a box. -/
theorem to_box {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d) {f : ℝ × ℝ → ℝ} (hf : ∀ p ∈ cyl E.rad, p.1 ∉ Icc c d → f p = 0) :
    ∫ p in cyl E.rad, f p = ∫ p in Icc c d ×ˢ Icc 0 Real.pi, f p := by
  rw [← setIntegral_congr_set (box_ae c d)]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (CutW.meas E) (prod_mono h.sub le_rfl) fun x hx => hf x hx.1 fun h1 => hx.2 ⟨h1, hx.1.2⟩

theorem memLp_box {c d : ℝ} (hc : c ∈ E.rad) {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (E.rad ×ˢ Icc 0 Real.pi)) (h0 : ∀ p ∈ cyl E.rad, p.1 ∉ Icc c d → f p = 0) :
    MemLp f 2 (volume.restrict (cyl E.rad)) := by
  have hs : Icc c d ×ˢ Icc 0 Real.pi ⊆ E.rad ×ˢ Icc 0 Real.pi := prod_mono (fun _ hy => rad_up hc hy.1) le_rfl
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := c) (b := d)).prod (isCompact_Icc (a := 0) (b := Real.pi))).exists_bound_of_continuousOn (hf.mono hs)
  obtain ⟨hA, hAf⟩ := Close.band_meas c d
  have h1 : MemLp ((Icc c d ×ˢ Ioo 0 Real.pi).indicator fun _ => |M|) 2 (volume.restrict (cyl E.rad)) :=
    memLp_indicator_const 2 hA.nullMeasurableSet _ (Or.inr (ne_top_of_le_ne_top hAf (Measure.restrict_apply_le _ _)))
  refine h1.mono ((hf.mono (prod_mono le_rfl Ioo_subset_Icc_self)).aestronglyMeasurable (CutW.meas E)) ((ae_restrict_iff' (CutW.meas E)).2 (Eventually.of_forall fun p hp => ?_))
  by_cases h2 : p.1 ∈ Icc c d
  · rw [indicator_of_mem (show p ∈ Icc c d ×ˢ Ioo 0 Real.pi from ⟨h2, hp.2⟩), Real.norm_eq_abs |M|, abs_abs]
    exact (hM p ⟨h2, Ioo_subset_Icc_self hp.2⟩).trans (le_abs_self M)
  · rw [h0 p hp h2]; simp

/-- **Green's identity**, with the test function on the right. -/
theorem green {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d) {b : ℝ → ℝ} (hb : ContDiff ℝ ∞ b) {A Ay At Ayt : ℝ × ℝ → ℝ} (hA : Reg E.rad A Ay At Ayt) :
    ∫ p in cyl E.rad, (Ayt p * (η p.1 * b p.2) - A p * (deriv η p.1 * deriv b p.2)) = ∫ y in c..d, η y * (Ay (y, Real.pi) * b Real.pi - Ay (y, 0) * b 0) := by
  have hc : η c = 0 := h.zero c fun h1 => lt_irrefl _ h1.1
  have hd : η d = 0 := h.zero d fun h1 => lt_irrefl _ h1.2
  rw [to_box h fun p _ h1 => by rw [h.zero p.1 fun h2 => h1 (Ioo_subset_Icc_self h2), h.dz h1]; ring,
    hA.parts (h.reg hb) h.lt.le h.sub fun t _ => by simp [hc, hd]]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only; ring

/-- **Green's identity**, with the test function on the left. -/
theorem green' {η : ℝ → ℝ} {c d : ℝ} (h : Tst E η c d) {a : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) {B By Bt Byt : ℝ × ℝ → ℝ} (hB : Reg E.rad B By Bt Byt) :
    ∫ p in cyl E.rad, ((deriv η p.1 * deriv a p.2) * B p - (η p.1 * a p.2) * Byt p) = -∫ y in c..d, η y * (a Real.pi * By (y, Real.pi) - a 0 * By (y, 0)) := by
  have hc : η c = 0 := h.zero c fun h1 => lt_irrefl _ h1.1
  have hd : η d = 0 := h.zero d fun h1 => lt_irrefl _ h1.2
  rw [to_box h fun p _ h1 => by rw [h.zero p.1 fun h2 => h1 (Ioo_subset_Icc_self h2), h.dz h1]; ring,
    (h.reg ha).parts hB h.lt.le h.sub fun t _ => by simp [hc, hd]]
  have hp0 := Real.pi_pos.le
  have hW : ∀ t ∈ Icc 0 Real.pi, ContinuousOn (fun y => By (y, t)) (Icc c d) := fun t ht => hB.cy.comp (by fun_prop) fun y hy => ⟨h.sub hy, ht⟩
  have m1 : (0 : ℝ) ∈ Icc 0 Real.pi := ⟨le_rfl, hp0⟩
  have m2 : Real.pi ∈ Icc 0 Real.pi := ⟨hp0, le_rfl⟩
  have key := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := c) (b := d) (u := η) (u' := deriv η) (v := fun y => a Real.pi * B (y, Real.pi) - a 0 * B (y, 0))
    (v' := fun y => a Real.pi * By (y, Real.pi) - a 0 * By (y, 0)) (fun y _ => h.hd y) (fun y hy => by
      rw [uIcc_of_le h.lt.le] at hy
      exact ((hB.dy y (h.sub hy) _ m2).const_mul _).sub ((hB.dy y (h.sub hy) _ m1).const_mul _)) (h.cd.intervalIntegrable _ _)
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le h.lt.le]; exact ((hW _ m2).const_smul (a Real.pi)).sub ((hW _ m1).const_smul (a 0))))
  rw [key, hc, hd, zero_mul, zero_mul, sub_zero, zero_sub, neg_neg]
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only; ring

/-- A continuous function without pairing with test functions is zero. -/
theorem fund {g : ℝ → ℝ} (hg : ContinuousOn g E.rad) (h : ∀ η c d, Tst E η c d → ∫ y in c..d, η y * g y = 0) : ∀ y ∈ E.rad, g y = 0 := by
  have hO := rad_open E
  have h1 := hO.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (hg.locallyIntegrableOn hO.measurableSet) fun η h1 h2 h3 => by
    obtain ⟨c, d, hc, hcd, hs⟩ : ∃ c d, c ∈ E.rad ∧ c < d ∧ tsupport η ⊆ Ioo c d := by
      rcases (tsupport η).eq_empty_or_nonempty with h4 | h4
      · exact ⟨1, 2, rad_pos one_pos, by norm_num, by rw [h4]; exact empty_subset _⟩
      · have h5 := h3 (h2.isCompact.sInf_mem h4)
        obtain ⟨ε, hε, h6⟩ := Metric.isOpen_iff.1 hO _ h5
        refine ⟨sInf (tsupport η) - ε / 2, sSup (tsupport η) + 1, h6 (by rw [Metric.mem_ball, Real.dist_eq]; rw [show sInf (tsupport η) - ε / 2 - sInf (tsupport η) = -(ε / 2) by ring, abs_neg, abs_of_pos (by positivity)]; linarith), ?_, fun x hx => ?_⟩
        · obtain ⟨x, hx⟩ := h4; have := csInf_le h2.isCompact.bddBelow hx; have := le_csSup h2.isCompact.bddAbove hx; linarith
        · exact ⟨by linarith [csInf_le h2.isCompact.bddBelow hx], by linarith [le_csSup h2.isCompact.bddAbove hx]⟩
    have hz : ∀ y, y ∉ Ioo c d → η y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hs h)
    have := h η c d ⟨h1, hcd, hc, hz⟩
    rw [intervalIntegral.integral_of_le hcd.le, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => by rw [hz y fun h => hy (Ioo_subset_Ioc_self h), zero_mul]] at this
    exact this
  have h2 : g =ᵐ[volume.restrict E.rad] fun _ => 0 := (ae_restrict_iff' hO.measurableSet).2 h1
  exact fun y hy => Measure.eqOn_open_of_ae_eq h2 hO hg continuousOn_const hy

end ZeroWaves.Wall
