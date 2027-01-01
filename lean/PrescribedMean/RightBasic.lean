/-
The right end, part 1: test functions give vectors of the range of `H`, zero modes are orthogonal to them, and the pairing of a zero mode with a function of `s` is
the pairing of its mean.
-/
import PrescribedMean.Defs

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The measure of the cylinder. -/
noncomputable abbrev μc : Measure (ℝ × ℝ) := volume.restrict (cyl univ)

theorem measurableSet_cyl : MeasurableSet (cyl univ) := MeasurableSet.univ.prod measurableSet_Ioo

theorem μc_eq : μc = (volume : Measure ℝ).prod (volume.restrict (Ioo 0 Real.pi)) := by
  rw [μc, cyl, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem memLp_of_box {f : ℝ × ℝ → ℝ} (hf : Continuous f) {S : ℝ} (h0 : ∀ p ∈ cyl univ, S < |p.1| → f p = 0) : MemLp f 2 μc := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := -S) (b := S)).prod (isCompact_Icc (a := 0) (b := Real.pi))).exists_bound_of_continuousOn hf.continuousOn
  have hm : MemLp ((Icc (-S) S ×ˢ univ).indicator fun _ : ℝ × ℝ => max C 0) 2 μc := by
    refine memLp_indicator_const 2 (measurableSet_Icc.prod MeasurableSet.univ).nullMeasurableSet _ (Or.inr ?_)
    rw [μc_eq, Measure.prod_prod]
    exact ENNReal.mul_ne_top (by simp) (by simp)
  refine hm.mono hf.aestronglyMeasurable ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_))
  by_cases h : S < |p.1|
  · rw [h0 p hp h, norm_zero]; exact norm_nonneg _
  · have h' : p.1 ∈ Icc (-S) S := abs_le.1 (not_lt.1 h)
    rw [indicator_of_mem (show p ∈ Icc (-S) S ×ˢ univ from ⟨h', mem_univ _⟩), Real.norm_of_nonneg (le_max_right _ _)]
    exact (hC p ⟨h', Ioo_subset_Icc_self hp.2⟩).trans (le_max_left _ _)

theorem continuous_rightV (lam : ℤ) : Continuous (rightV lam) := by unfold rightV; fun_prop

theorem contDiff_rightV (lam : ℤ) : ContDiff ℝ ∞ (rightV lam) := by unfold rightV; fun_prop

/-- The mixed derivative as a derivative on the plane. -/
theorem mixed_eq {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    deriv (fun s => deriv (fun t => F (s, t)) p.2) p.1 = fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) := by
  have h1 : ∀ s t, deriv (fun t => F (s, t)) t = fderiv ℝ F (s, t) (0, 1) := fun s t =>
    ((hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).deriv
  have h2 : ContDiff ℝ ∞ fun q => fderiv ℝ F q (0, 1) := (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  simp only [h1]
  exact ((h2.differentiable (by simp) (p.1, p.2)).hasFDerivAt.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

theorem continuous_endOp (lam : ℤ) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) : Continuous (endOp (rightV lam) F) := by
  have h2 : ContDiff ℝ ∞ fun q => fderiv ℝ F q (0, 1) := (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h3 : ContDiff ℝ ∞ fun p => fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) := (h2.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have : endOp (rightV lam) F = fun p => 2 * fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) + rightV lam p * F p := by
    funext p; rw [endOp, mixed_eq hF]
  rw [this]
  exact (continuous_const.mul h3.continuous).add ((continuous_rightV lam).mul hF.continuous)

theorem endOp_zero (lam : ℤ) {F : ℝ × ℝ → ℝ} {S : ℝ} (h0 : ∀ s, ∀ t ∈ Icc 0 Real.pi, S ≤ |s| → F (s, t) = 0) {p : ℝ × ℝ} (hp : p ∈ cyl univ) (h : S < |p.1|) :
    endOp (rightV lam) F p = 0 := by
  have h1 : ∀ᶠ s in 𝓝 p.1, deriv (fun t => F (s, t)) p.2 = 0 := by
    filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds h] with s hs
    have : (fun t => F (s, t)) =ᶠ[𝓝 p.2] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds hp.2.1 hp.2.2] with t ht using h0 s t (Ioo_subset_Icc_self ht) (le_of_lt hs)
    rw [this.deriv_eq, deriv_const]
  have h2 : (fun s => deriv (fun t => F (s, t)) p.2) =ᶠ[𝓝 p.1] fun _ => 0 := h1
  rw [endOp, h2.deriv_eq, deriv_const, show F p = 0 from h0 p.1 p.2 (Ioo_subset_Icc_self hp.2) h.le]; ring

theorem memLp_core {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsRightCore closed F) : MemLp F 2 μc := by
  obtain ⟨h1, ⟨S, h2⟩, -⟩ := hF
  exact memLp_of_box h1.continuous fun p hp h => h2 p.1 p.2 (Ioo_subset_Icc_self hp.2) h.le

theorem memLp_endOp (lam : ℤ) {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsRightCore closed F) : MemLp (endOp (rightV lam) F) 2 μc := by
  obtain ⟨h1, ⟨S, h2⟩, -⟩ := hF
  exact memLp_of_box (continuous_endOp lam h1) fun p hp h => endOp_zero lam h2 hp h

/-- The images of test functions are in the range. -/
theorem toLp_mem (lam : ℤ) {F : ℝ × ℝ → ℝ} (hF : IsRightCore (Even lam) F) :
    (memLp_endOp lam hF).toLp _ ∈ (rightGraph lam).map (LinearMap.snd ℝ (Cyl univ) (Cyl univ)) := by
  refine ⟨((memLp_core hF).toLp _, (memLp_endOp lam hF).toLp _), ?_, rfl⟩
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨F, hF, (memLp_core hF).coeFn_toLp, (memLp_endOp lam hF).coeFn_toLp⟩)

theorem inner_eq (Z W : Cyl univ) : inner ℝ Z W = ∫ p, Z p * W p ∂μc := by
  rw [L2.inner_def]; exact integral_congr_ae (Eventually.of_forall fun p => by simp [mul_comm])

/-- Zero modes are orthogonal to `H F`. -/
theorem zeroMode_orth {lam : ℤ} {Z : Cyl univ} (hZ : Z ∈ zeroModes (rightGraph lam)) {F : ℝ × ℝ → ℝ} (hF : IsRightCore (Even lam) F) :
    ∫ p, Z p * endOp (rightV lam) F p ∂μc = 0 := by
  have h := Submodule.inner_left_of_mem_orthogonal (toLp_mem lam hF) hZ
  rw [inner_eq] at h
  rw [← h]
  refine integral_congr_ae ?_
  filter_upwards [(memLp_endOp lam hF).coeFn_toLp] with p hp
  rw [hp]

/-- A vector orthogonal to all `H F` is a zero mode. -/
theorem mem_zeroModes {lam : ℤ} {Z : Cyl univ} (hZ : ∀ F, IsRightCore (Even lam) F → ∫ p, Z p * endOp (rightV lam) F p ∂μc = 0) : Z ∈ zeroModes (rightGraph lam) := by
  rw [zeroModes, Submodule.mem_orthogonal]
  rintro _ ⟨⟨F, G⟩, hFG, rfl⟩
  have hc : IsClosed {q : Cyl univ × Cyl univ | inner ℝ q.2 Z = 0} := isClosed_eq (by fun_prop) continuous_const
  let N : Submodule ℝ (Cyl univ × Cyl univ) :=
    { carrier := {q | inner ℝ q.2 Z = 0}
      add_mem' := fun {a b} ha hb => by simp only [mem_ofPred_eq, Prod.snd_add, inner_add_left] at *; rw [ha, hb, add_zero]
      zero_mem' := by simp
      smul_mem' := fun c a ha => by simp only [mem_ofPred_eq, Prod.smul_snd, real_inner_smul_left] at *; rw [ha, mul_zero] }
  have hN : endGraph univ (rightV lam) (IsRightCore (Even lam)) ≤ N := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hc
    rintro q ⟨F, hF, -, h2⟩
    show inner ℝ q.2 Z = 0
    rw [real_inner_comm, inner_eq, ← hZ F hF]
    refine integral_congr_ae ?_
    filter_upwards [h2] with p hp
    rw [hp]
  exact hN hFG

theorem memLp_fst {φ : ℝ → ℝ} (hφ : MemLp φ 2 volume) : MemLp (fun p : ℝ × ℝ => φ p.1) 2 μc := by
  rw [μc_eq]; exact hφ.comp_fst _

/-- The pairing of `Z` with a function of `s` is the pairing of the mean. -/
theorem pair_mean {K : Set ℝ} {Z : Cyl univ} {h : Rad K} (hm : IsMean K Z h) {φ : ℝ → ℝ} (hφ : MemLp φ 2 volume) (h0 : ∀ s ∉ K, φ s = 0) :
    ∫ p, Z p * (φ p.1 / √Real.pi) ∂μc = ∫ s in K, h s * φ s := by
  have hi : Integrable (fun p => Z p * (φ p.1 / √Real.pi)) μc := by
    have := (Lp.memLp Z).integrable_mul ((memLp_fst hφ).const_mul (√Real.pi)⁻¹)
    refine this.congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  rw [μc_eq] at hi ⊢
  rw [integral_prod _ hi, ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K) (fun s hs => by simp [h0 s hs])]
  refine integral_congr_ae ?_
  filter_upwards [hm] with s hs
  rw [hs, ← integral_div, ← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  show _ = _ / _ * _
  ring

theorem enorm_eq (Z : Cyl univ) : ‖Z‖ₑ = eLpNorm Z 2 μc := Lp.enorm_def Z

/-- Cauchy's inequality. -/
theorem abs_pair_le (Z : Cyl univ) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 μc) : |∫ p, Z p * f p ∂μc| ≤ ‖Z‖ * √(∫ p, f p ^ 2 ∂μc) := by
  have h1 : ∫ p, Z p * f p ∂μc = inner ℝ Z (hf.toLp f) := by
    rw [inner_eq]; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp]
  have h2 : ‖hf.toLp f‖ = √(∫ p, f p ^ 2 ∂μc) := by
    rw [@norm_eq_sqrt_real_inner, inner_eq]; congr 1; refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp]; ring
  rw [h1, ← h2]; exact abs_real_inner_le_norm _ _

end PrescribedMean.Right
