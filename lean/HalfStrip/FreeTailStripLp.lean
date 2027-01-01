/-
Functions with values in `L²(ℝ)`: measurability in parameters, and the class of an integral. For the means in Section 3 of
`HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTail

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Complex `L²(ℝ)`. -/
abbrev LC : Type := Lp ℂ 2 (volume : Measure ℝ)

instance : SecondCountableTopology LC :=
  haveI : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  inferInstance

open Classical in
/-- The class of a function, or zero if the function is not square integrable. -/
noncomputable def cls (G : ℝ → ℂ) : LC := if h : MemLp G 2 volume then h.toLp G else 0

theorem coe_cls {G : ℝ → ℂ} (h : MemLp G 2 volume) : cls G =ᵐ[volume] G := by
  rw [cls, dite_eq_left h]; exact h.coeFn_toLp

theorem cls_eq {G : ℝ → ℂ} (h : MemLp G 2 volume) {A : LC} (hA : A =ᵐ[volume] G) : cls G = A := Lp.ext ((coe_cls h).trans hA.symm)

theorem cls_coe (A : LC) : cls A = A := cls_eq (Lp.memLp A) (ae_eq_refl _)

theorem sq_eLpNorm {G : ℝ → ℂ} (h : AEStronglyMeasurable G volume) : eLpNorm G 2 volume ^ 2 = ∫⁻ U, ‖G U‖ₑ ^ 2 := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) h]
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  simp

theorem sq_enorm (A : LC) : ‖A‖ₑ ^ 2 = ∫⁻ U, ‖A U‖ₑ ^ 2 := by
  rw [Lp.enorm_def, sq_eLpNorm (Lp.aestronglyMeasurable A)]

theorem memLp_iff_sq {G : ℝ → ℂ} (h : AEStronglyMeasurable G volume) : MemLp G 2 volume ↔ ∫⁻ U, ‖G U‖ₑ ^ 2 < ⊤ := by
  rw [← sq_eLpNorm h]
  exact ⟨fun h => ENNReal.pow_lt_top h.eLpNorm_lt_top, fun h => memLp_iff.2 <| lt_top_iff_ne_top.2 fun h' => by simp [h'] at h⟩

section Param

variable {α : Type*} [MeasurableSpace α]

theorem measurableSet_memLp {G : α → ℝ → ℂ} (hG : Measurable (Function.uncurry G)) : MeasurableSet {a | MemLp (G a) 2 volume} := by
  have h1 : Measurable fun a => ∫⁻ U, ‖G a U‖ₑ ^ 2 := Measurable.lintegral_prod_right' (f := fun p : α × ℝ => ‖G p.1 p.2‖ₑ ^ 2) (hG.enorm.pow_const 2)
  have h2 : {a | MemLp (G a) 2 volume} = {a | ∫⁻ U, ‖G a U‖ₑ ^ 2 < ⊤} := by
    ext a; exact memLp_iff_sq (hG.comp measurable_prodMk_left).aestronglyMeasurable
  rw [h2]; exact measurableSet_lt h1 measurable_const

/-- A map into a separable metric space is measurable if the distances to all points are. -/
theorem measurable_of_edist {E : Type*} [EMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] {f : α → E}
    (h : ∀ x, Measurable fun a => edist (f a) x) : Measurable f := by
  refine measurable_of_isClosed fun F hF => ?_
  obtain ⟨D, hD, hDc, hDd⟩ := (TopologicalSpace.IsSeparable.of_separableSpace F).exists_countable_dense_subset
  have h1 : f ⁻¹' F = {a | Metric.infEDist (f a) D = 0} := by
    ext a
    rw [mem_ofPred_eq, ← Metric.mem_closure_iff_infEDist_zero]
    exact ⟨fun h => hDd h, fun h => hF.closure_subset_iff.2 hD h⟩
  rw [h1]
  exact measurableSet_eq_fun (Measurable.biInf D hDc fun x _ => h x) measurable_const

/-- The class of a function with a parameter is strongly measurable in the parameter. -/
theorem stronglyMeasurable_cls {G : α → ℝ → ℂ} (hG : Measurable (Function.uncurry G)) : StronglyMeasurable fun a => cls (G a) := by
  classical
  borelize LC
  refine Measurable.stronglyMeasurable (measurable_of_edist fun x => ?_)
  have hx : Measurable x := (Lp.stronglyMeasurable x).measurable
  have h1 : Measurable fun a => (∫⁻ U, ‖G a U - x U‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
    refine (Measurable.lintegral_prod_right' (f := fun p : α × ℝ => ‖G p.1 p.2 - x p.2‖ₑ ^ 2) ?_).pow_const _
    exact (hG.sub (hx.comp measurable_snd)).enorm.pow_const 2
  have h2 : (fun a => edist (cls (G a)) x) = fun a => if MemLp (G a) 2 volume then (∫⁻ U, ‖G a U - x U‖ₑ ^ 2) ^ (1 / 2 : ℝ) else ‖x‖ₑ := by
    ext a
    split_ifs with h
    · have h3 : ∫⁻ U, ‖G a U - x U‖ₑ ^ 2 = ‖cls (G a) - x‖ₑ ^ 2 := by
        rw [sq_enorm]
        refine lintegral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (cls (G a)) x, coe_cls h] with U e1 e2
        rw [e1, Pi.sub_apply, e2]
      rw [h3, edist_eq_enorm_sub, ← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
    · rw [cls, dite_eq_right h, edist_eq_enorm_sub, zero_sub, enorm_neg]
  rw [h2]
  exact Measurable.ite (measurableSet_memLp hG) h1 measurable_const

theorem memLp_mul {a : ℝ → ℂ} (ha : Measurable a) {M : ℝ} (hM : ∀ ξ, ‖a ξ‖ ≤ M) (A : LC) : MemLp (fun ξ => a ξ * A ξ) 2 volume :=
  (Lp.memLp A).of_le_mul (c := M) (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable A))
    (.of_forall fun ξ => by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _))

/-- The product with a bounded symbol that depends on a parameter. -/
theorem stronglyMeasurable_mul {a : α → ℝ → ℂ} (ha : Measurable (Function.uncurry a)) {M : ℝ} (hM : ∀ b ξ, ‖a b ξ‖ ≤ M)
    {X : α → LC} (hX : StronglyMeasurable X) : StronglyMeasurable fun b => cls fun ξ => a b ξ * X b ξ := by
  borelize LC
  have ha' : ∀ b, Measurable (a b) := fun b => ha.comp measurable_prodMk_left
  have h1 : StronglyMeasurable (Function.uncurry fun (x : LC) (b : α) => cls fun ξ => a b ξ * x ξ) := by
    refine stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable (fun b => ?_) fun x => ?_
    · refine LipschitzWith.continuous (K := ⟨max M 0, le_max_right _ _⟩) (LipschitzWith.of_dist_le_mul fun x y => ?_)
      rw [dist_eq_norm, dist_eq_norm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [Lp.coeFn_sub (cls fun ξ => a b ξ * x ξ) (cls fun ξ => a b ξ * y ξ), Lp.coeFn_sub x y, coe_cls (memLp_mul (ha' b) (hM b) x),
        coe_cls (memLp_mul (ha' b) (hM b) y)] with ξ e1 e2 e3 e4
      rw [e1, e2, Pi.sub_apply, Pi.sub_apply, e3, e4, ← mul_sub, norm_mul]
      exact mul_le_mul_of_nonneg_right ((hM b ξ).trans (le_max_left _ _)) (norm_nonneg _)
    · exact stronglyMeasurable_cls (G := fun b ξ => a b ξ * x ξ) (ha.mul ((Lp.stronglyMeasurable x).measurable.comp measurable_snd))
  exact h1.comp_measurable (hX.measurable.prodMk measurable_id)

/-- The class of an integral is the integral of the classes. -/
theorem coe_integral {ν : Measure α} [SFinite ν] {H : α → ℝ → ℂ} (hH : Measurable (Function.uncurry H)) (h1 : ∀ᵐ a ∂ν, MemLp (H a) 2 volume)
    (h2 : Integrable (fun a => cls (H a)) ν) : (∫ a, cls (H a) ∂ν : LC) =ᵐ[volume] fun ξ => ∫ a, H a ξ ∂ν := by
  have key : ∀ s, MeasurableSet s → volume s < ∞ → Integrable (Function.uncurry H) (ν.prod (volume.restrict s)) := fun s hs hv => by
    have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hv⟩
    refine (integrable_prod_iff hH.aestronglyMeasurable).2 ⟨h1.mono fun a ha => (ha.restrict s).integrable (by norm_num), ?_⟩
    refine Integrable.mono' (h2.norm.const_mul (volume.real s + 1)) (StronglyMeasurable.aestronglyMeasurable ?_) ?_
    · exact StronglyMeasurable.integral_prod_right (f := fun a ξ => ‖H a ξ‖) hH.norm.stronglyMeasurable
    · filter_upwards [h1] with a ha
      have hi : Integrable (fun ξ => ‖H a ξ‖ ^ 2) (volume.restrict s) := (ha.restrict s).integrable_norm_pow (by norm_num)
      rw [Real.norm_of_nonneg (integral_nonneg fun ξ => norm_nonneg _)]
      have h3 : ‖cls (H a)‖ ^ 2 = ∫ ξ, ‖H a ξ‖ ^ 2 := by
        have e1 := sq_enorm (cls (H a))
        rw [lintegral_congr_ae ((coe_cls ha).mono fun ξ e => by rw [e])] at e1
        have e2 : ∫ ξ, ‖H a ξ‖ ^ 2 = (∫⁻ ξ, ‖H a ξ‖ₑ ^ 2).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun ξ => sq_nonneg _) (ha.aestronglyMeasurable.norm.pow 2)]
          congr 2; ext ξ; rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [e2, ← e1]; simp
      have h4 : ∫ ξ in s, ‖H a ξ‖ ^ 2 ≤ ‖cls (H a)‖ ^ 2 := by
        rw [h3]; exact setIntegral_le_integral (ha.integrable_norm_pow (by norm_num)) (.of_forall fun ξ => sq_nonneg _)
      rcases eq_or_lt_of_le (norm_nonneg (cls (H a))) with h5 | h5
      · rw [← h5, mul_zero]
        have h6 : cls (H a) = 0 := norm_eq_zero.1 h5.symm
        have h7 : H a =ᵐ[volume] 0 := (coe_cls ha).symm.trans (by rw [h6]; exact Lp.coeFn_zero _ _ _)
        refine le_of_eq (integral_eq_zero_of_ae ?_)
        filter_upwards [ae_restrict_of_ae h7] with ξ h8
        simp [Function.uncurry, h8]
      · set N := ‖cls (H a)‖
        have h6 : ∀ ξ, ‖H a ξ‖ ≤ N + ‖H a ξ‖ ^ 2 / N := fun ξ => by
          have : N + ‖H a ξ‖ ^ 2 / N - ‖H a ξ‖ = ((N - ‖H a ξ‖) ^ 2 + N * ‖H a ξ‖) / N := by field_simp; ring
          rw [← sub_nonneg, this]; positivity
        calc ∫ ξ in s, ‖H a ξ‖ ≤ ∫ ξ in s, (N + ‖H a ξ‖ ^ 2 / N) :=
              integral_mono (((ha.restrict s).integrable (by norm_num)).norm) ((integrable_const _).add (hi.div_const _)) h6
          _ = volume.real s * N + (∫ ξ in s, ‖H a ξ‖ ^ 2) / N := by
              rw [integral_add (integrable_const _) (hi.div_const _), integral_div]; simp
          _ ≤ volume.real s * N + N ^ 2 / N := by gcongr
          _ = _ := by field_simp
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite (fun s hs hv => ?_) (fun s hs hv => (key s hs hv).integral_prod_right) fun s hs hv => ?_
  · have : IsFiniteMeasure (volume.restrict s) := ⟨by simpa using hv⟩
    exact ((Lp.memLp _).restrict s).integrable (by norm_num)
  · rw [← L2.inner_indicatorConstLp_one (𝕜 := ℂ) hs hv.ne, ← integral_inner h2, integral_integral_swap (f := fun ξ a => H a ξ) (key s hs hv).swap]
    refine integral_congr_ae (h1.mono fun a ha => ?_)
    simp only
    rw [L2.inner_indicatorConstLp_one (𝕜 := ℂ) hs hv.ne]
    exact integral_congr_ae (ae_restrict_of_ae (coe_cls ha))

end Param

end HalfStrip.FreeTail.Strip
