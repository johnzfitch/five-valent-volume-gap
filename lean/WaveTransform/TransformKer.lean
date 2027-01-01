/-
The transform, part 17: superpositions `w(x) = ∫ K(σ, x) c(σ) dσ` of functions with bounded norms in `L²(μ)`: `w` is in `L²(μ)`, and inner products are double integrals.
-/
import Mathlib

namespace WaveTransform.Ker

open MeasureTheory Set Filter Topology

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ] {K K' : ℝ → X → ℝ} {c c' : ℝ → ℝ} {B C : ℝ}

/-- Coefficients: measurable, bounded by `B`, zero outside `[-B, B]`. -/
structure Co (c : ℝ → ℝ) (B : ℝ) : Prop where
  meas : Measurable c
  le : ∀ x, |c x| ≤ B
  zero : ∀ x, B < |x| → c x = 0

theorem Co.nonneg (h : Co c B) : 0 ≤ B := (abs_nonneg _).trans (h.le 0)

theorem Co.mono {B' : ℝ} (h : Co c B) (hB : B ≤ B') : Co c B' := ⟨h.meas, fun x => (h.le x).trans hB, fun x hx => h.zero x (hB.trans_lt hx)⟩

/-- The hypotheses on the kernel. -/
structure Kr (μ : Measure X) (B C : ℝ) (K : ℝ → X → ℝ) : Prop where
  meas : Measurable (Function.uncurry K)
  int : ∀ σ ∈ Icc (-B) B, Integrable (fun x => K σ x ^ 2) μ
  le : ∀ σ ∈ Icc (-B) B, ∫ x, K σ x ^ 2 ∂μ ≤ C

noncomputable def nu (B : ℝ) : Measure ℝ := volume.restrict (Icc (-B) B)

instance (B : ℝ) : IsFiniteMeasure (nu B) := ⟨by simp [nu]⟩

noncomputable def sup (K : ℝ → X → ℝ) (c : ℝ → ℝ) (x : X) : ℝ := ∫ σ, K σ x * c σ

theorem to_nu (h : Co c B) (f : ℝ → ℝ) : ∫ σ, f σ * c σ = ∫ σ, f σ * c σ ∂nu B := by
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun σ hσ => ?_).symm
  rw [h.zero σ (not_le.1 fun h' => hσ (abs_le.1 h')), mul_zero]

theorem Kr.sq_int (hK : Kr μ B C K) : Integrable (fun q : ℝ × X => K q.1 q.2 ^ 2) ((nu B).prod μ) := by
  have hm : Measurable fun q : ℝ × X => K q.1 q.2 ^ 2 := hK.meas.pow_const 2
  rw [integrable_prod_iff hm.aestronglyMeasurable]
  have h1 : ∀ᵐ σ ∂nu B, σ ∈ Icc (-B) B := ae_restrict_mem measurableSet_Icc
  refine ⟨h1.mono fun σ hσ => hK.int σ hσ, Integrable.of_bound (C := C) hm.stronglyMeasurable.norm.integral_prod_right'.aestronglyMeasurable (h1.mono fun σ hσ => ?_)⟩
  simp only [norm_pow, Real.norm_eq_abs, sq_abs]
  rw [abs_of_nonneg (integral_nonneg fun x => sq_nonneg _)]
  exact hK.le σ hσ

theorem Kr.ae_sq (hK : Kr μ B C K) : ∀ᵐ x ∂μ, MemLp (fun σ => K σ x) 2 (nu B) := by
  filter_upwards [hK.sq_int.prod_left_ae] with x hx
  exact (memLp_two_iff_integrable_sq (hK.meas.comp (by fun_prop : Measurable fun σ : ℝ => (σ, x))).aestronglyMeasurable).2 hx

theorem Co.memLp (h : Co c B) : MemLp c 2 (nu B) := MemLp.of_bound h.meas.aestronglyMeasurable B (.of_forall h.le)

theorem sup_meas (hK : Measurable (Function.uncurry K)) (hc : Measurable c) : Measurable (sup K c) := by
  have : Measurable (Function.uncurry fun (x : X) (σ : ℝ) => K σ x * c σ) := (hK.comp measurable_swap).mul (hc.comp measurable_snd)
  exact this.stronglyMeasurable.integral_prod_right'.measurable

theorem sup_memLp (hK : Kr μ B C K) (h : Co c B) : MemLp (sup K c) 2 μ := by
  rw [memLp_two_iff_integrable_sq (sup_meas hK.meas h.meas).aestronglyMeasurable]
  refine (hK.sq_int.integral_prod_right.const_mul (∫ σ, c σ ^ 2 ∂nu B)).mono' ((sup_meas hK.meas h.meas).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hK.ae_sq] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sup, to_nu h]
  have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := nu B) (p := 2) (q := 2) ⟨by norm_num, by norm_num, by norm_num⟩ (.of_forall fun σ => abs_nonneg (K σ x)) (.of_forall fun σ => abs_nonneg (c σ))
    (by rw [ENNReal.ofReal_ofNat]; exact hx.abs) (by rw [ENNReal.ofReal_ofNat]; exact h.memLp.abs)
  have h2 : |∫ σ, K σ x * c σ ∂nu B| ≤ ∫ σ, |K σ x| * |c σ| ∂nu B := by
    simpa only [Real.norm_eq_abs, abs_mul] using norm_integral_le_integral_norm (μ := nu B) (fun σ => K σ x * c σ)
  have h3 := h2.trans h1
  simp only [Real.rpow_ofNat, sq_abs, ← Real.sqrt_eq_rpow] at h3
  have a : 0 ≤ ∫ σ, K σ x ^ 2 ∂nu B := integral_nonneg fun _ => sq_nonneg _
  have b : 0 ≤ ∫ σ, c σ ^ 2 ∂nu B := integral_nonneg fun _ => sq_nonneg _
  calc _ = |∫ σ, K σ x * c σ ∂nu B| ^ 2 := (sq_abs _).symm
    _ ≤ (√(∫ σ, K σ x ^ 2 ∂nu B) * √(∫ σ, c σ ^ 2 ∂nu B)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h3 2
    _ = _ := by rw [mul_pow, Real.sq_sqrt a, Real.sq_sqrt b, mul_comm]

theorem mul_int {f g : X → ℝ} (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ) (h1 : Integrable (fun x => f x ^ 2) μ) (h2 : Integrable (fun x => g x ^ 2) μ) :
    Integrable (fun x => f x * g x) μ := ((memLp_two_iff_integrable_sq hf).2 h1).integrable_mul ((memLp_two_iff_integrable_sq hg).2 h2)

/-- Fubini against one fixed function. -/
theorem pair_one (hK : Kr μ B C K) (h : Co c B) {f : X → ℝ} (hf : MemLp f 2 μ) :
    Integrable (fun σ => (∫ x, f x * K σ x ∂μ) * c σ) ∧ ∫ x, f x * sup K c x ∂μ = ∫ σ, (∫ x, f x * K σ x ∂μ) * c σ := by
  have h1 : Integrable (fun q : ℝ × X => K q.1 q.2 * (c q.1 * f q.2)) ((nu B).prod μ) := by
    have h2 : Integrable (fun q : ℝ × X => (c q.1) ^ 2 * f q.2 ^ 2) ((nu B).prod μ) := h.memLp.integrable_sq.mul_prod hf.integrable_sq
    have hm : AEStronglyMeasurable (fun q : ℝ × X => c q.1 * f q.2) ((nu B).prod μ) := (h.meas.comp measurable_fst).aestronglyMeasurable.mul hf.aestronglyMeasurable.comp_snd
    refine mul_int (f := fun q : ℝ × X => K q.1 q.2) (g := fun q : ℝ × X => c q.1 * f q.2) hK.meas.aestronglyMeasurable hm hK.sq_int ?_
    simpa only [mul_pow] using h2
  constructor
  · have h3 := h1.integral_prod_left
    have h4 : IntegrableOn (fun σ => (∫ x, f x * K σ x ∂μ) * c σ) (Icc (-B) B) := by
      refine (show Integrable _ (nu B) from h3).congr (.of_forall fun σ => ?_)
      simp only
      rw [← integral_mul_const]
      exact integral_congr_ae (.of_forall fun x => by simp only; ring)
    refine h4.integrable_of_forall_notMem_eq_zero fun σ hσ => ?_
    rw [h.zero σ (not_le.1 fun h' => hσ (abs_le.1 h')), mul_zero]
  · rw [to_nu h]
    calc _ = ∫ x, ∫ σ, K σ x * (c σ * f x) ∂nu B ∂μ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only
          rw [sup, to_nu h, ← integral_const_mul]
          exact integral_congr_ae (.of_forall fun σ => by simp only; ring)
      _ = ∫ σ, ∫ x, K σ x * (c σ * f x) ∂μ ∂nu B := (integral_integral_swap (f := fun σ x => K σ x * (c σ * f x)) h1).symm
      _ = _ := by
          refine integral_congr_ae (.of_forall fun σ => ?_)
          simp only
          rw [← integral_mul_const]
          exact integral_congr_ae (.of_forall fun x => by simp only; ring)

/-- The inner product of two superpositions. -/
theorem pair_two {C' : ℝ} (hK : Kr μ B C K) (hK' : Kr μ B C' K') (h : Co c B) (h' : Co c' B) :
    Integrable (fun p : ℝ × ℝ => c p.1 * c' p.2 * ∫ x, K p.1 x * K' p.2 x ∂μ) ∧
      ∫ x, sup K c x * sup K' c' x ∂μ = ∫ p : ℝ × ℝ, c p.1 * c' p.2 * ∫ x, K p.1 x * K' p.2 x ∂μ := by
  have hv : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
  set F : (ℝ × ℝ) × X → ℝ := fun q => c q.1.1 * c' q.1.2 * (K q.1.1 q.2 * K' q.1.2 q.2)
  have m1 : Measurable fun q : (ℝ × ℝ) × X => K q.1.1 q.2 := hK.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × X => (q.1.1, q.2))
  have m2 : Measurable fun q : (ℝ × ℝ) × X => K' q.1.2 q.2 := hK'.meas.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × X => (q.1.2, q.2))
  have mc : Measurable fun q : (ℝ × ℝ) × X => c q.1.1 * c' q.1.2 := by
    have := h.meas; have := h'.meas; fun_prop
  have i1 : Integrable (fun q : (ℝ × ℝ) × X => K q.1.1 q.2 ^ 2) (((nu B).prod (nu B)).prod μ) := by
    have h0 := (integrable_const (1 : ℝ) (μ := nu B)).mul_prod hK.sq_int
    have e : MeasurePreserving (fun q : (ℝ × ℝ) × X => (q.1.2, (q.1.1, q.2))) (((nu B).prod (nu B)).prod μ) ((nu B).prod ((nu B).prod μ)) := by
      have a := (Measure.measurePreserving_swap (μ := nu B) (ν := nu B)).prod (MeasurePreserving.id μ)
      exact (measurePreserving_prodAssoc (nu B) (nu B) μ).comp a
    have := e.integrable_comp_of_integrable h0
    simpa [Function.comp_def] using this
  have i2 : Integrable (fun q : (ℝ × ℝ) × X => K' q.1.2 q.2 ^ 2) (((nu B).prod (nu B)).prod μ) := by
    have h0 := (integrable_const (1 : ℝ) (μ := nu B)).mul_prod hK'.sq_int
    have := (measurePreserving_prodAssoc (nu B) (nu B) μ).integrable_comp_of_integrable h0
    simp only [Function.comp_def, one_mul] at this
    exact this
  have hF : Integrable F (((nu B).prod (nu B)).prod μ) := by
    refine (mul_int m1.aestronglyMeasurable m2.aestronglyMeasurable i1 i2).bdd_mul (c := B * B) mc.aestronglyMeasurable (.of_forall fun q => ?_)
    rw [norm_mul]
    exact mul_le_mul (h.le _) (h'.le _) (norm_nonneg _) h.nonneg
  have e1 : ∀ p : ℝ × ℝ, ∫ x, F (p, x) ∂μ = c p.1 * c' p.2 * ∫ x, K p.1 x * K' p.2 x ∂μ := fun p => by simp only [F]; exact integral_const_mul _ _
  have hr : (nu B).prod (nu B) = (volume : Measure (ℝ × ℝ)).restrict (Icc (-B) B ×ˢ Icc (-B) B) := Measure.prod_restrict _ _
  have hz : ∀ p : ℝ × ℝ, p ∉ Icc (-B) B ×ˢ Icc (-B) B → c p.1 * c' p.2 * ∫ x, K p.1 x * K' p.2 x ∂μ = 0 := fun p hp => by
    by_cases h1 : p.1 ∈ Icc (-B) B
    · rw [h'.zero p.2 (not_le.1 fun h2 => hp ⟨h1, abs_le.1 h2⟩)]; ring
    · rw [h.zero p.1 (not_le.1 fun h2 => h1 (abs_le.1 h2))]; ring
  constructor
  · have := hF.integral_prod_left
    simp only [e1] at this
    rw [hr] at this
    exact IntegrableOn.integrable_of_forall_notMem_eq_zero this hz
  · calc _ = ∫ x, ∫ p, F (p, x) ∂((nu B).prod (nu B)) ∂μ := by
          refine integral_congr_ae (.of_forall fun x => ?_)
          simp only [F]
          rw [sup, sup, to_nu h, to_nu h', ← integral_prod_mul]
          exact integral_congr_ae (.of_forall fun σ => by simp only; ring)
      _ = ∫ p, ∫ x, F (p, x) ∂μ ∂((nu B).prod (nu B)) := (integral_integral_swap (f := fun p x => F (p, x)) hF).symm
      _ = _ := by
          simp only [e1]
          rw [hr]
          exact setIntegral_eq_integral_of_forall_compl_eq_zero hz

end WaveTransform.Ker
