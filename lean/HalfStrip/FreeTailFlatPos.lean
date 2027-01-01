/-
Positivity: `∫ u (j * u) ≥ 0` for the kernel `j(x) = ½ J₀(w x/2)`, `x > 0`, because `J₀` is an average of cosines. So the solution of `u + δ j * u = g`
satisfies `∫_{U ≤ B} u² ≤ ∫_{U ≤ B} g²` for every `B`, and the same with the weight `1/⟨U⟩`.
-/
import HalfStrip.FreeTailFlatVolt

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval ENNReal

variable {a : ℝ} {g u : ℝ → ℝ}

theorem J0_neg (y : ℝ) : J0 (-y) = J0 y := by
  simp [J0, neg_mul, Real.cos_neg]

theorem cos_form_nonneg {μ : Measure ℝ} [SFinite μ] (hu : Integrable u μ) (l : ℝ) :
    0 ≤ ∫ p : ℝ × ℝ, Real.cos (l * (p.1 - p.2)) * (u p.1 * u p.2) ∂μ.prod μ := by
  have h1 : Integrable (fun x => Real.cos (l * x) * u x) μ :=
    hu.bdd_mul (c := 1) (by fun_prop : Continuous fun x => Real.cos (l * x)).aestronglyMeasurable (Eventually.of_forall fun x => Real.abs_cos_le_one _)
  have h2 : Integrable (fun x => Real.sin (l * x) * u x) μ :=
    hu.bdd_mul (c := 1) (by fun_prop : Continuous fun x => Real.sin (l * x)).aestronglyMeasurable (Eventually.of_forall fun x => Real.abs_sin_le_one _)
  have e : ∀ p : ℝ × ℝ, Real.cos (l * (p.1 - p.2)) * (u p.1 * u p.2) =
      (Real.cos (l * p.1) * u p.1) * (Real.cos (l * p.2) * u p.2) + (Real.sin (l * p.1) * u p.1) * (Real.sin (l * p.2) * u p.2) := by
    intro p
    rw [mul_sub, Real.cos_sub]
    ring
  simp_rw [e]
  rw [integral_add (h1.mul_prod h1) (h2.mul_prod h2), integral_prod_mul (fun x => Real.cos (l * x) * u x) (fun x => Real.cos (l * x) * u x),
    integral_prod_mul (fun x => Real.sin (l * x) * u x) (fun x => Real.sin (l * x) * u x)]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem J0_form_nonneg {μ : Measure ℝ} [SFinite μ] (hu : Integrable u μ) (l : ℝ) :
    0 ≤ ∫ p : ℝ × ℝ, J0 (l * (p.1 - p.2)) * (u p.1 * u p.2) ∂μ.prod μ := by
  have hp := hu.mul_prod hu
  have : IsFiniteMeasure (volume.restrict (Ι 0 Real.pi)) := ⟨by simp⟩
  have h : Integrable (Function.uncurry fun (θ : ℝ) (p : ℝ × ℝ) => Real.cos (l * (p.1 - p.2) * Real.sin θ) * (u p.1 * u p.2))
      ((volume.restrict (Ι 0 Real.pi)).prod (μ.prod μ)) :=
    (hp.comp_snd _).bdd_mul (c := 1)
      (by fun_prop : Continuous fun q : ℝ × (ℝ × ℝ) => Real.cos (l * (q.2.1 - q.2.2) * Real.sin q.1)).aestronglyMeasurable
      (Eventually.of_forall fun x => Real.abs_cos_le_one _)
  have e : ∫ p : ℝ × ℝ, J0 (l * (p.1 - p.2)) * (u p.1 * u p.2) ∂μ.prod μ =
      1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, ∫ p : ℝ × ℝ, Real.cos (l * (p.1 - p.2) * Real.sin θ) * (u p.1 * u p.2) ∂μ.prod μ := by
    rw [intervalIntegral_integral_swap h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [J0, intervalIntegral.integral_mul_const]
    ring
  rw [e]
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.pi_pos.le fun θ _ => ?_)
  have := cos_form_nonneg hu (l * Real.sin θ)
  convert this using 5
  ring

theorem jk_even (c v x : ℝ) : jk c v (-x) = jk c v x := by
  rw [jk, jk, mul_neg, neg_div, J0_neg]

theorem jk_cont (c v : ℝ) : Continuous (jk c v) := by
  have := continuous_jk c
  fun_prop

/-- The quadratic form of the causal convolution is nonnegative. -/
theorem form_nonneg (c v : ℝ) (hu : Loc a u) (B : ℝ) : 0 ≤ ∫ U in Ioc a B, V (jk c v) a u U * u U := by
  set μ := volume.restrict (Ioc a B)
  have hi : Integrable u μ := hu.int B
  set H : ℝ × ℝ → ℝ := fun p => jk c v (p.1 - p.2) * (u p.1 * u p.2)
  have hH : Integrable H (μ.prod μ) := (hi.mul_prod hi).bdd_mul (c := 1)
    ((jk_cont c v).comp (continuous_fst.sub continuous_snd)).aestronglyMeasurable (Eventually.of_forall fun x => abs_jk_le _ _ _)
  have m1 : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le measurable_snd measurable_fst
  have m2 : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} := measurableSet_lt measurable_snd measurable_fst
  have e1 : ∫ U in Ioc a B, V (jk c v) a u U * u U = ∫ p, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator H p ∂μ.prod μ := by
    rw [integral_prod _ (hH.indicator m1)]
    refine setIntegral_congr_fun measurableSet_Ioc fun U hU => ?_
    simp only [V]
    rw [← integral_mul_const, show Ioc a U = Ioc a B ∩ Iic U by ext y; simp only [mem_Ioc, mem_inter_iff, mem_Iic]; grind [hU.2],
      ← setIntegral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [indicator, mem_Iic, mem_ofPred_eq, H]
    split_ifs <;> ring
  have e2 : ∫ p, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator H p ∂μ.prod μ = ∫ p, {p : ℝ × ℝ | p.2 < p.1}.indicator H p ∂μ.prod μ := by
    rw [integral_prod _ (hH.indicator m1), integral_prod _ (hH.indicator m2)]
    refine integral_congr_ae (Eventually.of_forall fun x => integral_congr_ae ?_)
    have : ∀ᵐ y ∂μ, y ≠ x := ae_restrict_of_ae ((measure_eq_zero_iff_ae_notMem (s := {x})).1 (by simp))
    filter_upwards [this] with y hy
    simp only [indicator, mem_ofPred_eq]
    simp [le_iff_lt_or_eq, hy]
  have e3 : ∫ p, {p : ℝ × ℝ | p.2 < p.1}.indicator H p ∂μ.prod μ = ∫ p, {p : ℝ × ℝ | p.2 ≤ p.1}ᶜ.indicator H p ∂μ.prod μ := by
    rw [← integral_prod_swap]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [indicator, mem_ofPred_eq, mem_compl_iff, not_le, Prod.fst_swap, Prod.snd_swap, H]
    rw [← jk_even, neg_sub, mul_comm (u p.2)]
  have e4 : ∫ p, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator H p ∂μ.prod μ + ∫ p, {p : ℝ × ℝ | p.2 ≤ p.1}ᶜ.indicator H p ∂μ.prod μ = ∫ p, H p ∂μ.prod μ := by
    rw [integral_indicator m1, integral_indicator m1.compl, integral_add_compl m1 hH]
  have e5 : 0 ≤ ∫ p, H p ∂μ.prod μ := by
    have h := mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (J0_form_nonneg hi (wall c v / 2))
    rw [← integral_const_mul] at h
    refine h.trans_eq (integral_congr_ae (Eventually.of_forall fun p => ?_))
    simp only [H, jk]
    rw [show wall c v * (p.1 - p.2) / 2 = wall c v / 2 * (p.1 - p.2) by ring]
    ring
  rw [e1]
  linarith

/-- The solution of `u + δ j * u = g` is smaller than `g` in `L²(a, B)`. -/
theorem contraction {c v δ : ℝ} (hδ : 0 ≤ δ) (hu : Loc a u) (hg : Loc a g) (h : ∀ U, u U + δ * V (jk c v) a u U = g U) {B : ℝ}
    (h2 : IntegrableOn (fun U => g U ^ 2) (Ioc a B)) :
    IntegrableOn (fun U => u U ^ 2) (Ioc a B) ∧ ∫ U in Ioc a B, u U ^ 2 ≤ ∫ U in Ioc a B, g U ^ 2 := by
  have hV := hu.V (jk_cont c v) (abs_jk_le c v)
  have b : ∀ U ∈ Ioc a B, |V (jk c v) a u U| ≤ ∫ y in Ioc a B, |u y| := fun U hU =>
    (abs_V_le (abs_jk_le c v) hu U).trans (mono_absInt hu hU.2)
  have i1 : MemLp (V (jk c v) a u) 2 (volume.restrict (Ioc a B)) :=
    MemLp.of_bound hV.meas.aestronglyMeasurable _ ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall b))
  have i2 : MemLp g 2 (volume.restrict (Ioc a B)) := (memLp_two_iff_integrable_sq hg.meas.aestronglyMeasurable).2 h2
  have i3 : MemLp u 2 (volume.restrict (Ioc a B)) := by
    refine (i2.sub (i1.const_mul δ)).ae_eq (Eventually.of_forall fun U => ?_)
    simp only [Pi.sub_apply]
    linarith [h U]
  refine ⟨i3.integrable_sq, ?_⟩
  have h0 := form_nonneg c v hu B
  have j1 : Integrable (fun U => V (jk c v) a u U * u U) (volume.restrict (Ioc a B)) := i1.integrable_mul i3
  have key : ∫ U in Ioc a B, (2 * u U ^ 2 + 2 * δ * (V (jk c v) a u U * u U)) ≤ ∫ U in Ioc a B, (u U ^ 2 + g U ^ 2) := by
    refine integral_mono ((i3.integrable_sq.const_mul 2).add (j1.const_mul _)) (i3.integrable_sq.add h2) fun U => ?_
    simp only
    rw [← h U]
    nlinarith [sq_nonneg (δ * V (jk c v) a u U)]
  rw [integral_add (i3.integrable_sq.const_mul 2) (j1.const_mul _), integral_add i3.integrable_sq h2, integral_const_mul, integral_const_mul] at key
  nlinarith [mul_nonneg hδ h0]

/-- Domination on all `(a, B]` gives domination for the weight `1/⟨U⟩`. -/
theorem weighted_le (ha : 0 ≤ a) (hu : Measurable u) (hg : Measurable g) (hu0 : ∀ U ≤ a, u U = 0)
    (h : ∀ B, ∫⁻ U in Ioc a B, ENNReal.ofReal (u U ^ 2) ≤ ∫⁻ U in Ioc a B, ENNReal.ofReal (g U ^ 2)) :
    ∫⁻ U, ENNReal.ofReal (u U ^ 2 / bra U) ≤ ∫⁻ U, ENNReal.ofReal (g U ^ 2 / bra U) := by
  have hbra : Measurable bra := by unfold bra; fun_prop
  have hb : ∀ U, 0 < bra U := fun U => Real.sqrt_pos.2 (by positivity)
  have layer : ∀ f : ℝ → ℝ, Measurable f → ∫⁻ U in Ioi a, ENNReal.ofReal (f U ^ 2 / bra U) =
      ∫⁻ t, ∫⁻ U in Ioi a, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1 / bra p.1}.indicator (fun p => ENNReal.ofReal (f p.1 ^ 2)) (U, t) := by
    intro f hf
    have hm : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1 / bra p.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter (measurableSet_lt measurable_snd (by fun_prop))
    rw [← lintegral_lintegral_swap (f := fun U t => {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1 / bra p.1}.indicator (fun p => ENNReal.ofReal (f p.1 ^ 2)) (U, t))
      ((by fun_prop : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f p.1 ^ 2)).indicator hm).aemeasurable]
    refine lintegral_congr fun U => ?_
    have : ∀ t, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1 / bra p.1}.indicator (fun p => ENNReal.ofReal (f p.1 ^ 2)) (U, t) =
        (Ioo 0 (1 / bra U)).indicator (fun _ => ENNReal.ofReal (f U ^ 2)) t := fun t => rfl
    simp_rw [this]
    rw [lintegral_indicator_const measurableSet_Ioo, Real.volume_Ioo, sub_zero, ← ENNReal.ofReal_mul (sq_nonneg _), mul_one_div]
  have e : ∫⁻ U, ENNReal.ofReal (u U ^ 2 / bra U) = ∫⁻ U in Ioi a, ENNReal.ofReal (u U ^ 2 / bra U) := by
    refine (setLIntegral_eq_of_support_subset fun U hU => ?_).symm
    by_contra hc
    exact hU (by simp [hu0 U (not_lt.1 hc)])
  rw [e]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioi a) _)
  rw [layer u hu, layer g hg]
  refine lintegral_mono fun t => ?_
  rcases le_or_gt t 0 with ht | ht
  · simp [indicator, not_lt.2 ht]
  have slice : ∀ f : ℝ → ℝ, ∫⁻ U in Ioi a, {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < 1 / bra p.1}.indicator (fun p => ENNReal.ofReal (f p.1 ^ 2)) (U, t) =
      ∫⁻ U in Ioc a √(1 / t ^ 2 - 1), ENNReal.ofReal (f U ^ 2) := by
    intro f
    rw [← restrict_Ioo_eq_restrict_Ioc, ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun U => ?_
    have : U ∈ Ioi a → (t < 1 / bra U ↔ U < √(1 / t ^ 2 - 1)) := by
      intro hU
      have hU0 : 0 ≤ U := ha.trans hU.le
      rw [Real.lt_sqrt hU0, lt_div_iff₀ (hb U), bra, ← sq_lt_sq₀ (by positivity) zero_le_one, mul_pow, Real.sq_sqrt (by positivity), lt_sub_iff_add_lt,
        lt_div_iff₀ (by positivity)]
      constructor <;> intro <;> nlinarith
    by_cases hU : U ∈ Ioi a
    · simp only [indicator, hU, ite_true, mem_ofPred_eq, ht, true_and, mem_Ioo, this hU]
      simp [mem_Ioi.1 hU]
    · rw [indicator_of_notMem hU, indicator_of_notMem fun h => hU h.1]
  rw [slice, slice]
  exact h _

end HalfStrip.FreeTail.Flat
