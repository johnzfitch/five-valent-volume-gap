/-
The dual formula `∫ (F_δ g) ψ = ∫ g φ` for `g` in `L²(dU/⟨U⟩)`, where `φ` is the image of the test function `ψ` under the conjugate symbol.
This file uses `lipschitz_multiplier` and `flat_lipschitz` of `FreeTail.lean`.
-/
import HalfStrip.FreeTailFlatCube

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology FourierTransform
open scoped Interval ENNReal ContDiff

variable {a c v δ : ℝ} {g : ℝ → ℝ}

theorem continuous_bra : Continuous bra := by
  unfold bra
  fun_prop

theorem bra_pos (U : ℝ) : 0 < bra U := Real.sqrt_pos.2 (by positivity)

theorem one_le_bra (U : ℝ) : 1 ≤ bra U := Real.one_le_sqrt.2 (by nlinarith [sq_nonneg U])

theorem wall_mem (hc : 0 < c) (v : ℝ) : wall c v ∈ Icc 0 c :=
  ⟨Real.sqrt_nonneg _, Real.sqrt_le_iff.2 ⟨hc.le, by nlinarith [sq_nonneg v]⟩⟩

/-- A nonnegative measurable function with finite integral is integrable. -/
theorem integrable_of_lintegral {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ} (hf : AEStronglyMeasurable f μ) (h0 : ∀ x, 0 ≤ f x)
    (h : ∫⁻ x, ENNReal.ofReal (f x) ∂μ < ⊤) : Integrable f μ :=
  ⟨hf, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall h0)).2 h⟩

theorem integrableOn_sq (hg : Loc a g) (hw : ∫⁻ U, ENNReal.ofReal (g U ^ 2 / bra U) < ⊤) (B : ℝ) : IntegrableOn (fun U => g U ^ 2) (Ioc a B) := by
  have hm := hg.meas
  have hb := continuous_bra.measurable
  have h1 : Integrable fun U => g U ^ 2 / bra U :=
    integrable_of_lintegral (by fun_prop : Measurable _).aestronglyMeasurable (fun U => div_nonneg (sq_nonneg _) (bra_pos U).le) hw
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := B)).exists_bound_of_continuousOn continuous_bra.continuousOn
  have h2 : IntegrableOn (fun U => bra U * (g U ^ 2 / bra U)) (Ioc a B) :=
    h1.integrableOn.bdd_mul (c := C) continuous_bra.aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun U hU => hC U (Ioc_subset_Icc_self hU)))
  refine h2.congr (Eventually.of_forall fun U => ?_)
  exact mul_div_cancel₀ _ (bra_pos U).ne'

theorem dual_F3 (hc : 0 < c) (ha : 0 ≤ a) (hδ : 0 < δ) (hg : Loc a g) (hg0 : ∀ U ≤ a, g U = 0) (hw : ∫⁻ U, ENNReal.ofReal (g U ^ 2 / bra U) < ⊤)
    {ψ φ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) (h : IsMul (fun ξ => starRingEnd ℂ (flat δ (wall c v) ξ)) ψ φ) :
    ∫ U, F3 c v a δ g U * ψ U = ∫ U, g U * φ U := by
  obtain ⟨C, hC⟩ := lipschitz_multiplier
  obtain ⟨M, hM⟩ := flat_lipschitz c hδ
  obtain ⟨m1, m2, -⟩ := hM _ (wall_mem hc v)
  have k1 := hC (fun ξ => starRingEnd ℂ (flat δ (wall c v) ξ)) M (fun ξ => by rw [Complex.norm_conj]; exact m1 ξ)
    (LipschitzWith.of_dist_le_mul fun x y => by rw [Complex.dist_conj_conj]; exact m2.dist_le_mul x y) ψ φ h
  have k2 : ∫⁻ U, ENNReal.ofReal (bra U * ψ U ^ 2) < ⊤ := by
    have hcs : HasCompactSupport fun U => bra U * ψ U ^ 2 := by
      refine hs.mono fun U hU => ?_
      intro h0
      exact hU (by simp [h0])
    exact ((continuous_bra.mul (hψ.continuous.pow 2)).integrable_of_hasCompactSupport hcs).lintegral_lt_top
  have k3 : ∫⁻ U, ENNReal.ofReal (bra U * φ U ^ 2) < ⊤ := k1.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top k2)
  have mφ : AEStronglyMeasurable φ volume := by
    obtain ⟨-, B, -, hB, -⟩ := h
    refine (Complex.continuous_re.comp_aestronglyMeasurable (Lp.aestronglyMeasurable B)).congr ?_
    filter_upwards [hB] with U hU
    simp [hU]
  have hb := continuous_bra.measurable
  have hm := hg.meas
  have i1 : Integrable fun U => bra U * φ U ^ 2 :=
    integrable_of_lintegral (continuous_bra.aestronglyMeasurable.mul (mφ.pow 2)) (fun U => mul_nonneg (bra_pos U).le (sq_nonneg _)) k3
  have i2 : Integrable fun U => g U ^ 2 / bra U :=
    integrable_of_lintegral (by fun_prop : Measurable _).aestronglyMeasurable (fun U => div_nonneg (sq_nonneg _) (bra_pos U).le) hw
  have i3 : Integrable fun U => g U * φ U := by
    refine (i1.add i2).mono' (hm.aestronglyMeasurable.mul mφ) (Eventually.of_forall fun U => ?_)
    have hp := bra_pos U
    rw [Pi.add_apply, Real.norm_eq_abs, abs_le]
    have e1 : bra U * φ U ^ 2 + g U ^ 2 / bra U + g U * φ U = ((2 * bra U * φ U + g U) ^ 2 + 3 * g U ^ 2) / (4 * bra U) := by field_simp; ring
    have e2 : bra U * φ U ^ 2 + g U ^ 2 / bra U - g U * φ U = ((2 * bra U * φ U - g U) ^ 2 + 3 * g U ^ 2) / (4 * bra U) := by field_simp; ring
    have p1 : 0 ≤ ((2 * bra U * φ U + g U) ^ 2 + 3 * g U ^ 2) / (4 * bra U) := by positivity
    have p2 : 0 ≤ ((2 * bra U * φ U - g U) ^ 2 + 3 * g U ^ 2) / (4 * bra U) := by positivity
    constructor <;> linarith
  obtain ⟨B₀, hB₀⟩ := hs.isCompact.bddAbove
  have key : ∀ B : ℝ, B₀ ≤ B → ∫ U, F3 c v a δ g U * ψ U = ∫ U in Iic B, g U * φ U := by
    intro B hB
    set gB : ℝ → ℝ := (Iic B).indicator g
    have lB : Loc a gB := ⟨hm.indicator measurableSet_Iic, fun b => (hg.int b).indicator measurableSet_Iic⟩
    have zB : ∀ U ≤ a, gB U = 0 := fun U hU => by simp [gB, indicator, hg0 U hU]
    have nB : MemLp gB 2 := by
      rw [memLp_two_iff_integrable_sq lB.meas.aestronglyMeasurable]
      refine ((integrable_indicator_iff measurableSet_Ioc).2 (integrableOn_sq hg hw B)).congr (Eventually.of_forall fun U => ?_)
      simp only [gB, indicator, mem_Ioc, mem_Iic]
      by_cases h1 : a < U
      · by_cases h2 : U ≤ B <;> simp [h1, h2]
      · simp [h1, hg0 U (not_lt.1 h1)]
    have e1 := adjoint_mul (isMul_F3 ha hδ lB zB nB) h
    have e2 : ∫ U, F3 c v a δ g U * ψ U = ∫ U, F3 c v a δ gB U * ψ U := by
      refine integral_congr_ae (Eventually.of_forall fun U => ?_)
      simp only
      by_cases hU : ψ U = 0
      · simp [hU]
      · have hUB : U ≤ B := (hB₀ (subset_tsupport _ hU)).trans hB
        rw [F3_congr (B := B) (g' := gB) (fun y hy => (indicator_of_mem (mem_Iic.2 hy) g).symm) hUB]
    rw [e2, e1, ← integral_indicator measurableSet_Iic]
    refine integral_congr_ae (Eventually.of_forall fun U => ?_)
    simp only [gB, indicator]
    split_ifs <;> simp
  have lim := tendsto_setIntegral_of_monotone (μ := volume) (f := fun U => g U * φ U) (s := fun n : ℕ => Iic (n : ℝ)) (fun _ => measurableSet_Iic)
    (fun n m hnm => Iic_subset_Iic.2 (by exact_mod_cast hnm)) i3.integrableOn
  have hU : ⋃ n : ℕ, Iic (n : ℝ) = univ := iUnion_eq_univ_iff.2 fun x => exists_nat_ge x
  rw [hU, setIntegral_univ] at lim
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) lim
  filter_upwards [eventually_ge_atTop ⌈B₀⌉₊] with n hn
  exact key n (Nat.ceil_le.1 hn)

end HalfStrip.FreeTail.Flat
