/-
The primitive in `s` and the double primitive, cut off at `s = S`, are bounded operators on `H`.
-/
import HalfStrip.TailDense

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal ContDiff

/-- The primitive in `s`, cut off at `S`. -/
theorem exists_sprim {S : ℝ} (hS : 0 ≤ S) : ∃ J : Lp ℝ 2 mu →L[ℝ] Lp ℝ 2 mu, ∀ u : Lp ℝ 2 mu, J u =ᵐ[mu] fun p =>
    if p.1 ≤ S then ∫ x in Ioc 0 p.1, u (x, p.2) else 0 := by
  let k : (ℝ × ℝ) × ℝ → ℝ := fun x => if x.1.2 ≤ S ∧ x.2 ≤ x.1.2 then 1 else 0
  have hk : Measurable k := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le (f := fun x : (ℝ × ℝ) × ℝ => x.1.2) (g := fun _ => S) (by fun_prop) (by fun_prop)).inter
      (measurableSet_le (f := fun x : (ℝ × ℝ) × ℝ => x.2) (g := fun x => x.1.2) (by fun_prop) (by fun_prop))
  have hb : ∀ f : ℝ → ℝ, (∀ y, y ∈ Ioi (0 : ℝ) → |f y| ≤ (Ioc 0 S).indicator (fun _ => 1) y) →
      ∫⁻ y in Ioi 0, ENNReal.ofReal |f y| ≤ ENNReal.ofReal S := fun f hf => by
    calc _ ≤ ∫⁻ y in Ioi 0, (Ioc 0 S).indicator (fun _ => 1) y := by
          refine setLIntegral_mono' measurableSet_Ioi fun y hy => ?_
          refine (ENNReal.ofReal_le_ofReal (hf y hy)).trans ?_
          by_cases h : y ∈ Ioc 0 S <;> simp [h]
      _ ≤ ∫⁻ y, (Ioc 0 S).indicator (fun _ => 1) y := setLIntegral_le_lintegral _ _
      _ = _ := by rw [lintegral_indicator measurableSet_Ioc, setLIntegral_one, Real.volume_Ioc, sub_zero]
  obtain ⟨T, hT, -⟩ := exists_fib (ρ := nu) (τ := volume.restrict (Ioi (0 : ℝ))) hk hS hS
    (.of_forall fun p => hb _ fun y hy => by
      by_cases h : p.2 ≤ S ∧ y ≤ p.2
      · rw [indicator_of_mem (show y ∈ Ioc 0 S from ⟨hy, h.2.trans h.1⟩)]; simp [k, h]
      · rw [show k (p, y) = 0 from ite_eq_right h, abs_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _)
    (.of_forall fun x => (ae_restrict_mem measurableSet_Ioi).mono fun y hy => hb _ fun t ht => by
      by_cases h : t ≤ S ∧ y ≤ t
      · rw [indicator_of_mem (show t ∈ Ioc 0 S from ⟨ht, h.1⟩)]; simp [k, h]
      · rw [show k ((x, t), y) = 0 from ite_eq_right h, abs_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) _)
  have h1 : MeasurePreserving Prod.swap (nu.prod (volume.restrict (Ioi 0))) ((volume.restrict (Ioi (0 : ℝ))).prod nu) :=
    Measure.measurePreserving_swap
  have h2 : MeasurePreserving Prod.swap ((volume.restrict (Ioi (0 : ℝ))).prod nu) (nu.prod (volume.restrict (Ioi 0))) :=
    Measure.measurePreserving_swap
  rw [mu_eq]
  refine ⟨(Lp.compMeasurePreservingₗᵢ ℝ Prod.swap h2).toContinuousLinearMap.comp
    (T.comp (Lp.compMeasurePreservingₗᵢ ℝ Prod.swap h1).toContinuousLinearMap), fun u => ?_⟩
  set w := Lp.compMeasurePreservingₗᵢ ℝ Prod.swap h1 u with hw
  have e1 : w =ᵐ[nu.prod (volume.restrict (Ioi 0))] u ∘ Prod.swap := Lp.coeFn_compMeasurePreserving _ h1
  have e2 : Lp.compMeasurePreservingₗᵢ ℝ Prod.swap h2 (T w) =ᵐ[(volume.restrict (Ioi (0 : ℝ))).prod nu] T w ∘ Prod.swap :=
    Lp.coeFn_compMeasurePreserving _ h2
  refine e2.trans ?_
  have e3 := h2.quasiMeasurePreserving.ae ((hT w).and (fib_congr e1))
  filter_upwards [e3] with p hp
  have h5 : ∫ y in Ioi 0, k (p.swap, y) * w (p.swap.1, y) = ∫ y in Ioi 0, k ((p.2, p.1), y) * u (y, p.2) :=
    integral_congr_ae (hp.2.mono fun y hy => by simp only [hy]; rfl)
  rw [Function.comp_apply, hp.1]
  refine h5.trans ?_
  have e4 : ∀ y, k ((p.2, p.1), y) * u (y, p.2) = if p.1 ≤ S then (Iic p.1).indicator (fun y => u (y, p.2)) y else 0 := fun y => by
    by_cases h : p.1 ≤ S <;> by_cases h' : y ≤ p.1 <;> simp [k, indicator, h, h']
  simp_rw [e4]
  split_ifs
  · rw [setIntegral_indicator measurableSet_Iic]; rfl
  · simp

/-- The double primitive, cut off at `S`. -/
theorem exists_dprim {S : ℝ} (hS : 0 ≤ S) : ∃ I : H →L[ℝ] H, ∀ u : H, I u =ᵐ[mu] fun p => if p.1 ≤ S then dprim u p else 0 := by
  have hpi := Real.pi_pos
  obtain ⟨J, hJ⟩ := exists_sprim hS
  let k : (ℝ × ℝ) × ℝ → ℝ := fun x => if x.2 ≤ x.1.2 then 1 else 0
  have hk : Measurable k := Measurable.ite (measurableSet_le (by fun_prop) (by fun_prop)) measurable_const measurable_const
  have hk1 : ∀ x, |k x| ≤ 1 := fun x => by
    simp only [k]; split_ifs <;> simp
  have hb : ∀ f : ℝ → ℝ, (∀ y, |f y| ≤ 1) → ∫⁻ y, ENNReal.ofReal |f y| ∂nu ≤ ENNReal.ofReal Real.pi := fun f hf => by
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hf x)).trans ?_
    rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero]; simp
  have hP := exists_fib (ρ := volume.restrict (Ioi (0 : ℝ))) (τ := nu) hk hpi.le hpi.le
    (.of_forall fun p => hb _ fun y => hk1 _) (.of_forall fun x => .of_forall fun y => hb _ fun t => hk1 _)
  rw [← mu_eq] at hP
  obtain ⟨P, hP, -⟩ := hP
  refine ⟨P.comp J, fun u => ?_⟩
  filter_upwards [hP (J u), fib_ae (hJ u), ae_mem_strip] with p h1 h2 h3
  have h5 : ∫ y, k (p, y) * J u (p.1, y) ∂nu = ∫ y, k (p, y) * (if p.1 ≤ S then ∫ x in Ioc 0 p.1, u (x, y) else 0) ∂nu :=
    integral_congr_ae (h2.mono fun y hy => by simp only [hy])
  rw [ContinuousLinearMap.comp_apply, h1, h5]
  split_ifs with h4
  · rw [show p = (p.1, p.2) from rfl, dprim_iter' ((integrableOn_box u S).mono_set (box_mono h4 h3.2.2.le))]
    have : ∀ y, k ((p.1, p.2), y) * ∫ x in Ioc 0 p.1, u (x, y) = (Iic p.2).indicator (fun y => ∫ x in Ioc 0 p.1, u (x, y)) y := fun y => by
      by_cases h' : y ≤ p.2 <;> simp [k, indicator, h']
    simp_rw [this]
    rw [setIntegral_indicator measurableSet_Iic]
    congr 2
    ext y; exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.trans_lt h3.2.2⟩, h.2⟩⟩
  · simp

end HalfStrip.Tail
