/-
The dilation `s ↦ σ(s)`, `cosh σ = (1 - 2 δ) cosh s`, as a bounded operator on `H`, and its composition with the kernels: the operators
`S` on the functions, `O` on the outputs, and `T` for the error of the cutoff.
-/
import HalfStrip.TailAve
import HalfStrip.TailDense
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace HalfStrip.Tail

open MeasureTheory Set Filter Topology Corner
open scoped ENNReal

/-- The dilation in `cosh s`. -/
noncomputable def dil (δ s : ℝ) : ℝ := Real.arcosh ((1 - 2 * δ) * Real.cosh s)

/-- The points whose image has `s ≥ a`. -/
def dilSet (a δ : ℝ) : Set ℝ := {s | Real.cosh a ≤ (1 - 2 * δ) * Real.cosh s}

variable {a δ : ℝ}

theorem measurableSet_dilSet : MeasurableSet (dilSet a δ) :=
  measurableSet_le measurable_const (Real.continuous_cosh.measurable.const_mul _)

theorem measurable_dil : Measurable (dil δ) := by
  have h1 : Measurable Real.cosh := Real.continuous_cosh.measurable
  unfold dil Real.arcosh; fun_prop

theorem cosh_dil {s : ℝ} (hs : s ∈ dilSet a δ) : Real.cosh (dil δ s) = (1 - 2 * δ) * Real.cosh s :=
  Real.cosh_arcosh ((Real.one_le_cosh a).trans hs)

theorem le_dil (ha : 0 < a) {s : ℝ} (hs : s ∈ dilSet a δ) : a ≤ dil δ s := by
  have h1 := Real.one_le_cosh a
  rw [← Real.arcosh_cosh ha.le]
  exact (Real.arcosh_le_arcosh (by linarith) (by linarith [show Real.cosh a ≤ (1 - 2 * δ) * Real.cosh s from hs])).2 hs

theorem dil_measure (ha : 0 < a) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) :
    ((volume.restrict (Ioi (0 : ℝ))).restrict (dilSet a δ)).map (dil δ) ≤ (2 : ℝ≥0∞) • volume.restrict (Ioi (0 : ℝ)) := by
  have hr : 0 < 1 - 2 * δ := by linarith
  have hm := measurableSet_dilSet (a := a) (δ := δ)
  rw [Measure.restrict_restrict hm]
  set E := dilSet a δ ∩ Ioi 0 with hE
  have hEm : MeasurableSet E := hm.inter measurableSet_Ioi
  have hc1 : 1 < Real.cosh a := Real.one_lt_cosh.2 ha.ne'
  have hd : ∀ s ∈ E, HasDerivWithinAt (dil δ) ((√(((1 - 2 * δ) * Real.cosh s) ^ 2 - 1))⁻¹ * ((1 - 2 * δ) * Real.sinh s)) E s := fun s hs =>
    ((Real.hasDerivAt_arcosh (show _ ∈ Ioi 1 from hc1.trans_le hs.1)).comp s ((Real.hasDerivAt_cosh s).const_mul _)).hasDerivWithinAt
  have hinj : InjOn (dil δ) E := fun x hx y hy h => by
    have h3 := congrArg Real.cosh h
    rw [cosh_dil hx.1, cosh_dil hy.1] at h3
    exact Real.cosh_injOn (show (0 : ℝ) ≤ x from le_of_lt hx.2) (show (0 : ℝ) ≤ y from le_of_lt hy.2) (mul_left_cancel₀ hr.ne' h3)
  have hge : ∀ s ∈ E, (1 : ℝ) / 2 ≤ |(√(((1 - 2 * δ) * Real.cosh s) ^ 2 - 1))⁻¹ * ((1 - 2 * δ) * Real.sinh s)| := fun s hs => by
    have hs0 : 0 < Real.sinh s := Real.sinh_pos_iff.2 hs.2
    have h3 : 1 < (1 - 2 * δ) * Real.cosh s := hc1.trans_le hs.1
    have h4 : 0 < √(((1 - 2 * δ) * Real.cosh s) ^ 2 - 1) := Real.sqrt_pos.2 (by nlinarith)
    have h5 : √(((1 - 2 * δ) * Real.cosh s) ^ 2 - 1) ≤ Real.sinh s := by
      rw [Real.sqrt_le_left hs0.le, Real.sinh_sq]
      have : ((1 - 2 * δ) * Real.cosh s) ^ 2 ≤ (1 * Real.cosh s) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right (by linarith) (Real.cosh_pos s).le) 2
      linarith
    rw [abs_of_pos (by positivity), inv_mul_eq_div, div_le_div_iff₀ (by norm_num) h4]
    nlinarith
  refine Measure.le_iff.2 fun A hA => ?_
  rw [Measure.map_apply measurable_dil hA, Measure.smul_apply, smul_eq_mul]
  have e1 := lintegral_image_eq_lintegral_abs_deriv_mul hEm hd hinj (A.indicator 1)
  calc volume.restrict E (dil δ ⁻¹' A) = ∫⁻ s in E, (dil δ ⁻¹' A).indicator 1 s := (lintegral_indicator_one (measurable_dil hA)).symm
    _ ≤ ∫⁻ s in E, 2 * (ENNReal.ofReal |(√(((1 - 2 * δ) * Real.cosh s) ^ 2 - 1))⁻¹ * ((1 - 2 * δ) * Real.sinh s)| *
          A.indicator 1 (dil δ s)) := by
        refine setLIntegral_mono' hEm fun s hs => ?_
        rw [← mul_assoc]
        change A.indicator 1 (dil δ s) ≤ _
        refine le_mul_of_one_le_left' ?_
        calc (1 : ℝ≥0∞) = ENNReal.ofReal (2 * (1 / 2)) := by norm_num
          _ = 2 * ENNReal.ofReal (1 / 2) := by rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
          _ ≤ _ := by gcongr; exact hge s hs
    _ = 2 * ∫⁻ x in dil δ '' E, A.indicator 1 x := by rw [lintegral_const_mul' _ _ (by simp), e1]
    _ ≤ 2 * ∫⁻ x in Ioi 0, A.indicator 1 x := by
        gcongr
        rintro _ ⟨s, hs, rfl⟩
        exact ha.trans_le (le_dil ha hs.1)
    _ = _ := by rw [lintegral_indicator_one hA]

/-- The dilation on `H`. -/
theorem exists_dil (ha : 0 < a) (h1 : 0 < δ) (h2 : δ ≤ 1 / 4) : ∃ D : H →L[ℝ] H, ‖D‖ ≤ 2 ∧ ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[mu] f →
    D u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p => f (dil δ p.1, p.2)) p := by
  have hm : MeasurableSet (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_dilSet.prod .univ
  set Θ : ℝ × ℝ → ℝ × ℝ := fun p => (dil δ p.1, p.2) with hΘ
  have hΘm : Measurable Θ := (measurable_dil.comp measurable_fst).prodMk measurable_snd
  have hle : (mu.restrict (dilSet a δ ×ˢ univ)).map Θ ≤ (2 : ℝ≥0∞) • mu := by
    rw [mu_eq, ← Measure.prod_restrict, Measure.restrict_univ]
    have h3 := Measure.map_prod_map ((volume.restrict (Ioi (0 : ℝ))).restrict (dilSet a δ)) nu (measurable_dil (δ := δ)) measurable_id
    rw [Measure.map_id] at h3
    have h4 : Θ = Prod.map (dil δ) id := rfl
    rw [h4, ← h3, ← Measure.prod_smul_left]
    exact Measure.prod_mono (dil_measure ha h1 h2) le_rfl
  have hac : (mu.restrict (dilSet a δ ×ˢ univ)).map Θ ≪ mu := (Measure.absolutelyContinuous_of_le hle).trans (Measure.smul_absolutelyContinuous)
  have hq : QuasiMeasurePreserving Θ (mu.restrict (dilSet a δ ×ˢ univ)) mu := ⟨hΘm, hac⟩
  have hcongr : ∀ f f' : ℝ × ℝ → ℝ, f =ᵐ[mu] f' →
      (dilSet a δ ×ˢ univ).indicator (fun p => f (Θ p)) =ᵐ[mu] (dilSet a δ ×ˢ univ).indicator (fun p => f' (Θ p)) := fun f f' h => by
    filter_upwards [(ae_restrict_iff' hm).1 (hq.ae h)] with p h3
    by_cases h4 : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ))
    · rw [indicator_of_mem h4, indicator_of_mem h4, h3 h4]
    · rw [indicator_of_notMem h4, indicator_of_notMem h4]
  obtain ⟨D, hD, hD'⟩ := exists_clm (μ := mu) (ν := mu) (fun h => (dilSet a δ ×ˢ univ).indicator fun p => h (Θ p)) zero_le_two
    (fun h hh => (aestronglyMeasurable_indicator_iff hm).2 (hh.aestronglyMeasurable.comp_quasiMeasurePreserving hq))
    (fun h h' _ _ => .of_forall fun p => by
      by_cases h4 : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) <;> simp [indicator, h4])
    (fun x h _ => .of_forall fun p => by
      by_cases h4 : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) <;> simp [indicator, h4])
    hcongr (fun h hh => by
      have e1 : ∀ p, ENNReal.ofReal ((dilSet a δ ×ˢ univ).indicator (fun p => h (Θ p)) p ^ 2) =
          (dilSet a δ ×ˢ univ).indicator (fun p => ENNReal.ofReal (h (Θ p) ^ 2)) p := fun p => by
        by_cases h4 : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ)) <;> simp [indicator, h4]
      simp_rw [e1]
      rw [lintegral_indicator hm]
      have hh' : AEMeasurable (fun p => ENNReal.ofReal (h p ^ 2)) mu := by have := hh.aestronglyMeasurable.aemeasurable; fun_prop
      rw [← lintegral_map' (hh'.mono_ac hac) hΘm.aemeasurable]
      refine (lintegral_mono' hle le_rfl).trans ?_
      rw [lintegral_smul_measure, smul_eq_mul]
      gcongr
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
      exact ENNReal.ofReal_le_ofReal (by norm_num))
  exact ⟨D, hD', fun u f hf => (hD u).trans (hcongr _ _ hf)⟩

/-- The factor `sinh s / sinh σ` of the outputs. -/
noncomputable def jac (a δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1)) p

theorem measurable_jac : Measurable (jac a δ) := by
  have h1 : Measurable Real.sinh := Real.continuous_sinh.measurable
  have h2 := measurable_dil (δ := δ)
  exact Measurable.indicator (by fun_prop) (measurableSet_dilSet.prod .univ)

theorem jac_bound (ha : 0 < a) (h2 : δ ≤ 1 / 4) (p : ℝ × ℝ) (hp : 0 < p.1) : |jac a δ p| ≤ 2 * (1 + 1 / Real.sinh a) := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  unfold jac
  by_cases h : p ∈ (dilSet a δ ×ˢ univ : Set (ℝ × ℝ))
  · rw [indicator_of_mem h]
    have h3 := le_dil ha h.1
    have h4 := cosh_dil h.1
    have h5 : Real.sinh a ≤ Real.sinh (dil δ p.1) := Real.sinh_le_sinh.2 h3
    have h6 : 0 < Real.sinh (dil δ p.1) := hsa.trans_le h5
    have h7 : 0 < Real.sinh p.1 := Real.sinh_pos_iff.2 hp
    have h8 := (Real.sinh_lt_cosh p.1).le
    have h9 : Real.cosh (dil δ p.1) ≤ 1 + Real.sinh (dil δ p.1) := by
      have := Real.cosh_sq (dil δ p.1); nlinarith [Real.cosh_pos (dil δ p.1)]
    have h10 : Real.sinh p.1 ≤ 2 * (1 + Real.sinh (dil δ p.1)) := by nlinarith [Real.cosh_pos p.1]
    rw [abs_of_pos (by positivity), div_le_iff₀ h6]
    refine h10.trans ?_
    have : 1 ≤ 1 / Real.sinh a * Real.sinh (dil δ p.1) := by rw [one_div, inv_mul_eq_div, one_le_div hsa]; exact h5
    nlinarith
  · rw [indicator_of_notMem h, abs_zero]; positivity

/-- The three operators, with bounds for `S` and `O` that do not depend on `δ`. The formulas hold for every representative. -/
theorem exists_ops (ha : 0 < a) {Q Q₁ : ℝ × ℝ → ℝ} (hQ : IsDisc Q) (hQ₁ : IsDisc Q₁) (c : ℝ) : ∃ C, ∀ δ, 0 < δ → δ ≤ 1 / 4 →
    ∃ S O T : H →L[ℝ] H, ‖S‖ ≤ C ∧ ‖O‖ ≤ C ∧ ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[mu] f →
      (S u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p =>
        ∫ t', ker (cosker Q) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * f (dil δ p.1, t') ∂nu) p) ∧
      (O u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) *
        ∫ t', ker (cosker Q) δ (δ * c ^ 2 / 2) (p, t') * Real.sin p.2 * f (dil δ p.1, t') ∂nu) p) ∧
      (T u =ᵐ[mu] fun p => (dilSet a δ ×ˢ univ).indicator (fun p => Real.sinh p.1 / Real.sinh (dil δ p.1) * Real.sin p.2 *
        ∫ t', ker (cosker Q₁) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * f (dil δ p.1, t') ∂nu) p) := by
  classical
  obtain ⟨M, hM, hMb⟩ := hQ.bound
  obtain ⟨M₁, hM₁, hMb₁⟩ := hQ₁.bound
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.2 ha
  set B := 2 * (1 + 1 / Real.sinh a) with hB
  have hB0 : 0 ≤ B := by positivity
  refine ⟨√(4 * (2 * M) * (4 * (2 * M))) * 2 + B * (√(28 * (2 * M) * (2 * (2 * M))) * 2), fun δ h1 h2 => ?_⟩
  obtain ⟨D, hD, hDf⟩ := exists_dil ha h1 h2
  have hkm : ∀ Q : ℝ × ℝ → ℝ, IsDisc Q → Measurable (ker (cosker Q) δ (δ * c ^ 2 / 2)) := fun Q hQ =>
    measurable_ker (continuous_cosker hQ.1).measurable _ _
  have hin : ∀ (Q : ℝ × ℝ → ℝ) (M : ℝ), IsDisc Q → 0 ≤ M → (∀ w, |Q w| ≤ M) → ∃ K : H →L[ℝ] H, (∀ u : H, K u =ᵐ[mu] fun p =>
      ∫ t', ker (cosker Q) δ (δ * c ^ 2 / 2) (p, t') * Real.sin t' * u (p.1, t') ∂nu) ∧ ‖K‖ ≤ √(4 * (2 * M) * (4 * (2 * M))) :=
    fun Q M hQ hM hb => by
      obtain ⟨b1, b2⟩ := ker_in h1 h2 (by positivity : 0 ≤ 2 * M) (cosker_bound hb) (cosker_zero hQ) (δ * c ^ 2 / 2)
      have hk := hkm Q hQ
      have h3 := exists_fib (ρ := volume.restrict (Ioi (0 : ℝ))) (τ := nu)
        (k := fun x => ker (cosker Q) δ (δ * c ^ 2 / 2) x * Real.sin x.2) (by fun_prop)
        (by positivity : 0 ≤ 4 * (2 * M)) (by positivity : 0 ≤ 4 * (2 * M)) (.of_forall b1)
        (.of_forall fun s => (ae_restrict_mem measurableSet_Ioo).mono fun t' ht' => b2 s t' ht')
      rw [← mu_eq] at h3
      exact h3
  obtain ⟨K, hK, hK'⟩ := hin Q M hQ hM hMb
  obtain ⟨K₁, hK₁, -⟩ := hin Q₁ M₁ hQ₁ hM₁ hMb₁
  obtain ⟨L, hL, hL'⟩ : ∃ K : H →L[ℝ] H, (∀ u : H, K u =ᵐ[mu] fun p =>
      ∫ t', ker (cosker Q) δ (δ * c ^ 2 / 2) (p, t') * Real.sin p.2 * u (p.1, t') ∂nu) ∧ ‖K‖ ≤ √(28 * (2 * M) * (2 * (2 * M))) := by
    obtain ⟨b1, b2⟩ := ker_out h1 h2 (by positivity : 0 ≤ 2 * M) (cosker_bound hMb) (cosker_zero hQ) (δ * c ^ 2 / 2)
    have hk := hkm Q hQ
    have h3 := exists_fib (ρ := volume.restrict (Ioi (0 : ℝ))) (τ := nu)
      (k := fun x => ker (cosker Q) δ (δ * c ^ 2 / 2) x * Real.sin x.1.2) (by fun_prop)
      (by positivity : 0 ≤ 28 * (2 * M)) (by positivity : 0 ≤ 2 * (2 * M))
      (by rw [← mu_eq]; exact ae_mem_strip.mono fun p hp => b1 p.1 p.2 hp.2)
      (.of_forall fun s => .of_forall fun t' => b2 s t')
    rw [← mu_eq] at h3
    exact h3
  obtain ⟨J, hJ, hJ'⟩ := exists_mul (a := jac a δ) hB0 measurable_jac.aestronglyMeasurable
    (ae_mem_strip.mono fun p hp => jac_bound ha h2 p hp.1)
  obtain ⟨J₁, hJ₁, -⟩ := exists_mul (a := fun p => jac a δ p * Real.sin p.2) hB0
    (by have := measurable_jac (a := a) (δ := δ); exact (by fun_prop : Measurable fun p : ℝ × ℝ => jac a δ p * Real.sin p.2).aestronglyMeasurable)
    (ae_mem_strip.mono fun p hp => by
      rw [abs_mul]
      exact (mul_le_mul (jac_bound ha h2 p hp.1) (Real.abs_sin_le_one _) (abs_nonneg _) hB0).trans_eq (mul_one _))
  -- the slices of the dilation
  have hsl : ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[mu] f → ∀ᵐ p ∂mu, ∀ᵐ t' ∂nu, D u (p.1, t') = if p.1 ∈ dilSet a δ then f (dil δ p.1, t') else 0 :=
    fun u f hf => by
      filter_upwards [fib_ae (hDf u f hf)] with p hp
      filter_upwards [hp] with t' h3
      rw [h3]; by_cases h4 : p.1 ∈ dilSet a δ <;> simp [indicator, h4]
  have hint : ∀ (k : ℝ → ℝ) (u : H) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      (∀ᵐ t' ∂nu, D u (p.1, t') = if p.1 ∈ dilSet a δ then f (dil δ p.1, t') else 0) →
      ∫ t', k t' * D u (p.1, t') ∂nu = if p.1 ∈ dilSet a δ then ∫ t', k t' * f (dil δ p.1, t') ∂nu else 0 := fun k u f p hp => by
    split_ifs with h4
    · exact integral_congr_ae (hp.mono fun t' h5 => by simp only [h5, h4, ite_true])
    · exact integral_eq_zero_of_ae (hp.mono fun t' h5 => by simp only [h5, h4, ite_false, mul_zero, Pi.zero_apply])
  refine ⟨K.comp D, J.comp (L.comp D), J₁.comp (K₁.comp D), ?_, ?_, fun u f hf => ⟨?_, ?_, ?_⟩⟩
  · refine (K.opNorm_comp_le D).trans ((mul_le_mul hK' hD (norm_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
    have : 0 ≤ B * (√(28 * (2 * M) * (2 * (2 * M))) * 2) := by positivity
    linarith
  · refine (J.opNorm_comp_le _).trans ((mul_le_mul hJ' ((L.opNorm_comp_le D).trans
      (mul_le_mul hL' hD (norm_nonneg _) (Real.sqrt_nonneg _))) (norm_nonneg _) hB0).trans ?_)
    have : 0 ≤ √(4 * (2 * M) * (4 * (2 * M))) * 2 := by positivity
    linarith
  · filter_upwards [hK (D u), hsl u f hf] with p e1 e2
    rw [ContinuousLinearMap.comp_apply, e1, hint _ u f p e2]
    by_cases h4 : p.1 ∈ dilSet a δ <;> simp [indicator, h4]
  · filter_upwards [hJ (L (D u)), hL (D u), hsl u f hf] with p e0 e1 e2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e0, e1, hint _ u f p e2]
    by_cases h4 : p.1 ∈ dilSet a δ <;> simp [indicator, h4, jac]
  · filter_upwards [hJ₁ (K₁ (D u)), hK₁ (D u), hsl u f hf] with p e0 e1 e2
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, e0, e1, hint _ u f p e2]
    by_cases h4 : p.1 ∈ dilSet a δ <;> simp [indicator, h4, jac]

end HalfStrip.Tail
