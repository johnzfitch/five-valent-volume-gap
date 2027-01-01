/-
The forward half of "Completeness of Separation": two sizes that are not integrable.
-/
import Mathlib

namespace Separation.NonInt

open MeasureTheory Set Filter Topology

/-- `1 / s²` is not integrable on the triangle `0 < t < s < a`. -/
theorem corner {f : ℝ × ℝ → ℝ} {a κ : ℝ} (ha : 0 < a) (hκ : 0 < κ) (hf : IntegrableOn f (Ioo 0 a ×ˢ Ioo 0 a)) (h : ∀ s t : ℝ, 0 < t → t < s → s < a → κ / s ^ 2 ≤ f (s, t)) : False := by
  set T : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < a} with hT
  have mT : MeasurableSet T := (isOpen_lt continuous_const continuous_snd).inter ((isOpen_lt continuous_snd continuous_fst).inter (isOpen_lt continuous_fst continuous_const)) |>.measurableSet
  have sT : T ⊆ Ioo 0 a ×ˢ Ioo 0 a := fun p hp => ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, hp.1, hp.2.1.trans hp.2.2⟩
  have h1 : IntegrableOn (fun p : ℝ × ℝ => κ / p.1 ^ 2) T := by
    refine Integrable.mono' (hf.mono_set sT) (by fun_prop : Measurable fun p : ℝ × ℝ => κ / p.1 ^ 2).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem mT] with p hp
    rw [Real.norm_of_nonneg (by positivity)]
    exact h p.1 p.2 hp.1 hp.2.1 hp.2.2
  rw [← integrable_indicator_iff mT] at h1
  have h2 := h1.integral_prod_left
  have h3 : ∀ s ∈ Ioo 0 a, ∫ t, T.indicator (fun p : ℝ × ℝ => κ / p.1 ^ 2) (s, t) = κ * s ^ (-1 : ℝ) := fun s hs => by
    have e : (fun t => T.indicator (fun p : ℝ × ℝ => κ / p.1 ^ 2) (s, t)) = (Ioo 0 s).indicator fun _ => κ / s ^ 2 := by
      funext t
      by_cases ht : t ∈ Ioo 0 s
      · rw [indicator_of_mem ht, indicator_of_mem (show (s, t) ∈ T from ⟨ht.1, ht.2, hs.2⟩)]
      · rw [indicator_of_notMem ht, indicator_of_notMem fun hT => ht ⟨hT.1, hT.2.1⟩]
    have hs0 := hs.1
    rw [e, integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le hs.1.le, smul_eq_mul, Real.rpow_neg_one, sub_zero]
    field_simp
  have h4 : IntegrableOn (fun s : ℝ => κ * s ^ (-1 : ℝ)) (Ioo 0 a) := (h2.integrableOn (s := Ioo 0 a)).congr_fun (fun s hs => h3 s hs) measurableSet_Ioo
  have h5 : IntegrableOn (fun s : ℝ => s ^ (-1 : ℝ)) (Ioo 0 a) := by
    have h6 : IntegrableOn (fun s : ℝ => κ⁻¹ * (κ * s ^ (-1 : ℝ))) (Ioo 0 a) := h4.const_mul κ⁻¹
    refine h6.congr_fun (fun s _ => ?_) measurableSet_Ioo
    dsimp only; rw [inv_mul_cancel_left₀ hκ.ne']
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff ha).1 h5
  exact lt_irrefl _ this

/-- A positive constant is not integrable on a half-strip. -/
theorem strip {f : ℝ × ℝ → ℝ} {X t₁ t₂ κ : ℝ} (ht : t₁ < t₂) (hκ : 0 < κ) (hf : IntegrableOn f (Ioi X ×ˢ Ioo t₁ t₂)) (h : ∀ s t : ℝ, X < s → t₁ < t → t < t₂ → κ ≤ f (s, t)) : False := by
  have mT : MeasurableSet (Ioi X ×ˢ Ioo t₁ t₂) := measurableSet_Ioi.prod measurableSet_Ioo
  have h1 : IntegrableOn (fun _ : ℝ × ℝ => κ) (Ioi X ×ˢ Ioo t₁ t₂) := by
    refine Integrable.mono' hf aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem mT] with p hp
    rw [Real.norm_of_nonneg hκ.le]
    exact h p.1 p.2 hp.1 hp.2.1 hp.2.2
  rw [integrableOn_const_iff, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioi, Real.volume_Ioo, ENNReal.top_mul (by simpa using ht)] at h1
  simp [hκ.ne'] at h1

end Separation.NonInt
