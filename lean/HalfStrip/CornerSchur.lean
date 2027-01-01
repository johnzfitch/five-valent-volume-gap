/-
The corner with two zero traces, part 6: weighted bounds on the quadrant for the double primitive `I h` and for the two single primitives.
The weight is `w(s t)` with `w(p) p^{2γ}` decreasing, `γ > 0`; the constants depend on `γ` only.
-/
import HalfStrip.CornerChange
import HalfStrip.LocalSlice

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Schur's test for a relation between two spaces. -/
theorem schur_rel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {R : Set (α × β)}
    (hR : MeasurableSet R) {A Ω : α → ℝ≥0∞} {B ω : β → ℝ≥0∞} (hA : Measurable A) (hω : Measurable ω) (hΩ : Measurable Ω)
    (h0 : ∀ᵐ q ∂ν, ω q ≠ 0 ∧ ω q ≠ ⊤) (h1 : ∀ᵐ p ∂μ, ∫⁻ q in {q | (p, q) ∈ R}, ω q ∂ν ≤ Ω p)
    (h2 : ∀ᵐ q ∂ν, ∫⁻ p in {p | (p, q) ∈ R}, A p * Ω p ∂μ ≤ B q * ω q) {f : β → ℝ≥0∞} (hf : AEMeasurable f ν) :
    ∫⁻ p, A p * (∫⁻ q in {q | (p, q) ∈ R}, f q ∂ν) ^ 2 ∂μ ≤ ∫⁻ q, B q * f q ^ 2 ∂ν := by
  have hR1 : ∀ p, MeasurableSet {q | (p, q) ∈ R} := fun p => hR.preimage measurable_prodMk_left
  have hR2 : ∀ q, MeasurableSet {p | (p, q) ∈ R} := fun q => hR.preimage measurable_prodMk_right
  set k : α → β → ℝ≥0∞ := fun p q => R.indicator (fun x => A x.1 * Ω x.1 * (f x.2 ^ 2 / ω x.2)) (p, q) with hk
  have hkm : AEMeasurable (Function.uncurry k) (μ.prod ν) := by
    refine AEMeasurable.indicator ?_ hR
    exact ((hA.comp measurable_fst).mul (hΩ.comp measurable_fst)).aemeasurable.mul
      (((hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd).pow_const 2).div (hω.comp measurable_snd).aemeasurable)
  have hfg : AEMeasurable (fun q => f q ^ 2 / ω q) ν := (hf.pow_const 2).div hω.aemeasurable
  calc ∫⁻ p, A p * (∫⁻ q in {q | (p, q) ∈ R}, f q ∂ν) ^ 2 ∂μ ≤ ∫⁻ p, ∫⁻ q, k p q ∂ν ∂μ := by
        refine lintegral_mono_ae (h1.mono fun p hp => ?_)
        have h3 := sq_lintegral_le (ν := ν.restrict {q | (p, q) ∈ R}) (f := f) (w := ω) hf.restrict hω.aemeasurable (ae_restrict_of_ae h0)
        have h4 : ∫⁻ q, k p q ∂ν = A p * Ω p * ∫⁻ q in {q | (p, q) ∈ R}, f q ^ 2 / ω q ∂ν := by
          have : ∀ q, k p q = {q | (p, q) ∈ R}.indicator (fun q => A p * Ω p * (f q ^ 2 / ω q)) q := fun q => rfl
          simp_rw [this]
          rw [lintegral_indicator (hR1 p), lintegral_const_mul'' _ hfg.restrict]
        rw [h4, mul_assoc]
        gcongr
        exact h3.trans (by gcongr)
    _ = ∫⁻ q, ∫⁻ p, k p q ∂μ ∂ν := lintegral_lintegral_swap hkm
    _ ≤ ∫⁻ q, B q * f q ^ 2 ∂ν := by
        refine lintegral_mono_ae ?_
        filter_upwards [h0, h2] with q h0 h2
        have : ∀ p, k p q = {p | (p, q) ∈ R}.indicator (fun p => A p * Ω p) p * (f q ^ 2 / ω q) := fun p => by
          by_cases h : (p, q) ∈ R
          · rw [indicator_of_mem (show p ∈ {p | (p, q) ∈ R} from h)]; exact indicator_of_mem h _
          · rw [indicator_of_notMem (show p ∉ {p | (p, q) ∈ R} from h), zero_mul]; exact indicator_of_notMem h _
        simp_rw [this]
        rw [lintegral_mul_const _ (Measurable.indicator (f := fun p => A p * Ω p) (hA.mul hΩ) (hR2 q)), lintegral_indicator (hR2 q)]
        calc _ ≤ B q * ω q * (f q ^ 2 / ω q) := by gcongr
          _ = _ := by rw [mul_assoc, ENNReal.mul_div_cancel h0.1 h0.2]

/-- The weights. -/
structure Wt (γ : ℝ) (w : ℝ → ℝ) : Prop where
  pos : 0 < γ
  meas : Measurable w
  nonneg : ∀ p, 0 < p → 0 ≤ w p
  anti : ∀ p p', 0 < p → p ≤ p' → w p' * p' ^ (2 * γ) ≤ w p * p ^ (2 * γ)

theorem Wt.le {γ : ℝ} {w : ℝ → ℝ} (h : Wt γ w) {p p' : ℝ} (hp : 0 < p) (hpp : p ≤ p') : w p' ≤ w p * p ^ (2 * γ) * p' ^ (-(2 * γ)) := by
  have hp' := hp.trans_le hpp
  rw [Real.rpow_neg hp'.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  exact h.anti p p' hp hpp

theorem wt_isWt {ε γ₁ γ₂ : ℝ} (hε : 0 ≤ ε) (h1 : 0 < γ₁) (h2 : γ₁ ≤ γ₂) : Wt γ₁ (wt ε γ₁ γ₂) := by
  refine ⟨h1, by unfold wt; fun_prop, fun p hp => by unfold wt; positivity, fun p p' hp hpp => ?_⟩
  have hp' := hp.trans_le hpp
  have e : ∀ q : ℝ, 0 < q → wt ε γ₁ γ₂ q * q ^ (2 * γ₁) = (q ^ (2 * γ₂ - 2 * γ₁) + ε)⁻¹ := fun q hq => by
    have : q ^ (2 * γ₂) = q ^ (2 * γ₂ - 2 * γ₁) * q ^ (2 * γ₁) := by rw [← Real.rpow_add hq]; ring_nf
    rw [wt, this, ← add_mul, mul_inv, mul_assoc, inv_mul_cancel₀ (by positivity), mul_one]
  rw [e p hp, e p' hp']
  refine inv_anti₀ (by positivity) ?_
  gcongr
  linarith

theorem lintegral_Ioc_rpow {γ s : ℝ} (hγ : 0 < γ) (hs : 0 ≤ s) :
    ∫⁻ x in Ioc 0 s, ENNReal.ofReal (x ^ (γ - 1)) = ENNReal.ofReal (s ^ γ / γ) := by
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (γ - 1)) volume 0 s := intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [← ofReal_integral_eq_lintegral_ofReal ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).1 h1)
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => Real.rpow_nonneg hx.1.le _), ← intervalIntegral.integral_of_le hs,
    integral_rpow (.inl (by linarith))]
  congr 1
  rw [sub_add_cancel, Real.zero_rpow hγ.ne', sub_zero]

theorem lintegral_Ici_rpow {γ a : ℝ} (hγ : 0 < γ) (ha : 0 < a) :
    ∫⁻ x in Ici a, ENNReal.ofReal (x ^ (-γ - 1)) = ENNReal.ofReal (a ^ (-γ) / γ) := by
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, ← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by linarith) ha)
    ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => Real.rpow_nonneg (ha.trans hx).le _), integral_Ioi_rpow_of_lt (by linarith) ha]
  congr 1
  rw [sub_add_cancel, neg_div_neg_eq]

theorem ofReal_mul3 {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : ENNReal.ofReal (a * b * c) = ENNReal.ofReal a * (ENNReal.ofReal b * ENNReal.ofReal c) := by
  rw [mul_assoc, ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

/-- **The double primitive.** -/
theorem lintegral_dprim_wt {γ : ℝ} {w : ℝ → ℝ} (hw : Wt γ w) {h : ℝ × ℝ → ℝ} (hh : AEStronglyMeasurable h (volume.restrict quad)) :
    ∫⁻ p in quad, ENNReal.ofReal (w (p.1 * p.2) / (p.1 * p.2) * dprim h p ^ 2) ≤
      ENNReal.ofReal (1 / γ ^ 4) * ∫⁻ p in quad, ENNReal.ofReal (w (p.1 * p.2) * (p.1 * p.2) * h p ^ 2) := by
  have hγ := hw.pos
  have hm := hw.meas
  have hR : MeasurableSet {x : (ℝ × ℝ) × (ℝ × ℝ) | x.2 ∈ box x.1.1 x.1.2} := measurableSet_past
  have hr : ∀ p : ℝ × ℝ, (volume.restrict quad).restrict {q | q ∈ box p.1 p.2} =
      volume.restrict (box p.1 p.2) := fun p => by
    rw [Measure.restrict_restrict (show MeasurableSet {q | q ∈ box p.1 p.2} from measurableSet_box _ _)]
    congr 1
    exact inter_eq_self_of_subset_left fun q hq => ⟨hq.1.1, hq.2.1⟩
  have key := schur_rel (μ := volume.restrict quad) (ν := volume.restrict quad) (f := fun q => ENNReal.ofReal |h q|) hR
    (A := fun p => ENNReal.ofReal (w (p.1 * p.2) / (p.1 * p.2)))
    (ω := fun q => ENNReal.ofReal (q.1 ^ (γ - 1)) * ENNReal.ofReal (q.2 ^ (γ - 1)))
    (Ω := fun p => ENNReal.ofReal (p.1 ^ γ / γ) * ENNReal.ofReal (p.2 ^ γ / γ))
    (B := fun q => ENNReal.ofReal (1 / γ ^ 4) * ENNReal.ofReal (w (q.1 * q.2) * (q.1 * q.2)))
    (by fun_prop) (by fun_prop) (by fun_prop) ?_ ?_ ?_ (by have := hh.aemeasurable; fun_prop)
  · simp only [mem_ofPred_eq] at key
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_quad fun p hp => ?_).trans (key.trans_eq (setLIntegral_congr_fun measurableSet_quad fun q hq => ?_))
    · have h1 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
      have := hw.nonneg _ h1
      rw [hr, ENNReal.ofReal_mul (by positivity), ← sq_abs (dprim h p), ENNReal.ofReal_pow (abs_nonneg _)]
      gcongr
      exact ofReal_abs_dprim_le h p
    · have h1 : 0 < q.1 * q.2 := mul_pos hq.1 hq.2
      have := hw.nonneg _ h1
      rw [mul_assoc, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, ← ENNReal.ofReal_mul (by positivity)]
  · filter_upwards [ae_restrict_mem measurableSet_quad] with q hq
    have h1 : (0 : ℝ) < q.1 := hq.1
    have h2 : (0 : ℝ) < q.2 := hq.2
    exact ⟨mul_ne_zero (by simpa using by positivity) (by simpa using by positivity), ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top⟩
  · filter_upwards [ae_restrict_mem measurableSet_quad] with p hp
    have h1 : (0 : ℝ) < p.1 := hp.1
    have h2 : (0 : ℝ) < p.2 := hp.2
    rw [hr, restrict_box_eq, lintegral_prod_mul (f := fun x => ENNReal.ofReal (x ^ (γ - 1))) (g := fun x => ENNReal.ofReal (x ^ (γ - 1)))
      (by fun_prop) (by fun_prop), lintegral_Ioc_rpow hγ h1.le, lintegral_Ioc_rpow hγ h2.le]
  · filter_upwards [ae_restrict_mem measurableSet_quad] with q hq
    have h1 : (0 : ℝ) < q.1 := hq.1
    have h2 : (0 : ℝ) < q.2 := hq.2
    have h12 := mul_pos h1 h2
    have hw0 := hw.nonneg _ h12
    have hset : (volume.restrict quad).restrict {p : ℝ × ℝ | q ∈ box p.1 p.2} =
        (volume.restrict (Ici q.1)).prod (volume.restrict (Ici q.2)) := by
      rw [Measure.restrict_restrict measurableSet_box_past, Measure.prod_restrict]
      congr 1
      ext p
      constructor
      · rintro ⟨h3, -⟩; exact ⟨h3.1.2, h3.2.2⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨⟨h1, h3⟩, h2, h4⟩, h1.trans_le h3, h2.trans_le h4⟩
    have hCp : 0 ≤ w (q.1 * q.2) * (q.1 * q.2) ^ (2 * γ) / γ ^ 2 := by positivity
    calc _ ≤ ∫⁻ p, ENNReal.ofReal (w (q.1 * q.2) * (q.1 * q.2) ^ (2 * γ) / γ ^ 2) *
          (ENNReal.ofReal (p.1 ^ (-γ - 1)) * ENNReal.ofReal (p.2 ^ (-γ - 1))) ∂(volume.restrict (Ici q.1)).prod (volume.restrict (Ici q.2)) := by
          rw [hset]
          have hmem : ∀ᵐ p ∂(volume.restrict (Ici q.1)).prod (volume.restrict (Ici q.2)), p ∈ Ici q.1 ×ˢ Ici q.2 := by
            rw [Measure.prod_restrict]; exact ae_restrict_mem (measurableSet_Ici.prod measurableSet_Ici)
          refine lintegral_mono_ae (hmem.mono fun p hp => ?_)
          have p1 : 0 < p.1 := h1.trans_le hp.1
          have p2 : 0 < p.2 := h2.trans_le hp.2
          have p12 := mul_pos p1 p2
          have hwp := hw.nonneg _ p12
          have hle := hw.le h12 (mul_le_mul hp.1 hp.2 h2.le p1.le)
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul hCp]
          refine ENNReal.ofReal_le_ofReal ?_
          have e1 : p.1 ^ γ / γ * (p.2 ^ γ / γ) = (p.1 * p.2) ^ γ / γ ^ 2 := by rw [Real.mul_rpow p1.le p2.le]; ring
          have e2 : p.1 ^ (-γ - 1) * p.2 ^ (-γ - 1) = (p.1 * p.2) ^ (-(2 * γ)) * (p.1 * p.2) ^ γ / (p.1 * p.2) := by
            rw [← Real.mul_rpow p1.le p2.le, ← Real.rpow_add p12, ← Real.rpow_sub_one p12.ne']; ring_nf
          rw [e1, e2]
          calc _ ≤ (w (q.1 * q.2) * (q.1 * q.2) ^ (2 * γ) * (p.1 * p.2) ^ (-(2 * γ))) / (p.1 * p.2) * ((p.1 * p.2) ^ γ / γ ^ 2) := by gcongr
            _ = _ := by ring
      _ = ENNReal.ofReal (w (q.1 * q.2) * (q.1 * q.2) ^ (2 * γ) / γ ^ 2) * (ENNReal.ofReal (q.1 ^ (-γ) / γ) * ENNReal.ofReal (q.2 ^ (-γ) / γ)) := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_prod_mul (f := fun x => ENNReal.ofReal (x ^ (-γ - 1)))
            (g := fun x => ENNReal.ofReal (x ^ (-γ - 1))) (by fun_prop) (by fun_prop), lintegral_Ici_rpow hγ h1, lintegral_Ici_rpow hγ h2]
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have e1 : q.1 ^ (-γ) / γ * (q.2 ^ (-γ) / γ) = (q.1 * q.2) ^ (-γ) / γ ^ 2 := by rw [Real.mul_rpow h1.le h2.le]; ring
          have e2 : q.1 ^ (γ - 1) * q.2 ^ (γ - 1) = (q.1 * q.2) ^ (γ - 1) := (Real.mul_rpow h1.le h2.le).symm
          have e3 : (q.1 * q.2) ^ (2 * γ) * (q.1 * q.2) ^ (-γ) = (q.1 * q.2) * (q.1 * q.2) ^ (γ - 1) := by
            rw [← Real.rpow_add h12]
            nth_rw 2 [← Real.rpow_one (q.1 * q.2)]
            rw [← Real.rpow_add h12]; ring_nf
          rw [e1, e2]
          linear_combination (w (q.1 * q.2) / γ ^ 4) * e3

end HalfStrip.Corner
