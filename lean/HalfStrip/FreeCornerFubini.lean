/-
The solution of `F_{st} = u - κ W₀ F` with zero data on `s = 0` and `t = 0` at the free corner (Lemma 4.1 of `patterns.tex`): the integral of
`Q(z) u` over the past. Both directions follow from the integral of `κ W₀ Q(z)` over rectangles and a change of the order of integration.
-/
import HalfStrip.FreeCornerKernel
import HalfStrip.LocalSchur
import HalfStrip.LocalOp

namespace HalfStrip.FreeCorner

open MeasureTheory Set HalfStrip.Corner

/-- The solution operator: the integral of the Riemann function against `u` over the past. -/
noncomputable def rop (h : ℕ) (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := ∫ q in box p.1 p.2, ker h p q * u q

/-- The change of the order of integration over the past. -/
theorem swap_past {s t C : ℝ} {K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hK : Measurable K)
    (hC : ∀ q ∈ box s t, ∀ r ∈ box q.1 q.2, |K (q, r)| ≤ C) {v : ℝ × ℝ → ℝ} (hv : IntegrableOn v (box s t)) :
    IntegrableOn (fun q => ∫ r in box q.1 q.2, K (q, r) * v r) (box s t) ∧
      IntegrableOn (fun r => (∫ q in Ioc r.1 s ×ˢ Ioc r.2 t, K (q, r)) * v r) (box s t) ∧
      ∫ q in box s t, ∫ r in box q.1 q.2, K (q, r) * v r = ∫ r in box s t, (∫ q in Ioc r.1 s ×ˢ Ioc r.2 t, K (q, r)) * v r := by
  set μ := volume.restrict (box s t) with hμ
  set P : Set ((ℝ × ℝ) × (ℝ × ℝ)) := {x | x.2 ∈ box x.1.1 x.1.2} with hP
  set G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun x => P.indicator K x * v x.2 with hG
  have hmem : ∀ᵐ p ∂μ, p ∈ box s t := ae_restrict_mem (measurableSet_box s t)
  have hmem2 : ∀ᵐ x ∂μ.prod μ, x.1 ∈ box s t := Measure.quasiMeasurePreserving_fst.ae hmem
  have hGi : Integrable G (μ.prod μ) := by
    refine Integrable.bdd_mul (c := |C|) (hv.comp_snd μ) (hK.indicator measurableSet_past).aestronglyMeasurable (hmem2.mono fun x hx => ?_)
    by_cases h : x ∈ P
    · rw [indicator_of_mem h]; exact (hC x.1 hx x.2 h).trans (le_abs_self _)
    · rw [indicator_of_notMem h, norm_zero]; exact abs_nonneg _
  have e1 : ∀ q ∈ box s t, ∫ r, G (q, r) ∂μ = ∫ r in box q.1 q.2, K (q, r) * v r := fun q hq => by
    have : ∀ r, G (q, r) = (box q.1 q.2).indicator (fun r => K (q, r) * v r) r := fun r => by
      by_cases h : r ∈ box q.1 q.2
      · rw [indicator_of_mem h]; simp only [hG]; rw [indicator_of_mem (show (q, r) ∈ P from h)]
      · rw [indicator_of_notMem h]; simp only [hG]; rw [indicator_of_notMem (show (q, r) ∉ P from h), zero_mul]
    simp_rw [this]
    rw [setIntegral_indicator (measurableSet_box _ _), inter_eq_self_of_subset_right (box_subset hq)]
  have e2 : ∀ r ∈ box s t, ∫ q, G (q, r) ∂μ = (∫ q in Ioc r.1 s ×ˢ Ioc r.2 t, K (q, r)) * v r := fun r hr => by
    have hm : MeasurableSet {q : ℝ × ℝ | r ∈ box q.1 q.2} := measurableSet_past.preimage (measurable_id.prodMk measurable_const)
    have : ∀ q, G (q, r) = {q : ℝ × ℝ | r ∈ box q.1 q.2}.indicator (fun q => K (q, r)) q * v r := fun q => rfl
    simp_rw [this]
    rw [integral_mul_const, setIntegral_indicator hm]
    congr 1
    refine setIntegral_congr_set ?_
    filter_upwards [ae_fst_ne r.1, ae_snd_ne r.2] with q h1 h2
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · exact ⟨⟨lt_of_le_of_ne h.2.1.2 (Ne.symm h1), h.1.1.2⟩, lt_of_le_of_ne h.2.2.2 (Ne.symm h2), h.1.2.2⟩
    · exact ⟨⟨⟨hr.1.1.trans h.1.1, h.1.2⟩, hr.2.1.trans h.2.1, h.2.2⟩, ⟨hr.1.1, h.1.1.le⟩, hr.2.1, h.2.1.le⟩
  refine ⟨hGi.integral_prod_left.congr (hmem.mono e1), hGi.integral_prod_right.congr (hmem.mono e2), ?_⟩
  rw [← integral_congr_ae (hmem.mono e1), ← integral_congr_ae (hmem.mono e2)]
  exact integral_integral_swap hGi

theorem exists_fw_bound (h : ℕ) (s : ℝ) {t : ℝ} (ht : t < Real.pi) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box s t, |fw h p| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 s ×ˢ Icc 0 t : Set (ℝ × ℝ))).exists_bound_of_continuousOn
    ((continuousOn_fw h).mono fun p hp => lt_of_le_of_lt hp.2.2 ht)
  exact ⟨|C|, abs_nonneg _, fun p hp => (hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩).trans (le_abs_self _)⟩

theorem integrableOn_ker_mul (h : ℕ) {p : ℝ × ℝ} (hp : p.2 ≤ Real.pi) {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u (box p.1 p.2)) :
    IntegrableOn (fun q => ker h p q * u q) (box p.1 p.2) := by
  obtain ⟨C, -, hC⟩ := exists_ker_bound h
  exact Integrable.bdd_mul (c := C) hu ((measurable_ker h).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_box _ _)).mono fun q hq => hC p q hq hp)

/-- The solution operator solves the equation, in the form of a double primitive. -/
theorem dprim_rop (h : ℕ) {s t : ℝ} (ht : t < Real.pi) {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u (box s t)) :
    IntegrableOn (fun q => fw h q * rop h u q) (box s t) ∧ dprim (fun q => u q - fw h q * rop h u q) (s, t) = rop h u (s, t) := by
  obtain ⟨C, hC0, hC⟩ := exists_ker_bound h
  obtain ⟨D, hD0, hD⟩ := exists_fw_bound h s ht
  obtain ⟨h1, h2, h3⟩ := swap_past (s := s) (t := t) (C := D * C) (K := fun x => fw h x.1 * ker h x.1 x.2)
    (((measurable_fw h).comp measurable_fst).mul (measurable_ker h)) (fun q hq r hr => by
      rw [abs_mul]; exact mul_le_mul (hD q hq) (hC q r hr (hq.2.2.trans ht.le)) (abs_nonneg _) hD0) hu
  have e : ∀ q, ∫ r in box q.1 q.2, fw h q * ker h q r * u r = fw h q * rop h u q := fun q => by
    rw [rop, ← integral_const_mul]; exact integral_congr_ae (.of_forall fun r => mul_assoc _ _ _)
  simp only [e] at h1 h3
  refine ⟨h1, ?_⟩
  rw [dprim]
  simp only
  rw [integral_sub hu h1, h3, ← integral_sub hu h2, rop]
  refine setIntegral_congr_fun (measurableSet_box _ _) fun r hr => ?_
  simp only
  rw [integral_rect h (hr.2.2.trans_lt ht) hr.1.2 hr.2.2 ht, ker_fst h (p := (r.1, t)) (q := r) rfl, ker_fst h (p := (r.1, r.2)) (q := r) rfl,
    ker_snd h (p := (s, r.2)) (q := r) rfl]
  ring

/-- Each double primitive is the solution for its own data. -/
theorem rop_repr (h : ℕ) {s t : ℝ} (ht : t < Real.pi) {v : ℝ × ℝ → ℝ} (hv : IntegrableOn v (box s t)) :
    rop h (fun q => v q + fw h q * dprim v q) (s, t) = dprim v (s, t) := by
  obtain ⟨C, hC0, hC⟩ := exists_ker_bound h
  obtain ⟨D, hD0, hD⟩ := exists_fw_bound h s ht
  obtain ⟨h1, h2, h3⟩ := swap_past (s := s) (t := t) (C := D * C) (K := fun x => fw h x.1 * ker h x.1 (s, t))
    (((measurable_fw h).comp measurable_fst).mul ((measurable_ker h).comp (measurable_fst.prodMk measurable_const))) (fun q hq r hr => by
      rw [abs_mul, ker_comm]; exact mul_le_mul (hD q hq) (hC (s, t) q hq ht.le) (abs_nonneg _) hD0) hv
  have e : ∀ q, ∫ r in box q.1 q.2, fw h q * ker h q (s, t) * v r = ker h (s, t) q * (fw h q * dprim v q) := fun q => by
    rw [integral_const_mul, dprim, ker_comm]; ring
  simp only [e] at h1 h3
  have h4 := integrableOn_ker_mul h (p := (s, t)) ht.le hv
  have e2 : rop h (fun q => v q + fw h q * dprim v q) (s, t) =
      ∫ q in box s t, (ker h (s, t) q * v q + ker h (s, t) q * (fw h q * dprim v q)) :=
    integral_congr_ae (.of_forall fun q => mul_add _ _ _)
  rw [e2, integral_add h4 h1, h3, ← integral_add h4 h2, dprim]
  refine setIntegral_congr_fun (measurableSet_box _ _) fun r hr => ?_
  simp only
  rw [integral_rect h (q := (s, t)) ht hr.1.2 hr.2.2 ht, ker_snd h (p := (r.1, t)) (q := (s, t)) rfl,
    ker_fst h (p := (s, t)) (q := (s, t)) rfl, ker_fst h (p := (s, r.2)) (q := (s, t)) rfl,
    ker_comm h _ (s, t)]
  ring

end HalfStrip.FreeCorner
