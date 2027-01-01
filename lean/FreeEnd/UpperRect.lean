/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: products on the long rectangle `(b, T) × (0, π)`
as vectors of `H`, and their inner products.
-/
import FreeEnd.UpperErr

namespace FreeEnd.Upper

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

variable {b T : ℝ} {f f' β β' : ℝ → ℝ}

/-- The product `f((s - b) / (T - b)) β(t)` on the rectangle, zero outside. -/
noncomputable def rect (b T : ℝ) (f β : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (Ioc b T).indicator (fun s => f ((s - b) / (T - b))) p.1 * β p.2

theorem memLp_rect (hf : Continuous f) (hβ : Continuous β) (b T : ℝ) : MemLp (rect b T f β) 2 (volume.restrict strip) := by
  have hm : Measurable (rect b T f β) :=
    (((hf.comp (by fun_prop : Continuous fun s => (s - b) / (T - b))).measurable.indicator measurableSet_Ioc).comp measurable_fst).mul
      (hβ.measurable.comp measurable_snd)
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf.continuousOn (s := Icc 0 1))
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ.continuousOn (s := Icc 0 Real.pi))
  refine memLp_of_weight (B := |B| * |D| * (1 + |T|)) hm.aestronglyMeasurable fun p hp => ?_
  have hs : 0 < p.1 := hp.1
  unfold rect
  by_cases h : p.1 ∈ Ioc b T
  · rw [indicator_of_mem h, abs_mul]
    refine weight_le hs.le (h.2.trans (le_abs_self T)) (by positivity) ?_
    have h0 : 0 < T - b := by linarith [h.1, h.2]
    refine mul_le_mul ((hB _ ⟨div_nonneg (by linarith [h.1]) h0.le, (div_le_one h0).2 (by linarith [h.2])⟩).trans (le_abs_self B))
      ((hD p.2 ⟨hp.2.1.le, hp.2.2.le⟩).trans (le_abs_self D)) (abs_nonneg _) (abs_nonneg _)
  · rw [indicator_of_notMem h, zero_mul, abs_zero]; positivity

theorem integral_rect (hb : 0 ≤ b) (hbT : b < T) (f f' β β' : ℝ → ℝ) : ∫ p in strip, rect b T f β p * rect b T f' β' p =
    (T - b) * (∫ x in (0 : ℝ)..1, f x * f' x) * ∫ t in (0 : ℝ)..Real.pi, β t * β' t := by
  have h0 := sub_pos.2 hbT
  have e1 : ∀ p : ℝ × ℝ, rect b T f β p * rect b T f' β' p =
      (Ioc b T).indicator (fun s => f ((s - b) / (T - b)) * f' ((s - b) / (T - b))) p.1 * (β p.2 * β' p.2) := fun p => by
    unfold rect
    by_cases h : p.1 ∈ Ioc b T
    · simp only [indicator_of_mem h]; ring
    · simp only [indicator_of_notMem h]; ring
  simp only [e1]
  rw [strip, Measure.volume_eq_prod, ← Measure.prod_restrict,
    integral_prod_mul (f := (Ioc b T).indicator fun s => f ((s - b) / (T - b)) * f' ((s - b) / (T - b))) (g := fun t => β t * β' t),
    setIntegral_indicator measurableSet_Ioc, show Ioi (0 : ℝ) ∩ Ioc b T = Ioc b T from inter_eq_right.2 fun s hs => hb.trans_lt hs.1,
    ← intervalIntegral.integral_of_le hbT.le, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le Real.pi_pos.le]
  congr 1
  have e2 := intervalIntegral.integral_comp_div_sub (a := b) (b := T) (fun x => f x * f' x) h0.ne' (b / (T - b))
  simp only [← sub_div, sub_self, div_self h0.ne', smul_eq_mul] at e2
  exact e2

theorem inner_toLp {f g : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict strip)) (hg : MemLp g 2 (volume.restrict strip)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ p in strip, f p * g p := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h1 h2
  rw [h1, h2]
  exact mul_comm _ _

/-- The main term of the image. -/
theorem main_eq (l : Prop) (k r b T : ℝ) (p : ℝ × ℝ) :
    2 * (amp' l k b T p.1 * (r * Real.cos (r * p.2))) = rect b T (md' l k) (fun t => 2 * r / (T - b) * Real.cos (r * t)) p := by
  unfold amp' rect
  by_cases h : p.1 ∈ Ioc b T
  · simp only [indicator_of_mem h]; ring
  · simp only [indicator_of_notMem h]; ring

/-- On the rectangle the trial function is the product. -/
theorem trial_mul_rect (l : Prop) (k r c : ℝ) (P A : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    trial l k r b T c P A p * rect b T f β p = rect b T (md l k) (fun t => Real.sin (r * t)) p * rect b T f β p := by
  unfold rect
  by_cases h : p.1 ∈ Ioc b T
  · have e : trial l k r b T c P A p = md l k ((p.1 - b) / (T - b)) * Real.sin (r * p.2) := by
      unfold trial rest
      rw [amp_mid h.1.le h.2, cutoff_one h.2, cutoff_zero (by linarith [h.1])]; ring
    simp only [indicator_of_mem h, e]
  · simp only [indicator_of_notMem h]; ring

end FreeEnd.Upper
