/-
The corner with two zero traces, part 13: the product rule for the double primitive of an integrable function and a cutoff `χ(s) ψ(t)`, and
the comparison of the potential with its model at the corner.
-/
import HalfStrip.CornerPoint
import HalfStrip.LocalPot

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem integrableOn_sprim {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) : IntegrableOn (sprim h) (box S T) := by
  refine ⟨aestronglyMeasurable_sprim hh.aestronglyMeasurable, ?_⟩
  have hm : AEMeasurable (fun p => ‖h p‖ₑ) ((volume.restrict (Ioc 0 S)).prod (volume.restrict (Ioc 0 T))) := by
    rw [← restrict_box_eq]; exact hh.aestronglyMeasurable.enorm
  have h1 : ∀ᵐ p ∂volume.restrict (box S T), ‖sprim h p‖ₑ ≤ 1 * ∫⁻ x in Ioc 0 S, ‖h (x, p.2)‖ₑ := by
    filter_upwards [ae_restrict_mem (measurableSet_box S T)] with p hp
    rw [one_mul]
    exact (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono_set (Ioc_subset_Ioc_right hp.1.2))
  refine (lintegral_mono_ae h1).trans_lt ?_
  have h2 := lintegral_prod_mul (μ := volume.restrict (Ioc 0 S)) (ν := volume.restrict (Ioc 0 T)) (f := fun _ => 1)
    (g := fun y => ∫⁻ x in Ioc 0 S, ‖h (x, y)‖ₑ) (by fun_prop) hm.lintegral_prod_left'
  rw [restrict_box_eq, h2]
  refine ENNReal.mul_lt_top (by simp) ?_
  rw [← lintegral_prod_symm _ hm, ← restrict_box_eq]
  exact hh.2

theorem integrableOn_fst_mul {f : ℝ → ℝ} (hf : Continuous f) {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) :
    IntegrableOn (fun p => f p.1 * h p) (box S T) := by
  obtain ⟨C, -, hC⟩ := exists_bound_fst hf S T
  exact hh.bdd_mul (c := C) (hf.comp continuous_fst).aestronglyMeasurable ((ae_restrict_mem (measurableSet_box S T)).mono hC)

/-- The product rule in the first variable. -/
theorem dprim_cut_fst {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {p : ℝ × ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box p.1 p.2)) :
    dprim (fun q => χ q.1 * h q + deriv χ q.1 * sprim h q) p = χ p.1 * dprim h p := by
  have hhi : Integrable h (volume.restrict (box p.1 p.2)) := hh
  have h1 : Integrable (fun q => χ q.1 * h q + deriv χ q.1 * sprim h q) (volume.restrict (box p.1 p.2)) :=
    (integrableOn_fst_mul hχ.continuous hh).add (integrableOn_fst_mul (hχ.continuous_deriv le_rfl) (integrableOn_sprim hh))
  have hsl := slice_integrable hh
  rw [restrict_box_eq] at h1 hhi
  simp only [dprim]
  rw [restrict_box_eq, integral_prod_symm _ h1, integral_prod_symm _ hhi, ← integral_const_mul]
  exact integral_congr_ae (hsl.mono fun y hy => integral_cutoff hχ hy)

theorem dprim_swap (h : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : dprim (fun q => h q.swap) p.swap = dprim h p :=
  (mp_swap_box p.2 p.1).integral_comp MeasurableEquiv.prodComm.measurableEmbedding h

theorem integrableOn_swap {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) : IntegrableOn (fun q => h q.swap) (box T S) :=
  ((mp_swap_box T S).integrable_comp hh.aestronglyMeasurable).2 hh

theorem integrableOn_tprimC {S T : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box S T)) : IntegrableOn (tprimC h) (box S T) :=
  integrableOn_swap (h := sprim fun q => h q.swap) (integrableOn_sprim (integrableOn_swap hh))

/-- The product rule in the second variable. -/
theorem dprim_cut_snd {ψ : ℝ → ℝ} (hψ : ContDiff ℝ 1 ψ) {p : ℝ × ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box p.1 p.2)) :
    dprim (fun q => ψ q.2 * h q + deriv ψ q.2 * tprimC h q) p = ψ p.2 * dprim h p := by
  have := dprim_cut_fst hψ (p := p.swap) (integrableOn_swap hh)
  rw [dprim_swap] at this
  rw [← dprim_swap]
  exact this

theorem tprimC_sprim {h : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hh : IntegrableOn h (box p.1 p.2)) : tprimC (sprim h) p = dprim h p := by
  rw [IntegrableOn, restrict_box_eq] at hh
  rw [dprim, restrict_box_eq, integral_prod_symm _ hh]
  rfl

/-- The mixed derivative of `χ(s) ψ(t) I h`. -/
noncomputable def cutH (χ ψ : ℝ → ℝ) (h : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  χ q.1 * ψ q.2 * h q + deriv χ q.1 * ψ q.2 * sprim h q + χ q.1 * deriv ψ q.2 * tprimC h q + deriv χ q.1 * deriv ψ q.2 * dprim h q

/-- **The product rule.** -/
theorem dprim_cutH {χ ψ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hψ : ContDiff ℝ 1 ψ) {p : ℝ × ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box p.1 p.2)) :
    IntegrableOn (cutH χ ψ h) (box p.1 p.2) ∧ dprim (cutH χ ψ h) p = χ p.1 * ψ p.2 * dprim h p := by
  set h₁ : ℝ × ℝ → ℝ := fun q => χ q.1 * h q + deriv χ q.1 * sprim h q with hh₁
  have i1 := integrableOn_fst_mul hχ.continuous hh
  have i2 := integrableOn_fst_mul (hχ.continuous_deriv le_rfl) (integrableOn_sprim hh)
  have i3 : IntegrableOn h₁ (box p.1 p.2) := i1.add i2
  have e1 : tprimC h₁ =ᵐ[volume.restrict (box p.1 p.2)] fun q => χ q.1 * tprimC h q + deriv χ q.1 * dprim h q := by
    have a1 := (mp_swap_box p.1 p.2).quasiMeasurePreserving.ae (sprim_add (integrableOn_swap i1) (integrableOn_swap i2))
    filter_upwards [a1, ae_restrict_mem (measurableSet_box _ _)] with q a2 a3
    have a4 : tprimC (fun q => χ q.1 * h q) q = χ q.1 * tprimC h q := integral_const_mul (χ q.1) fun y => h (q.1, y)
    have a5 : tprimC (fun q => deriv χ q.1 * sprim h q) q = deriv χ q.1 * tprimC (sprim h) q :=
      integral_const_mul (deriv χ q.1) fun y => sprim h (q.1, y)
    rw [← tprimC_sprim (hh.mono_set (box_subset a3)), ← a4, ← a5]
    exact a2
  have e2 : (fun q => ψ q.2 * h₁ q + deriv ψ q.2 * tprimC h₁ q) =ᵐ[volume.restrict (box p.1 p.2)] cutH χ ψ h := by
    filter_upwards [e1] with q hq
    rw [hq, cutH]; simp only [hh₁]; ring
  have i4 : IntegrableOn (fun q => ψ q.2 * h₁ q + deriv ψ q.2 * tprimC h₁ q) (box p.1 p.2) :=
    (integrableOn_swap (integrableOn_fst_mul hψ.continuous (integrableOn_swap i3))).add
      (integrableOn_swap (integrableOn_fst_mul (hψ.continuous_deriv le_rfl) (integrableOn_swap (integrableOn_tprimC i3))))
  refine ⟨i4.congr e2, ?_⟩
  rw [← dprim_congr e2 le_rfl le_rfl, dprim_cut_snd hψ i3, dprim_cut_fst hχ hh]; ring

/-- Half of the potential is its model at the corner up to a bounded function. -/
theorem potential_bound (m n lam c : ℝ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box 1 1, |potential m n lam c p / 2 + (4 * m ^ 2 - 1) * cw p| ≤ C := by
  obtain ⟨C, hC, h⟩ := potential_half_bound 0 0 1
  have hs1 : 0 ≤ Real.sinh 1 := Real.sinh_nonneg_iff.2 zero_le_one
  have hc1 := Real.cosh_pos 1
  refine ⟨|1 - 4 * m ^ 2| * C + Real.sinh 1 / 4 * (|lam| * c ^ 2 + c ^ 4 * Real.cosh 1 + |4 * n ^ 2 - 1|), by positivity, fun p hp => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have hpi := Real.pi_gt_three
  have h0 := h p ⟨⟨h1, h2⟩, h3, by linarith⟩
  have e0 : potential 0 (1 / 2) 0 0 p / 2 = Real.sinh p.1 * Real.sin p.2 / 4 * (1 / (Real.cosh p.1 - Real.cos p.2) ^ 2) := by
    rw [potential]; ring
  have a1 : 0 ≤ Real.sinh p.1 := Real.sinh_nonneg_iff.2 h1.le
  have a2 : 0 ≤ Real.sin p.2 := Real.sin_nonneg_of_nonneg_of_le_pi h3.le (by linarith)
  have a3 : Real.sinh p.1 ≤ Real.sinh 1 := Real.sinh_le_sinh.2 h2
  have a4 : Real.sinh p.1 * Real.sin p.2 ≤ Real.sinh 1 := by nlinarith [Real.sin_le_one p.2]
  have a5 : Real.cosh p.1 ≤ Real.cosh 1 := by rw [Real.cosh_le_cosh, abs_of_pos h1, abs_one]; exact h2
  have a6 : 0 < Real.cos p.2 := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have a7 := Real.one_le_cosh p.1
  have a8 : |(4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2| ≤ |4 * n ^ 2 - 1| := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (Real.cosh p.1 + Real.cos p.2) ^ 2)]
    exact div_le_self (abs_nonneg _) (one_le_pow₀ (by linarith))
  have a9 : |lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2)| ≤ |lam| * c ^ 2 + c ^ 4 * Real.cosh 1 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sq_nonneg c), abs_of_nonneg (by positivity : 0 ≤ c ^ 4 * (Real.cosh p.1 * Real.cos p.2))]
    have : Real.cosh p.1 * Real.cos p.2 ≤ Real.cosh 1 := by nlinarith [Real.cos_le_one p.2]
    gcongr
  have e : potential m n lam c p / 2 + (4 * m ^ 2 - 1) * cw p = (1 - 4 * m ^ 2) * (potential 0 (1 / 2) 0 0 p / 2 - cw p) +
      Real.sinh p.1 * Real.sin p.2 / 4 * ((lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2)) + (4 * n ^ 2 - 1) / (Real.cosh p.1 + Real.cos p.2) ^ 2) := by
    rw [e0, potential]; ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; gcongr
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ Real.sinh p.1 * Real.sin p.2 / 4)]
    exact mul_le_mul (by linarith) ((abs_add_le _ _).trans (add_le_add a9 a8)) (abs_nonneg _) (by positivity)

end HalfStrip.Corner
