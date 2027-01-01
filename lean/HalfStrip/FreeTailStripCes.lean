/-
Tools for the passage `δ → 0`: logarithmic means of a convergent function, Cauchy-Schwarz with a weight on the band, and norms by slices.
For Section 3 of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripMul
import HalfStrip.FreeTailStripNorm

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- If the logarithmic means of a convergent function are bounded, the limit has the same bound. -/
theorem mean_limit {φ : ℝ → ℝ} {A D : ℝ} (h1 : ∀ L, 1 ≤ L → IntegrableOn φ (Ioc (Real.exp (-L)) 1)) (h2 : Tendsto φ (𝓝[>] 0) (𝓝 A))
    (h3 : ∀ L, 1 ≤ L → |∫ δ in Ioc (Real.exp (-L)) 1, (L * δ)⁻¹ * φ δ| ≤ D) : |A| ≤ D := by
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨x, hx, hx'⟩ : ∃ x > 0, ∀ δ ∈ Ioc 0 x, |φ δ - A| ≤ η := by
    have h4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |φ δ - A| ≤ η := by
      filter_upwards [(Metric.tendsto_nhds.1 h2) η hη] with δ h; exact (Real.dist_eq _ _ ▸ h).le
    obtain ⟨x, hx, h5⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 h4
    exact ⟨x, hx, fun δ hδ => h5 hδ⟩
  set L₀ := max 1 (-Real.log x) with hL₀
  have h01 : 1 ≤ L₀ := le_max_left _ _
  have h0x : Real.exp (-L₀) ≤ x := by
    rw [← Real.le_log_iff_exp_le hx]; linarith [le_max_right 1 (-Real.log x)]
  set y := Real.exp (-L₀) with hy
  have hy0 : 0 < y := Real.exp_pos _
  have hy1 : y ≤ 1 := by rw [hy, Real.exp_le_one_iff]; linarith
  set Q := ∫ δ in Ioc y 1, δ⁻¹ * φ δ with hQ
  have key : ∀ L, L₀ ≤ L → |A| * (L - L₀) ≤ η * (L - L₀) + |Q| + L * D := fun L hL => by
    have hL1 := h01.trans hL
    have hL0 : 0 < L := by linarith
    set z := Real.exp (-L) with hz
    have hz0 : 0 < z := Real.exp_pos _
    have hzy : z ≤ y := Real.exp_le_exp.2 (by linarith)
    have i0 : IntegrableOn (fun δ => δ⁻¹ * φ δ) (Ioc z 1) := by
      refine (h1 L hL1).bdd_mul (c := z⁻¹) (by fun_prop) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun δ hδ => ?_))
      rw [Real.norm_of_nonneg (inv_nonneg.2 (hz0.trans hδ.1).le)]
      exact inv_anti₀ hz0 hδ.1.le
    have i1 := i0.mono_set (Ioc_subset_Ioc_right hy1)
    have i2 := i0.mono_set (Ioc_subset_Ioc_left hzy)
    have e1 : ∫ δ in Ioc z 1, (L * δ)⁻¹ * φ δ = L⁻¹ * ((∫ δ in Ioc z y, δ⁻¹ * φ δ) + Q) := by
      rw [hQ, ← setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc i1 i2, Ioc_union_Ioc_eq_Ioc hzy hy1, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun δ => ?_)
      simp only; rw [mul_inv]; ring
    have i3 : IntegrableOn (fun δ : ℝ => δ⁻¹) (Ioc z y) := by
      refine (ContinuousOn.integrableOn_Icc (continuousOn_id.inv₀ fun δ hδ => (hz0.trans_le hδ.1).ne')).mono_set Ioc_subset_Icc_self
    have e2 : ∫ δ in Ioc z y, δ⁻¹ = L - L₀ := by
      rw [← intervalIntegral.integral_of_le hzy, integral_inv_of_pos hz0 hy0, Real.log_div hy0.ne' hz0.ne', hy, hz, Real.log_exp, Real.log_exp]; ring
    have e3 : |(∫ δ in Ioc z y, δ⁻¹ * φ δ) - A * (L - L₀)| ≤ η * (L - L₀) := by
      rw [← e2, ← integral_const_mul, ← integral_const_mul, ← integral_sub i1 (i3.const_mul _), ← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le (i3.const_mul η) ((ae_restrict_iff' measurableSet_Ioc).2 (.of_forall fun δ hδ => ?_))
      have h5 := hz0.trans hδ.1
      rw [Real.norm_eq_abs, show δ⁻¹ * φ δ - A * δ⁻¹ = (φ δ - A) * δ⁻¹ by ring, abs_mul, abs_of_pos (inv_pos.2 h5)]
      exact mul_le_mul_of_nonneg_right (hx' δ ⟨h5, hδ.2.trans h0x⟩) (inv_pos.2 h5).le
    have e4 := h3 L hL1
    rw [e1, abs_mul, abs_of_pos (inv_pos.2 hL0), inv_mul_le_iff₀ hL0] at e4
    have e5 : |A| * (L - L₀) = |A * (L - L₀)| := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 hL)]
    rw [e5]
    set P := ∫ δ in Ioc z y, δ⁻¹ * φ δ
    have := abs_le.1 e3
    have := abs_le.1 e4
    have := neg_abs_le Q
    have := le_abs_self Q
    exact abs_le.2 ⟨by linarith, by linarith⟩
  by_contra h4
  push Not at h4
  have h5 : 0 < |A| - (D + η) := by linarith
  set L := max L₀ ((|Q| + |A| * L₀ + 1) / (|A| - (D + η))) with hL
  have h6 := key L (le_max_left _ _)
  have h7 : |Q| + |A| * L₀ + 1 ≤ L * (|A| - (D + η)) := (div_le_iff₀ h5).1 (le_max_right _ _)
  have h8 : 0 ≤ η * L₀ := by positivity
  nlinarith

variable {c : ℝ}

/-- Cauchy-Schwarz with a weight on the band. -/
theorem band_cs {h u W : ℝ × ℝ → ℝ} (hh : Measurable h) (hu : Measurable u) (hW : Measurable W) (hW0 : ∀ p ∈ band c, 0 < W p) :
    ∫⁻ p in band c, ENNReal.ofReal |h p * u p| ≤ (∫⁻ p in band c, ENNReal.ofReal (h p ^ 2 / W p)) ^ (1 / 2 : ℝ) *
      (∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 * W p)) ^ (1 / 2 : ℝ) := by
  have h1 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (band c)) Real.HolderConjugate.two_two
    (f := fun p => ENNReal.ofReal (|h p| / √(W p))) (g := fun p => ENNReal.ofReal (|u p| * √(W p))) (by fun_prop) (by fun_prop)
  have e1 : ∀ p ∈ band c, ((fun p => ENNReal.ofReal (|h p| / √(W p))) * fun p => ENNReal.ofReal (|u p| * √(W p))) p = ENNReal.ofReal |h p * u p| := fun p hp => by
    have := Real.sqrt_pos.2 (hW0 p hp)
    simp only [Pi.mul_apply]
    rw [← ENNReal.ofReal_mul (by positivity), abs_mul]; congr 1; field_simp
  have e2 : ∀ p ∈ band c, ENNReal.ofReal (|h p| / √(W p)) ^ (2 : ℝ) = ENNReal.ofReal (h p ^ 2 / W p) := fun p hp => by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), div_pow, sq_abs, Real.sq_sqrt (hW0 p hp).le]
  have e3 : ∀ p ∈ band c, ENNReal.ofReal (|u p| * √(W p)) ^ (2 : ℝ) = ENNReal.ofReal (u p ^ 2 * W p) := fun p hp => by
    rw [ENNReal.rpow_two, ← ENNReal.ofReal_pow (by positivity), mul_pow, sq_abs, Real.sq_sqrt (hW0 p hp).le]
  have hm := measurableSet_band c
  rwa [setLIntegral_congr_fun hm e1, setLIntegral_congr_fun hm e2, setLIntegral_congr_fun hm e3] at h1

theorem lintegral_band_slices {g : ℝ × ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p in band c, g p = ∫⁻ v in Ioo (-c) c, ∫⁻ U, g (U, v) := by
  rw [band, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm' _ hg]

/-- The norm on the outputs by slices. -/
theorem norm_slices {u : ℝ × ℝ → ℝ} (hu : Measurable u) : ∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 * (bra p.1 * wall c p.2)) =
    ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (wall c v) * ∫⁻ U, ENNReal.ofReal (bra U * u (U, v) ^ 2) := by
  rw [lintegral_band_slices (by fun_prop)]
  refine lintegral_congr fun v => ?_
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun U => ?_
  rw [← ENNReal.ofReal_mul (wall_nonneg _ _)]; congr 1; ring

theorem norm_slices_le {u g : ℝ × ℝ → ℝ} (hu : Measurable u) (hg : Measurable g) {C : ℝ} (h : ∀ᵐ v ∂volume.restrict (Ioo (-c) c),
      ∫⁻ U, ENNReal.ofReal (bra U * u (U, v) ^ 2) ≤ ENNReal.ofReal C * ∫⁻ U, ENNReal.ofReal (bra U * g (U, v) ^ 2)) :
    ∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 * (bra p.1 * wall c p.2)) ≤
      ENNReal.ofReal C * ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 * (bra p.1 * wall c p.2)) := by
  rw [norm_slices hu, norm_slices hg, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae (h.mono fun v hv => ?_)
  rw [mul_left_comm]; gcongr

end HalfStrip.FreeTail.Strip
