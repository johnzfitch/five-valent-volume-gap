/-
The Fourier transform on `L²(ℝ)`: the pairing with test functions, modulation and translation, and functions that are also integrable.
-/
import HalfStrip.FreeTailDefs

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter Topology FourierTransform SchwartzMap
open scoped ContDiff

/-- Square integrable functions on the line. -/
noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The pairing of the Fourier transform with a Schwartz function. -/
theorem pairing (B : L2) (φ : 𝓢(ℝ, ℂ)) :
    ∫ x, φ x * (𝓕 B : L2) x = ∫ x, (𝓕 φ : 𝓢(ℝ, ℂ)) x * B x := by
  have h := congrArg (fun T : 𝓢'(ℝ, ℂ) => T φ) (Lp.fourier_toTemperedDistribution_eq B)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply, smul_eq_mul] at h
  exact h.symm

/-- Two locally integrable functions with the same pairings are equal almost everywhere. -/
theorem ae_eq_of_pairing {f g : ℝ → ℂ} (hf : LocallyIntegrable f) (hg : LocallyIntegrable g)
    (h : ∀ φ : 𝓢(ℝ, ℂ), ∫ x, φ x * f x = ∫ x, φ x * g x) : f =ᵐ[volume] g := by
  refine ae_eq_of_integral_contDiff_smul_eq hf hg fun ψ hψ hc => ?_
  have hc' : HasCompactSupport (fun x => (ψ x : ℂ)) := hc.comp_left (g := fun x : ℝ => (x : ℂ)) (by simp)
  have hs' : ContDiff ℝ ∞ (fun x => (ψ x : ℂ)) := Complex.ofRealCLM.contDiff.comp hψ
  simpa [Complex.real_smul] using h (hc'.toSchwartzMap hs')

theorem L2.locInt (B : L2) : LocallyIntegrable B := (Lp.memLp B).locallyIntegrable (by norm_num)

/-- Multiplication by a character becomes a translation. -/
theorem fourier_modulate (h : ℝ) (B B' : L2) (hB : B' =ᵐ[volume] fun U => (Real.fourierChar (-(h * U)) : ℂ) * B U) :
    (𝓕 B' : L2) =ᵐ[volume] fun ξ => (𝓕 B : L2) (ξ + h) := by
  have hli : LocallyIntegrable fun ξ => (𝓕 B : L2) (ξ + h) := by
    have := (Lp.memLp (𝓕 B : L2)).comp_measurePreserving (measurePreserving_add_right volume h)
    exact this.locallyIntegrable (by norm_num)
  refine ae_eq_of_pairing (L2.locInt _) hli fun φ => ?_
  let φ' : 𝓢(ℝ, ℂ) := SchwartzMap.compSubConstCLM ℂ h φ
  have e1 : ∫ x, φ x * (𝓕 B : L2) (x + h) = ∫ x, φ' x * (𝓕 B : L2) x := by
    rw [← integral_add_right_eq_self (fun x => φ' x * (𝓕 B : L2) x) h]
    simp [φ']
  rw [e1, pairing, pairing]
  refine integral_congr_ae ?_
  filter_upwards [hB] with U hU
  have e2 : (𝓕 φ' : 𝓢(ℝ, ℂ)) U = (Real.fourierChar (-(h * U)) : ℂ) * (𝓕 φ : 𝓢(ℝ, ℂ)) U := by
    rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe, Real.fourier_real_eq, Real.fourier_real_eq]
    rw [← integral_add_right_eq_self _ h, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [φ', SchwartzMap.compSubConstCLM_apply, add_sub_cancel_right, Circle.smul_def, smul_eq_mul]
    rw [← mul_assoc, ← Circle.coe_mul, ← AddChar.map_add_eq_mul]
    congr 3
    ring_nf
  rw [hU, e2]
  ring

/-- On integrable functions the transform is the integral. -/
theorem fourier_integrable (B : L2) (hB : Integrable B) : (𝓕 B : L2) =ᵐ[volume] 𝓕 (B : ℝ → ℂ) := by
  have hc : Continuous (𝓕 (B : ℝ → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar (by fun_prop) hB
  refine ae_eq_of_pairing (L2.locInt _) hc.locallyIntegrable fun φ => ?_
  rw [pairing, SchwartzMap.fourier_coe]
  have := VectorFourier.integral_fourierIntegral_smul_eq_flip (μ := volume) (ν := volume) (L := innerₗ ℝ) (f := φ) (g := B)
    Real.continuous_fourierChar (by fun_prop) φ.integrable hB
  simpa [smul_eq_mul, Real.fourier_eq, VectorFourier.fourierIntegral, real_inner_comm] using this

/-- The sup bound for integrable functions. -/
theorem fourier_enorm_le (B : L2) (hB : Integrable B) : ∀ᵐ ξ, ‖(𝓕 B : L2) ξ‖ₑ ≤ ∫⁻ U, ‖B U‖ₑ := by
  filter_upwards [fourier_integrable B hB] with ξ h
  rw [h, Real.fourier_eq]
  refine (enorm_integral_le_lintegral_enorm _).trans (le_of_eq ?_)
  refine lintegral_congr fun x => ?_
  rw [Circle.smul_def, enorm_smul]
  simp [← ofReal_norm]

/-- Plancherel for the squares. -/
theorem lintegral_sq (B : L2) : ∫⁻ ξ, ‖(𝓕 B : L2) ξ‖ₑ ^ 2 = ∫⁻ U, ‖B U‖ₑ ^ 2 := by
  have key : ∀ F : L2, ∫⁻ x, ‖F x‖ₑ ^ 2 = ‖F‖ₑ ^ 2 := fun F => by
    rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    · simp
    · exact Lp.aestronglyMeasurable F
  rw [key, key, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]

/-- Plancherel for the difference of the transform and its translate. -/
theorem lintegral_shift (B : L2) (h : ℝ) :
    ∫⁻ ξ, ‖(𝓕 B : L2) (ξ + h) - (𝓕 B : L2) ξ‖ₑ ^ 2 = ∫⁻ U, ‖(Real.fourierChar (-(h * U)) : ℂ) - 1‖ₑ ^ 2 * ‖B U‖ₑ ^ 2 := by
  have hm : MemLp (fun U => (Real.fourierChar (-(h * U)) : ℂ) * B U) 2 := by
    refine (Lp.memLp B).of_le_mul (c := 1) ?_ (Eventually.of_forall fun U => by simp)
    refine AEStronglyMeasurable.mul (Continuous.aestronglyMeasurable ?_) (Lp.aestronglyMeasurable B)
    fun_prop
  have h1 := fourier_modulate h B (hm.toLp _) hm.coeFn_toLp
  have h2 : (𝓕 (hm.toLp _ - B) : L2) = 𝓕 (hm.toLp _) - 𝓕 B := (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _
  have h3 := lintegral_sq (hm.toLp _ - B)
  rw [h2] at h3
  calc _ = ∫⁻ ξ, ‖(𝓕 (hm.toLp _) - 𝓕 B : L2) ξ‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [h1, Lp.coeFn_sub (𝓕 (hm.toLp _) : L2) (𝓕 B)] with ξ a b
        rw [b, Pi.sub_apply, a]
    _ = _ := by
        rw [h3]
        refine lintegral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp, Lp.coeFn_sub (hm.toLp _) B] with U a b
        rw [b, Pi.sub_apply, a, ← mul_pow, ← enorm_mul, sub_mul, one_mul]

end HalfStrip.FreeTail.Mul
