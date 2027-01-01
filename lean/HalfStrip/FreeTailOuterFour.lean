/-
The outer part of a tail, 1: the Fourier integral `∫ e^{ixU/2} h(x) dx` on integrable functions, with Plancherel's formula, and its relation to the
Fourier transform on `L²(ℝ)`.
-/
import HalfStrip.FreeTailSymbols

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff ENNReal

/-- `∫ e^{ixU/2} h(x) dx`. -/
noncomputable def wv (h : ℝ → ℂ) (U : ℝ) : ℂ := ∫ x : ℝ, Complex.exp (Complex.I * x * U / 2) * h x

theorem norm_wexp (x U : ℝ) : ‖Complex.exp (Complex.I * x * U / 2)‖ = 1 := by
  have : Complex.I * x * U / 2 = ((x * U / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.norm_exp_ofReal_mul_I]

theorem wv_eq_fourier (h : ℝ → ℂ) (U : ℝ) : wv h U = 𝓕 h (-(U / (4 * Real.pi))) := by
  rw [wv, Real.fourier_real_eq_integral_exp_smul]
  congr 1; ext x
  rw [smul_eq_mul]
  congr 2
  have := Real.pi_ne_zero
  push_cast
  field_simp
  ring

theorem fourier_eq_wv (h : ℝ → ℂ) (ξ : ℝ) : 𝓕 h ξ = wv h (-(4 * Real.pi * ξ)) := by
  rw [wv_eq_fourier]; have := Real.pi_ne_zero; field_simp

theorem wexp_cont : Continuous fun p : ℝ × ℝ => Complex.exp (Complex.I * p.1 * p.2 / 2) := by fun_prop

theorem wv_integrand {h : ℝ → ℂ} (hh : Integrable h) (U : ℝ) : Integrable fun x : ℝ => Complex.exp (Complex.I * x * U / 2) * h x := by
  refine hh.bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun x => (norm_wexp x U).le)

theorem norm_wv_le (h : ℝ → ℂ) (U : ℝ) : ‖wv h U‖ ≤ ∫ x : ℝ, ‖h x‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  congr with x; rw [norm_mul, norm_wexp, one_mul]

theorem continuous_wv {h : ℝ → ℂ} (hh : Integrable h) : Continuous (wv h) := by
  refine continuous_of_dominated (bound := fun x => ‖h x‖) (fun U => (wv_integrand hh U).1) (fun U => ae_of_all _ fun x => ?_) hh.norm
    (ae_of_all _ fun x => by fun_prop)
  rw [norm_mul, norm_wexp, one_mul]

theorem wv_add {h k : ℝ → ℂ} (hh : Integrable h) (hk : Integrable k) (U : ℝ) : wv (fun x => h x + k x) U = wv h U + wv k U := by
  simp only [wv, mul_add]; exact integral_add (wv_integrand hh U) (wv_integrand hk U)

theorem wv_sub {h k : ℝ → ℂ} (hh : Integrable h) (hk : Integrable k) (U : ℝ) : wv (fun x => h x - k x) U = wv h U - wv k U := by
  simp only [wv, mul_sub]; exact integral_sub (wv_integrand hh U) (wv_integrand hk U)

theorem wv_const_mul (a : ℂ) (h : ℝ → ℂ) (U : ℝ) : wv (fun x => a * h x) U = a * wv h U := by
  simp only [wv]; rw [← integral_const_mul]; congr 1; ext x; ring

/-- The exchange formula. -/
theorem integral_wv_mul {h k : ℝ → ℂ} (hh : Integrable h) (hk : Integrable k) : ∫ U : ℝ, wv h U * k U = ∫ x : ℝ, h x * wv k x := by
  have hi : Integrable (Function.uncurry fun U x : ℝ => Complex.exp (Complex.I * x * U / 2) * (h x * k U)) (volume.prod volume) := by
    refine ((hk.mul_prod hh).congr (ae_of_all _ fun p => mul_comm _ _)).bdd_mul (c := 1) (by fun_prop) (ae_of_all _ fun p => (norm_wexp p.2 p.1).le)
  calc ∫ U : ℝ, wv h U * k U = ∫ U : ℝ, ∫ x : ℝ, Complex.exp (Complex.I * x * U / 2) * (h x * k U) := by
        congr 1; ext U; rw [wv, ← integral_mul_const]; congr 1; ext x; ring
    _ = ∫ x : ℝ, ∫ U : ℝ, Complex.exp (Complex.I * x * U / 2) * (h x * k U) := integral_integral_swap hi
    _ = _ := by
        congr 1; ext x; rw [wv, ← integral_const_mul]; congr 1; ext U
        rw [show Complex.I * (x : ℂ) * U / 2 = Complex.I * U * x / 2 by ring]; ring

/-- A test function as a Schwartz function. -/
theorem test_schwartz {g : ℝ → ℂ} (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) : ∃ G : SchwartzMap ℝ ℂ, ∀ x, G x = g x :=
  ⟨hc.toSchwartzMap hg, fun _ => rfl⟩

/-- On `L¹ ∩ L²` the Fourier transform of `L²` is the integral. -/
theorem fourier_ae {u : ℝ → ℂ} (h1 : Integrable u) (A : Lp ℂ 2 (volume : Measure ℝ)) (hA : A =ᵐ[volume] u) :
    (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] 𝓕 u := by
  have hc : Continuous (𝓕 u) := by
    rw [show 𝓕 u = fun ξ => wv u (-(4 * Real.pi * ξ)) from funext fun ξ => fourier_eq_wv u ξ]
    exact (continuous_wv h1).comp (by fun_prop)
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgc => ?_
  obtain ⟨G, hG⟩ := test_schwartz (g := fun x => (g x : ℂ)) (Complex.ofRealCLM.contDiff.comp hg) (hgc.comp_left (g := fun x : ℝ => (x : ℂ)) rfl)
  have e := congrArg (fun T => T G) (Lp.fourier_toTemperedDistribution_eq A)
  simp only [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply] at e
  calc ∫ x : ℝ, g x • (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) x = ∫ x : ℝ, G x • (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) x := by
        congr 1; ext x; rw [hG]; simp
    _ = ∫ x : ℝ, (𝓕 G) x • A x := e.symm
    _ = ∫ x : ℝ, 𝓕 (G : ℝ → ℂ) x * u x := by
        refine integral_congr_ae ?_
        filter_upwards [hA] with x hx
        rw [hx, SchwartzMap.fourier_coe, smul_eq_mul]
    _ = ∫ x : ℝ, G x * 𝓕 u x := by
        have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar
          (by fun_prop) (G.integrable) h1
        simpa [Real.fourier_eq, VectorFourier.fourierIntegral, real_inner_comm] using this
    _ = _ := by congr 1; ext x; rw [hG]; simp

/-- Plancherel's formula. -/
theorem lintegral_wv {h : ℝ → ℂ} (h1 : Integrable h) (h2 : MemLp h 2) : ∫⁻ U, ‖wv h U‖ₑ ^ 2 = ENNReal.ofReal (4 * Real.pi) * ∫⁻ x, ‖h x‖ₑ ^ 2 := by
  have key : ∫⁻ ξ, ‖𝓕 h ξ‖ₑ ^ 2 = ∫⁻ x, ‖h x‖ₑ ^ 2 := by
    have e := Lp.norm_fourier_eq (h2.toLp h)
    have aux : ∀ (B : Lp ℂ 2 (volume : Measure ℝ)) (b : ℝ → ℂ), B =ᵐ[volume] b → ∫⁻ x, ‖b x‖ₑ ^ 2 = ENNReal.ofReal ‖B‖ ^ 2 := by
      intro B b hB
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _), eLpNorm_congr_ae hB, eLpNorm_eq_lintegral_rpow_enorm_toReal (by simp) (by simp)]
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      · simp
      · exact (Lp.aestronglyMeasurable B).congr hB
    rw [aux _ _ (fourier_ae h1 _ h2.coeFn_toLp), aux _ _ h2.coeFn_toLp, e]
  have hpi := Real.pi_pos
  have hne : (-(4 * Real.pi)⁻¹ : ℝ) ≠ 0 := neg_ne_zero.mpr (by positivity)
  have : ∫⁻ U, ‖wv h U‖ₑ ^ 2 = ∫⁻ U, (fun ξ => ‖𝓕 h ξ‖ₑ ^ 2) ((-(4 * Real.pi)⁻¹) * U) := by
    congr 1; ext U; simp only [wv_eq_fourier]; congr 4; field_simp
  rw [this, ← key]
  have hm := Real.map_volume_mul_left (a := -(4 * Real.pi)⁻¹) hne
  have hmeas : MeasurableEmbedding fun U : ℝ => -(4 * Real.pi)⁻¹ * U :=
    (Homeomorph.mulLeft₀ (-(4 * Real.pi)⁻¹ : ℝ) hne).measurableEmbedding
  rw [← hmeas.lintegral_map (fun ξ => ‖𝓕 h ξ‖ₑ ^ 2), hm, lintegral_smul_measure]
  congr 2
  rw [abs_inv, abs_neg, abs_inv, inv_inv, abs_of_pos (by positivity)]

end HalfStrip.FreeTail.Outer
