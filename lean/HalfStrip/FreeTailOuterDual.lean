/-
The outer part of a tail, 21: the duality of multipliers in `L²`, and the real function that a multiplier makes from a test function.
-/
import HalfStrip.FreeTailOuterRiesz

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ}

theorem fourierInv_ae {h : ℝ → ℂ} (h1 : Integrable h) (A : Lp ℂ 2 (volume : Measure ℝ)) (hA : A =ᵐ[volume] h) :
    (𝓕⁻ A : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun y => wv h (4 * Real.pi * y) := by
  have hc : Continuous fun y => wv h (4 * Real.pi * y) := (continuous_wv h1).comp (by fun_prop)
  refine ae_eq_of_integral_contDiff_smul_eq ((Lp.memLp _).locallyIntegrable (by norm_num)) hc.locallyIntegrable fun g hg hgc => ?_
  obtain ⟨G, hG⟩ := test_schwartz (g := fun x => (g x : ℂ)) (Complex.ofRealCLM.contDiff.comp hg) (hgc.comp_left (g := fun x : ℝ => (x : ℂ)) rfl)
  have e := congrArg (fun T => T G) (Lp.fourierInv_toTemperedDistribution_eq A)
  simp only [TemperedDistribution.fourierInv_apply, Lp.toTemperedDistribution_apply] at e
  have hn : Integrable fun x => h (-x) := h1.comp_neg
  have wn : ∀ y, 𝓕 (fun x => h (-x)) y = wv h (4 * Real.pi * y) := by
    intro y
    rw [fourier_eq_wv, wv, wv, ← integral_neg_eq_self]
    congr 1; ext x; rw [neg_neg]; congr 2; push_cast; ring
  calc ∫ x : ℝ, g x • (𝓕⁻ A : Lp ℂ 2 (volume : Measure ℝ)) x = ∫ x : ℝ, G x • (𝓕⁻ A : Lp ℂ 2 (volume : Measure ℝ)) x := by
        congr 1; ext x; rw [hG]; simp
    _ = ∫ x : ℝ, (𝓕⁻ G) x • A x := e.symm
    _ = ∫ x : ℝ, 𝓕 (G : ℝ → ℂ) (-x) * h x := by
        refine integral_congr_ae ?_
        filter_upwards [hA] with x hx
        rw [hx, SchwartzMap.fourierInv_coe, Real.fourierInv_eq_fourier_neg, smul_eq_mul]
    _ = ∫ x : ℝ, 𝓕 (G : ℝ → ℂ) x * h (-x) := by
        rw [← integral_neg_eq_self]; simp only [neg_neg]
    _ = ∫ x : ℝ, G x * 𝓕 (fun x => h (-x)) x := by
        have := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume) Real.continuous_fourierChar
          (by fun_prop) (G.integrable) hn
        simpa [Real.fourier_eq, VectorFourier.fourierIntegral, real_inner_comm] using this
    _ = _ := by congr 1; ext x; rw [hG, wn]; simp

/-- Duality of two multipliers with conjugate symbols. -/
theorem pair_core {a : ℝ → ℂ} {A B A' B' : Lp ℂ 2 (volume : Measure ℝ)} (h : (𝓕 B : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ => a ξ * (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) ξ)
    (h' : (𝓕 B' : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ => starRingEnd ℂ (a ξ) * (𝓕 A' : Lp ℂ 2 (volume : Measure ℝ)) ξ) :
    inner ℂ A' B = inner ℂ B' A := by
  rw [← Lp.inner_fourier_eq, ← Lp.inner_fourier_eq B', L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [h, h'] with ξ h1 h2
  rw [h1, h2]; simp; ring

theorem inner_real {A B : Lp ℂ 2 (volume : Measure ℝ)} {g : ℝ → ℝ} {u : ℝ → ℂ} (hA : A =ᵐ[volume] fun U => (g U : ℂ)) (hB : B =ᵐ[volume] u) :
    inner ℂ A B = ∫ U, (g U : ℂ) * u U := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hA, hB] with U h1 h2
  rw [h1, h2]; simp [mul_comm]

theorem isMul_dual {a : ℝ → ℂ} {g u ψ φ : ℝ → ℝ} (h : IsMul a g u) (h' : IsMul (fun ξ => starRingEnd ℂ (a ξ)) ψ φ) : ∫ U, u U * ψ U = ∫ U, g U * φ U := by
  obtain ⟨A, B, hA, hB, e⟩ := h
  obtain ⟨A', B', hA', hB', e'⟩ := h'
  have := pair_core e e'
  rw [inner_real hA' hB, inner_real hB' hA] at this
  have h2 : ((∫ U, ψ U * u U : ℝ) : ℂ) = ((∫ U, φ U * g U : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]; push_cast; exact this
  simpa only [mul_comm] using Complex.ofReal_injective h2

theorem isMul_sub {a a' : ℝ → ℂ} {g u u' : ℝ → ℝ} (h : IsMul a g u) (h' : IsMul a' g u') : IsMul (fun ξ => a ξ - a' ξ) g fun U => u U - u' U := by
  obtain ⟨A, B, hA, hB, e⟩ := h
  obtain ⟨A', B', hA', hB', e'⟩ := h'
  have hAA : A' = A := Lp.ext (hA'.trans hA.symm)
  subst hAA
  refine ⟨A', B - B', hA, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_sub B B', hB, hB'] with U h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; push_cast; rfl
  · have hs : 𝓕 (B - B') = 𝓕 B - 𝓕 B' := (Lp.fourierTransformₗᵢ ℝ ℂ).map_sub B B'
    rw [hs]
    filter_upwards [Lp.coeFn_sub (𝓕 B) (𝓕 B'), e, e'] with ξ h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]; ring

theorem wv_conj {h : ℝ → ℂ} (U : ℝ) : starRingEnd ℂ (wv h U) = wv (fun x => starRingEnd ℂ (h (-x))) U := by
  rw [wv, wv, ← integral_conj, ← integral_neg_eq_self]
  congr 1; ext x
  rw [map_mul, ← Complex.exp_conj]; congr 2
  simp only [map_div₀, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]; push_cast; ring

/-- A multiplier with a symmetric symbol makes a real function from a real test function. -/
theorem exists_symbol {m : ℝ → ℂ} (hm : Measurable m) {M : ℝ} (hM : ∀ ξ, ‖m ξ‖ ≤ M) (her : ∀ ξ, m (-ξ) = starRingEnd ℂ (m ξ)) {ψ : ℝ → ℝ} (hψ : Bdd fun U => (ψ U : ℂ))
    (hi : Integrable (𝓕 fun U => (ψ U : ℂ))) : ∃ φ : ℝ → ℝ, IsMul m ψ φ ∧ ∀ U, (φ U : ℂ) = wv (fun ξ => m ξ * 𝓕 (fun U => (ψ U : ℂ)) ξ) (4 * Real.pi * U) := by
  set F := 𝓕 (fun U => (ψ U : ℂ)) with hF
  set A := (hψ.memLp 2).toLp _ with hA
  have eA : A =ᵐ[volume] fun U => (ψ U : ℂ) := (hψ.memLp 2).coeFn_toLp
  have eF : (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] F := fourier_ae hψ.integrable A eA
  have hF2 : MemLp F 2 := (memLp_congr_ae eF).mp (Lp.memLp _)
  have hh2 : MemLp (fun ξ => m ξ * F ξ) 2 := by
    refine MemLp.of_le_mul (c := M) hF2 (hm.aestronglyMeasurable.mul hF2.aestronglyMeasurable) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
  have hh1 : Integrable (fun ξ => m ξ * F ξ) := hi.bdd_mul hm.aestronglyMeasurable (ae_of_all _ hM)
  have hB := fourierInv_ae hh1 _ hh2.coeFn_toLp
  have real : ∀ U, starRingEnd ℂ (wv (fun ξ => m ξ * F ξ) U) = wv (fun ξ => m ξ * F ξ) U := by
    intro U
    rw [wv_conj]; congr 1; ext ξ
    rw [map_mul, her, Complex.conj_conj, hF, fourier_eq_wv, fourier_eq_wv, wv_conj]; congr 1
    rw [wv, wv, ← integral_neg_eq_self]; congr 1; ext x
    rw [neg_neg, Complex.conj_ofReal]; congr 1
    congr 1; push_cast; ring
  refine ⟨fun U => (wv (fun ξ => m ξ * F ξ) (4 * Real.pi * U)).re, ⟨A, 𝓕⁻ (hh2.toLp _), eA, ?_, ?_⟩, fun U => Complex.conj_eq_iff_re.mp (real _)⟩
  · filter_upwards [hB] with U hU
    rw [hU]; exact (Complex.conj_eq_iff_re.mp (real _)).symm
  · rw [FourierTransform.fourier_fourierInv_eq]
    filter_upwards [hh2.coeFn_toLp, eF] with ξ h1 h2
    rw [h1, h2]

theorem fourier_test {ψ : ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) (hs : HasCompactSupport ψ) : (Bdd fun U => (ψ U : ℂ)) ∧ Integrable (𝓕 fun U => (ψ U : ℂ)) := by
  obtain ⟨G, hG⟩ := test_schwartz (g := fun x => (ψ x : ℂ)) (Complex.ofRealCLM.contDiff.comp h) (hs.comp_left (g := fun x : ℝ => (x : ℂ)) rfl)
  have e : (fun U => (ψ U : ℂ)) = G := funext fun x => (hG x).symm
  constructor
  · obtain ⟨C, hC⟩ := hs.exists_bound_of_continuous h.continuous
    obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall 0
    refine ⟨Complex.measurable_ofReal.comp h.continuous.measurable, ⟨C, fun U => by rw [Complex.norm_real]; exact hC U⟩, R, fun U hU => ?_⟩
    have h0 : ψ U = 0 := image_eq_zero_of_notMem_tsupport fun hh => by have := hR hh; simp at this; linarith
    simp only [h0, Complex.ofReal_zero]
  · rw [e, ← SchwartzMap.fourier_coe]; exact (𝓕 G).integrable

end HalfStrip.FreeTail.Outer
