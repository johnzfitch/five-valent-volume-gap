/-
One step of the flattening in the Fourier variable: if `u + δ j * u = g` in `L²(ℝ)`, then `û = ζ/(δ + ζ) ĝ`.
-/
import HalfStrip.FreeTailFlatFour
import HalfStrip.FreeTailFlatPos

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology FourierTransform
open scoped Interval ENNReal ContDiff Convolution

variable {a c v δ : ℝ} {g u : ℝ → ℝ}

/-- The damped kernel. -/
noncomputable def dk (c v ε : ℝ) : ℝ → ℂ := (Ici (0 : ℝ)).indicator fun x => ((Real.exp (-ε * x) * jk c v x : ℝ) : ℂ)

theorem integrable_dk (c v : ℝ) {ε : ℝ} (hε : 0 < ε) : Integrable (dk c v ε) := by
  rw [dk, integrable_indicator_iff measurableSet_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
  refine Integrable.ofReal ?_
  exact Integrable.mul_bdd (c := 1) (integrableOn_exp_mul_Ioi (by linarith) 0) (jk_cont c v).aestronglyMeasurable
    (Eventually.of_forall fun x => abs_jk_le _ _ _)

theorem fourier_dk (c v : ℝ) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    𝓕 (dk c v ε) ξ = 1 / 2 * (1 / Real.pi * H (ε + 2 * Real.pi * ξ * Complex.I) (wall c v / 2)) := by
  have ha : 0 < ((ε : ℂ) + 2 * Real.pi * ξ * Complex.I).re := by simpa using hε
  rw [← laplace_J0 ha, Real.fourier_real_eq_integral_exp_smul, ← integral_const_mul, ← integral_Ici_eq_integral_Ioi,
    ← integral_indicator measurableSet_Ici]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [dk, indicator, smul_eq_mul]
  split_ifs
  · rw [jk, show wall c v * x / 2 = wall c v / 2 * x by ring]
    push_cast
    rw [show -((ε : ℂ) + 2 * Real.pi * ξ * Complex.I) * x = -2 * Real.pi * x * ξ * Complex.I + -ε * x by ring, Complex.exp_add]
    ring
  · simp

theorem conv_dk (hu0 : ∀ U ≤ a, u U = 0) (ε U : ℝ) :
    (damp ε u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dk c v ε) U = damp ε (V (jk c v) a u) U := by
  rw [convolution_def, damp, V, ← integral_const_mul, ← integral_indicator measurableSet_Ioc, ← integral_complex_ofReal]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [ContinuousLinearMap.mul_apply', damp, dk, indicator, mem_Ici, sub_nonneg, mem_Ioc]
  by_cases h1 : a < y
  · by_cases h2 : y ≤ U
    · simp only [h1, h2, and_self, ite_true, ← Complex.ofReal_mul]
      congr 1
      rw [show -ε * U = -ε * y + -ε * (U - y) by ring, Real.exp_add]
      ring
    · simp [h2]
  · simp [hu0 y (not_lt.1 h1), h1]

theorem damped_eq (hu0 : ∀ U ≤ a, u U = 0) (hu2 : MemLp u 2) (h : ∀ U, u U + δ * V (jk c v) a u U = g U) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    𝓕 (damp ε u) ξ * (1 + δ * 𝓕 (dk c v ε) ξ) = 𝓕 (damp ε g) ξ := by
  have i1 := integrable_damp hε hu0 hu2
  have i2 := integrable_dk c v hε
  have i3 := i1.integrable_convolution (ContinuousLinearMap.mul ℂ ℂ) i2
  have e : damp ε g = damp ε u + (δ : ℂ) • (damp ε u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dk c v ε) := by
    funext U
    rw [Pi.add_apply, Pi.smul_apply, conv_dk hu0, damp, damp, damp, ← h U, smul_eq_mul]
    push_cast
    ring
  have e1 : 𝓕 (damp ε g) ξ = 𝓕 (damp ε u) ξ + (δ : ℂ) * 𝓕 (damp ε u ⋆[ContinuousLinearMap.mul ℂ ℂ, volume] dk c v ε) ξ := by
    have j1 := (Real.fourierIntegral_convergent_iff ξ).2 i1
    have j2 := (Real.fourierIntegral_convergent_iff ξ).2 i3
    rw [e, Real.fourier_eq, Real.fourier_eq, Real.fourier_eq, ← integral_const_mul, ← integral_add j1 (j2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [Pi.add_apply, Pi.smul_apply, smul_add]
    rw [smul_comm, smul_eq_mul]
  rw [e1, Real.fourier_mul_convolution_eq i1 i2]
  ring

/-- The reciprocal of the transform of the damped kernel. -/
theorem root (c v : ℝ) {ε : ℝ} (hε : 0 < ε) {ξ : ℝ} (hξ : ξ ≠ 0) : ∃ z : ℂ, 0 ≤ z.re ∧ 0 ≤ ξ * z.im ∧
    z ^ 2 = (2 * ε + 4 * Real.pi * ξ * Complex.I) ^ 2 + (wall c v : ℂ) ^ 2 ∧ 𝓕 (dk c v ε) ξ * z = 1 := by
  have ha : 0 < ((ε : ℂ) + 2 * Real.pi * ξ * Complex.I).re := by simpa using hε
  have h1 := H_sq ha (wall c v / 2)
  have h2 := H_re ha (wall c v / 2)
  have h3 := fourier_dk c v hε ξ
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  set K := 𝓕 (dk c v ε) ξ
  have hK2 : K ^ 2 * ((2 * ε + 4 * Real.pi * ξ * Complex.I) ^ 2 + (wall c v : ℂ) ^ 2) = 1 := by
    rw [h3]
    push_cast at h1
    field_simp
    linear_combination 4 * h1
  have hK : K ≠ 0 := by
    intro h
    rw [h] at hK2
    simp at hK2
  have hKre : 0 ≤ K.re := by
    rw [h3, show (1 / 2 * (1 / Real.pi * H (ε + 2 * Real.pi * ξ * Complex.I) (wall c v / 2)) : ℂ) =
      ((1 / 2 * (1 / Real.pi) : ℝ) : ℂ) * H (ε + 2 * Real.pi * ξ * Complex.I) (wall c v / 2) by push_cast; ring, Complex.re_ofReal_mul]
    positivity
  have hz : 0 ≤ (K⁻¹).re := by
    rw [Complex.inv_re]
    exact div_nonneg hKre (Complex.normSq_nonneg _)
  have hsq : K⁻¹ ^ 2 = (2 * ε + 4 * Real.pi * ξ * Complex.I) ^ 2 + (wall c v : ℂ) ^ 2 := by
    rw [inv_pow]
    exact inv_eq_of_mul_eq_one_right hK2
  refine ⟨K⁻¹, hz, ?_, hsq, mul_inv_cancel₀ hK⟩
  have him := congrArg Complex.im hsq
  have e : ((2 * ε + 4 * Real.pi * ξ * Complex.I) ^ 2 + (wall c v : ℂ) ^ 2 : ℂ) =
      (((2 * ε) ^ 2 - (4 * Real.pi * ξ) ^ 2 + wall c v ^ 2 : ℝ) : ℂ) + ((16 * Real.pi * ε * ξ : ℝ) : ℂ) * Complex.I := by
    push_cast
    linear_combination (4 * Real.pi * ξ : ℂ) ^ 2 * Complex.I_sq
  rw [e, sq, Complex.mul_im, Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im] at him
  by_contra hc
  have h5 : 0 < Real.pi * ε * ξ ^ 2 := by positivity
  have h6 := mul_nonpos_of_nonneg_of_nonpos hz (not_le.1 hc).le
  have h7 : 2 * (K⁻¹.re * (ξ * K⁻¹.im)) = 16 * (Real.pi * ε * ξ ^ 2) := by linear_combination ξ * him
  linarith

theorem eq_toLp {h : ℝ → ℝ} (h2 : MemLp (damp 0 h) 2) {A : L2} (hA : A =ᵐ[volume] fun U => (h U : ℂ)) : A = h2.toLp (damp 0 h) := by
  refine Lp.ext (hA.trans ?_)
  rw [← damp_zero]
  exact h2.coeFn_toLp.symm

/-- One step of the flattening has the symbol `ζ/(δ + ζ)`. -/
theorem mult_step (ha : 0 ≤ a) (hδ : 0 < δ) (hum : Measurable u) (hu0 : ∀ U ≤ a, u U = 0) (hu2 : MemLp u 2) (hgm : Measurable g)
    (hg0 : ∀ U ≤ a, g U = 0) (hg2 : MemLp g 2) (h : ∀ U, u U + δ * V (jk c v) a u U = g U) {A G : L2}
    (hA : A =ᵐ[volume] fun U => (u U : ℂ)) (hG : G =ᵐ[volume] fun U => (g U : ℂ)) :
    ((𝓕 A : L2) : ℝ → ℂ) =ᵐ[volume] fun ξ => zeta (wall c v) ξ / (δ + zeta (wall c v) ξ) * (𝓕 G : L2) ξ := by
  set ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε : ∀ n, 0 < ε n := fun n => by positivity
  have hl : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have tA := (continuous_fourier.tendsto _).comp (tendsto_damp ha (fun n => (hε n).le) hl hum hu0 hu2)
  have tG := (continuous_fourier.tendsto _).comp (tendsto_damp ha (fun n => (hε n).le) hl hgm hg0 hg2)
  rw [← eq_toLp _ hA] at tA
  rw [← eq_toLp _ hG] at tG
  obtain ⟨ns, hns, cA⟩ := (tendstoInMeasure_of_tendsto_Lp tA).exists_seq_tendsto_ae
  obtain ⟨ms, hms, cG⟩ := (tendstoInMeasure_of_tendsto_Lp (tG.comp hns.tendsto_atTop)).exists_seq_tendsto_ae
  have eA : ∀ᵐ ξ : ℝ, ∀ n, (𝓕 ((memLp_damp ha (hε n).le hum hu0 hu2).toLp (damp (ε n) u)) : L2) ξ = 𝓕 (damp (ε n) u) ξ := by
    rw [ae_all_iff]
    intro n
    have hc := (memLp_damp ha (hε n).le hum hu0 hu2).coeFn_toLp
    filter_upwards [fourier_ae_eq _ ((integrable_damp (hε n) hu0 hu2).congr hc.symm)] with ξ h1
    rw [h1, Real.fourier_congr_ae hc]
  have eG : ∀ᵐ ξ : ℝ, ∀ n, (𝓕 ((memLp_damp ha (hε n).le hgm hg0 hg2).toLp (damp (ε n) g)) : L2) ξ = 𝓕 (damp (ε n) g) ξ := by
    rw [ae_all_iff]
    intro n
    have hc := (memLp_damp ha (hε n).le hgm hg0 hg2).coeFn_toLp
    filter_upwards [fourier_ae_eq _ ((integrable_damp (hε n) hg0 hg2).congr hc.symm)] with ξ h1
    rw [h1, Real.fourier_congr_ae hc]
  have hne : ∀ᵐ ξ : ℝ, ξ ∉ ({0, wall c v / (4 * Real.pi), -(wall c v) / (4 * Real.pi)} : Set ℝ) :=
    (measure_eq_zero_iff_ae_notMem).1 (Set.Finite.measure_zero (by simp) _)
  filter_upwards [cA, cG, eA, eG, hne] with ξ lA lG eA eG hne
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  obtain ⟨hξ, n1, n2⟩ := hne
  have hw : 0 ≤ wall c v := Real.sqrt_nonneg _
  set ζ := zeta (wall c v) ξ
  have hsq : ζ ^ 2 = (wall c v : ℂ) ^ 2 - ((4 * Real.pi * ξ : ℝ) : ℂ) ^ 2 := zeta_sq hw hξ
  have hζ : ζ ≠ 0 := by
    intro h0
    rw [h0, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_sub] at hsq
    have h1 : wall c v ^ 2 - (4 * Real.pi * ξ) ^ 2 = 0 := by exact_mod_cast (by simpa using hsq.symm : ((wall c v ^ 2 - (4 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) = 0)
    have h2 : (wall c v - 4 * Real.pi * ξ) * (wall c v + 4 * Real.pi * ξ) = 0 := by linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact n1 (by field_simp; linarith)
    · exact n2 (by field_simp; linarith)
  choose z z1 z2 z3 z4 using fun n => root c v (hε n) hξ
  have hz : Tendsto z atTop (𝓝 ζ) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h1 : Tendsto (fun n => ‖z n ^ 2 - ζ ^ 2‖ / ‖ζ‖) atTop (𝓝 0) := by
      have h2 : Continuous fun e : ℝ => ‖((2 * e + 4 * Real.pi * ξ * Complex.I) ^ 2 + (wall c v : ℂ) ^ 2 : ℂ) - ζ ^ 2‖ / ‖ζ‖ := by fun_prop
      have h3 := (h2.tendsto 0).comp hl
      have h4 : ‖((2 * (0 : ℝ) + 4 * Real.pi * ξ * Complex.I) ^ 2 + (wall c v : ℂ) ^ 2 : ℂ) - ζ ^ 2‖ / ‖ζ‖ = 0 := by
        rw [hsq, div_eq_zero_iff, norm_eq_zero]
        left
        push_cast
        linear_combination (4 * Real.pi * ξ : ℂ) ^ 2 * Complex.I_sq
      rw [h4] at h3
      refine h3.congr fun n => ?_
      rw [z3]
      rfl
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
    rw [le_div_iff₀ (norm_pos_iff.2 hζ)]
    exact norm_sub_zeta_le hξ (z1 n) (z2 n)
  have hD := delta_add_zeta_ne hδ (wall c v) ξ
  have key : ∀ n, 𝓕 (damp (ε n) u) ξ * (δ + z n) = z n * 𝓕 (damp (ε n) g) ξ := by
    intro n
    rw [← damped_eq hu0 hu2 h (hε n) ξ]
    linear_combination (-(δ : ℂ) * 𝓕 (damp (ε n) u) ξ) * z4 n
  have sz := hz.comp (hns.comp hms).tendsto_atTop
  have l1 := (lA.comp hms.tendsto_atTop).mul (sz.const_add (δ : ℂ))
  have l2 := sz.mul lG
  have l3 := tendsto_nhds_unique (l1.congr fun n => ?_) l2
  · rw [div_mul_eq_mul_div, eq_div_iff hD]
    exact l3
  · simp only [Function.comp_apply]
    rw [eA, eG]
    exact key _

end HalfStrip.FreeTail.Flat
