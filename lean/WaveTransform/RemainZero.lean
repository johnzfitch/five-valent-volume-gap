/-
Theorem 8.1, part 7: the waves of the frequency `d = expo E` near zero energy.
-/
import WaveTransform.RemainPot

namespace WaveTransform.RZero

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.Ser ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.OvC WaveTransform.RPot
open scoped ContDiff

variable {E : End}

/-- The square of the distance of two waves on `y < Y` goes to zero with the energy. -/
theorem conv {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} (hE : E.Adm) (hU : IsWaveFamily E U θ) {R : ℕ} (hR : E.Freq R) (Y : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ σ in 𝓝[>] (0 : ℝ), IntegrableOn (fun p => ((U R σ).1 p - (U R 0).1 p) ^ 2 + ((U R σ).2 p - (U R 0).2 p) ^ 2) (cyl (E.rad ∩ Iio Y)) ∧
      ∫ p in cyl (E.rad ∩ Iio Y), (((U R σ).1 p - (U R 0).1 p) ^ 2 + ((U R σ).2 p - (U R 0).2 p) ^ 2) ≤ ε := by
  obtain ⟨K, hK, hb⟩ := Wave.unif hE hU hR hR 1
  have hl : Tendsto (fun Y : ℝ => 4 * (K * Real.exp (-(Y / 2)))) atTop (𝓝 0) := by
    have : Tendsto (fun Y : ℝ => Real.exp (-(Y / 2))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    simpa using (this.const_mul K).const_mul 4
  obtain ⟨Z, h1, hZ1, hZY⟩ := ((hl.eventually_lt_const (half_pos hε)).and ((eventually_ge_atTop 1).and (eventually_ge_atTop Y))).exists
  have an := hU.phase_analytic R hR
  have hc : ContinuousAt (fun σ => Wave.main R θ σ σ Z - 2 * Wave.main R θ σ 0 Z + Wave.main R θ 0 0 Z) 0 := by
    have ca : ContDiff ℝ 1 (θ R) := contDiff_iff_contDiffAt.2 fun σ => (an σ (mem_univ _)).contDiffAt
    have c0 : Continuous (θ R) := ca.continuous
    have cd : Continuous (deriv (θ R)) := ca.continuous_deriv le_rfl
    have a1 : Continuous fun σ => Wave.main R θ σ σ Z := by
      have : (fun σ => Wave.main R θ σ σ Z) = fun σ => (∫ y in (0 : ℝ)..Z, (1 : ℝ)) + R * deriv (θ R) σ := by funext σ; simp [Wave.main, lm]
      rw [this]; fun_prop
    have a2 : ContinuousAt (fun σ => Wave.main R θ σ 0 Z) 0 := by
      refine ContinuousAt.add (Continuous.continuousAt ?_) ?_
      · refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun σ y => Real.cos ((σ - 0) * (y / R) + (θ R σ - θ R 0))) ?_ 0 Z
        simp only [Function.uncurry_def]; fun_prop
      · have hd : HasDerivAt (fun σ => Real.sin (θ R σ - θ R 0)) (deriv (θ R) 0) 0 := by
          have := (((ca.differentiable one_ne_zero) 0).hasDerivAt.sub_const (θ R 0)).sin
          simpa using this
        have h3 := (hasDerivAt_iff_tendsto_slope.1 hd).const_mul (R : ℝ)
        rw [continuousAt_iff_punctured_nhds]
        have e0 : lm R R (θ R) (θ R) 0 0 = R * deriv (θ R) 0 := by simp [lm]
        rw [e0]
        refine h3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with σ hσ
        have hσ : σ ≠ 0 := hσ
        simp only [lm, ite_true, ite_eq_right hσ, slope_def_field, sub_self, Real.sin_zero, sub_zero]; ring
    exact (a1.continuousAt.sub (a2.const_mul 2)).add continuousAt_const
  have hc0 : Wave.main R θ 0 0 Z - 2 * Wave.main R θ 0 0 Z + Wave.main R θ 0 0 Z = 0 := by ring
  have h2 : ∀ᶠ σ in 𝓝[>] (0 : ℝ), Wave.main R θ σ σ Z - 2 * Wave.main R θ σ 0 Z + Wave.main R θ 0 0 Z < ε / 2 := by
    have := hc.tendsto
    simp only [hc0] at this
    exact (this.eventually_lt_const (half_pos hε)).filter_mono nhdsWithin_le_nhds
  filter_upwards [h2, Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with σ h3 hσ
  have m1 : σ ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hσ.1], hσ.2.le⟩
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by simp
  have b1 := hb Z hZ1 σ m1 σ m1
  have b2 := hb Z hZ1 σ m1 0 m0
  have b3 := hb Z hZ1 0 m0 0 m0
  simp only [ite_true] at b1 b2 b3
  have i1 : IntegrableOn (Wave.ov U R R σ σ) (cyl (E.rad ∩ Iio Z)) := (Overlap.overlaps hE hU hR hR σ σ).1 Z
  have i2 : IntegrableOn (Wave.ov U R R σ 0) (cyl (E.rad ∩ Iio Z)) := (Overlap.overlaps hE hU hR hR σ 0).1 Z
  have i3 : IntegrableOn (Wave.ov U R R 0 0) (cyl (E.rad ∩ Iio Z)) := (Overlap.overlaps hE hU hR hR 0 0).1 Z
  have i4 : IntegrableOn (fun p => Wave.ov U R R σ σ p - 2 * Wave.ov U R R σ 0 p + Wave.ov U R R 0 0 p) (cyl (E.rad ∩ Iio Z)) := (Integrable.sub i1 (i2.const_mul 2)).add i3
  have e : ∀ p, ((U R σ).1 p - (U R 0).1 p) ^ 2 + ((U R σ).2 p - (U R 0).2 p) ^ 2 = Wave.ov U R R σ σ p - 2 * Wave.ov U R R σ 0 p + Wave.ov U R R 0 0 p := fun p => by simp only [Wave.ov]; ring
  have hs : cyl (E.rad ∩ Iio Y) ⊆ cyl (E.rad ∩ Iio Z) := fun p hp => ⟨⟨hp.1.1, lt_of_lt_of_le hp.1.2 hZY⟩, hp.2⟩
  simp only [e]
  refine ⟨i4.mono_set hs, (setIntegral_mono_set i4 (ae_of_all _ fun p => ?_) (ae_of_all _ hs)).trans ?_⟩
  · simp only [Pi.zero_apply]; rw [← e]; positivity
  · have e1 : ∫ p in cyl (E.rad ∩ Iio Z), (Wave.ov U R R σ σ p - 2 * Wave.ov U R R σ 0 p + Wave.ov U R R 0 0 p) =
        (∫ p in cyl (E.rad ∩ Iio Z), Wave.ov U R R σ σ p) - 2 * (∫ p in cyl (E.rad ∩ Iio Z), Wave.ov U R R σ 0 p) + ∫ p in cyl (E.rad ∩ Iio Z), Wave.ov U R R 0 0 p := by
      rw [← integral_const_mul]
      rw [integral_add (f := fun p => Wave.ov U R R σ σ p - 2 * Wave.ov U R R σ 0 p) (Integrable.sub i1 (i2.const_mul 2)) i3, integral_sub (f := fun p => Wave.ov U R R σ σ p) i1 (i2.const_mul 2)]
    rw [e1]
    linarith [(abs_le.1 b1).2, (abs_le.1 b2).1, (abs_le.1 b3).2]

/-- The waves of the frequency `d` for small energies, up to `O(e^{-3y/4})`. -/
theorem facts {d : ℕ} {A : ℝ} (L : Lead E d A) {θ : ℝ → ℝ} (P : Good.Ph E (2 * d) θ) (an : AnalyticOnNhd ℝ θ univ) : ∃ s C : ℝ, s ^ 2 = 1 ∧ 0 ≤ C ∧
    (∀ p : ℝ × ℝ, 1 ≤ p.1 → |Gs (pa E) (2 * d) θ l0 0 p - s * cst * Real.cos (d * p.2)| ≤ C * Real.exp (-(3 / 4 * p.1))) ∧
    (∀ p : ℝ × ℝ, 1 ≤ p.1 → |dt (Gs (pa E) (2 * d) θ l0 0) p + s * cst * d * Real.sin (d * p.2)| ≤ C * Real.exp (-(3 / 4 * p.1))) ∧
    ∀ σ ∈ Ioo (0 : ℝ) 1, ∃ r : ℝ → ℝ, ContDiff ℝ ∞ r ∧ (∀ y ≥ 1, |r y| ≤ C * y) ∧
      ∀ p : ℝ × ℝ, 1 ≤ p.1 → |dt (Fs (pa E) (2 * d) θ l0 σ) p - σ * (r p.1 * (cst * d * Real.cos (d * p.2)))| ≤ σ * (C * Real.exp (-(3 / 4 * p.1))) := by
  have Q := P.good
  have hR : 0 < 2 * d := L.freq.1
  have hd : (0 : ℝ) < d := by exact_mod_cast L.pos
  obtain ⟨C, -, nG0, nF, nG⟩ := OvA.four Q 1
  have ca : ContDiff ℝ 1 θ := contDiff_iff_contDiffAt.2 fun σ => (an σ (mem_univ _)).contDiffAt
  have dd : ∀ σ, DifferentiableAt ℝ θ σ := fun σ => (ca.differentiable one_ne_zero) σ
  have s0 : Real.sin (θ 0) = 0 := by
    have h1 := P.zero
    have h2 : Good.eps E (2 * d) = 1 := by rw [Good.eps, ite_eq_right L.closed]
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    rw [show 2 * ((θ 0 : ℝ) : ℂ) * Complex.I = ((2 * θ 0 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_two_mul] at h3
    simp only [Complex.ofReal_one, Complex.one_re] at h3
    have := Real.sin_sq_add_cos_sq (θ 0)
    exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have hh : ((2 * d : ℕ) : ℝ) / 2 = d := by push_cast; ring
  have fF : ∀ σ (p : ℝ × ℝ), dt (Fs 0 (2 * d) θ l0 σ) p = Real.sin (σ / (2 * d : ℕ) * p.1 + θ σ) * (cst * d * Real.cos (d * p.2)) := fun σ p => by
    rw [Fs0 _ _ (dd 0), dt]
    simp only [freeWave, hh]
    have : HasDerivAt (fun t : ℝ => Real.sin (d * t)) (Real.cos (d * p.2) * d) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (d : ℝ)).sin
    rw [((this.const_mul (√(2 / Real.pi))).const_mul (Real.sin (σ / (2 * d : ℕ) * p.1 + θ σ))).deriv, cst]; ring
  have fG : ∀ p : ℝ × ℝ, dt (Gs 0 (2 * d) θ l0 0) p = -(Real.cos (θ 0) * cst * d * Real.sin (d * p.2)) := fun p => by
    rw [Gs0 _ _ (dd 0), dt]
    simp only [freeWave, hh]
    have : HasDerivAt (fun t : ℝ => Real.cos (d * t)) (-Real.sin (d * p.2) * d) p.2 := by
      simpa using ((hasDerivAt_id p.2).const_mul (d : ℝ)).cos
    rw [((this.const_mul (√(2 / Real.pi))).const_mul (Real.cos (0 / (2 * d : ℕ) * p.1 + θ 0))).deriv, cst]; simp; ring
  have F0 : ∀ p : ℝ × ℝ, 1 ≤ p.1 → dt (Fs (pa E) (2 * d) θ l0 0) p = 0 := fun p hp => by
    have : (fun t => Fs (pa E) (2 * d) θ l0 0 (p.1, t)) = fun _ => 0 := by funext t; exact (P.pure (rad_pos (by linarith)) t).2 L.closed
    rw [dt, this]; simp
  -- the phase
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn (ca.continuous_deriv le_rfl).continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (by simp))
  have lipθ : ∀ σ ∈ Ioo (0 : ℝ) 1, |θ σ - θ 0| ≤ K * σ := fun σ hσ => by
    have := OvA.lip (S := 1) dd hK (σ := 0) (τ := σ) (by simp) ⟨by linarith [hσ.1], hσ.2.le⟩
    rwa [zero_sub, abs_neg, abs_of_pos hσ.1] at this
  refine ⟨Real.cos (θ 0), C + (K + 1), by have := Real.sin_sq_add_cos_sq (θ 0); rw [s0] at this; linarith, by have := nG.nonneg; positivity, fun p hp => ?_, fun p hp => ?_, fun σ hσ => ?_⟩
  · have h1 := nG0.d 0 (by simp) p hp
    rw [Gs0 _ _ (dd 0)] at h1
    simp only [freeWave, hh] at h1
    rw [show Real.cos (θ 0) * cst * Real.cos (d * p.2) = √(2 / Real.pi) * Real.cos (0 / (2 * d : ℕ) * p.1 + θ 0) * Real.cos (d * p.2) by rw [cst, zero_div, zero_mul, zero_add]; ring]
    refine le_trans (le_of_eq (by ring_nf)) (h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le))
  · have h1 := nG.d 0 (by simp) p hp
    simp only [fG] at h1
    rw [sub_neg_eq_add] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  · refine ⟨fun y => Real.sin (σ / (2 * d : ℕ) * y + θ σ) / σ, by fun_prop, fun y hy => ?_, fun p hp => ?_⟩
    · have h1 : |Real.sin (σ / (2 * d : ℕ) * y + θ σ)| ≤ |σ / (2 * d : ℕ) * y + (θ σ - θ 0)| := by
        have : Real.sin (σ / (2 * d : ℕ) * y + θ σ) = Real.sin (σ / (2 * d : ℕ) * y + (θ σ - θ 0)) * Real.cos (θ 0) := by
          rw [show σ / (2 * d : ℕ) * y + θ σ = (σ / (2 * d : ℕ) * y + (θ σ - θ 0)) + θ 0 by ring, Real.sin_add, s0]; ring
        rw [this, abs_mul]
        exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans Real.abs_sin_le_abs
      have h2 : |σ / (2 * d : ℕ) * y + (θ σ - θ 0)| ≤ σ * y + K * σ := by
        refine (abs_add_le _ _).trans (add_le_add ?_ (lipθ σ hσ))
        have h3 : (1 : ℝ) ≤ (2 * d : ℕ) := by exact_mod_cast hR
        rw [abs_of_nonneg (by have := hσ.1; positivity)]
        exact mul_le_mul_of_nonneg_right (div_le_self hσ.1.le h3) (by linarith)
      rw [abs_div, abs_of_pos hσ.1, div_le_iff₀ hσ.1]
      refine h1.trans (h2.trans ?_)
      have := nG.nonneg
      have h4 := hσ.1
      have : K * σ ≤ K * y * σ := by have := mul_le_mul_of_nonneg_left hy (mul_nonneg hK0 h4.le); linarith
      have : 0 ≤ C * y * σ := by positivity
      linarith
    · have h1 := nF.ld 0 (by simp) σ ⟨by linarith [hσ.1], hσ.2.le⟩ p hp
      simp only [fF, F0 p hp] at h1
      rw [show Real.sin (0 / (2 * d : ℕ) * p.1 + θ 0) = 0 by simp [s0], zero_mul, sub_zero, sub_zero, zero_sub, abs_neg, abs_of_pos hσ.1] at h1
      have e : σ * (Real.sin (σ / (2 * d : ℕ) * p.1 + θ σ) / σ * (cst * d * Real.cos (d * p.2))) = Real.sin (σ / (2 * d : ℕ) * p.1 + θ σ) * (cst * d * Real.cos (d * p.2)) := by
        have := hσ.1.ne'; field_simp
      rw [e]
      refine h1.trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) hσ.1.le

end WaveTransform.RZero
