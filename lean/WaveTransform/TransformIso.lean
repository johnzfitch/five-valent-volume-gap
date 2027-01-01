/-
The transform, part 18: the superposition `∫ U_R(σ) c(σ) dσ` is in `L²`, with squared norm `π R ∫ c²`, and superpositions of different frequencies are orthogonal.
-/
import WaveTransform.TransformWave
import WaveTransform.TransformKer
import WaveTransform.TransformHalf

namespace WaveTransform.Iso

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Fam ZeroWaves.OvC WaveTransform.Wave WaveTransform.Ker

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R L : ℕ} {c c' : ℝ → ℝ} {B : ℝ}

/-- The part `y < Y` of the end. -/
noncomputable def mu (E : End) (Y : ℝ) : Measure (ℝ × ℝ) := volume.restrict (cyl (E.rad ∩ Iio Y))

instance (Y : ℝ) : SFinite (mu E Y) := by unfold mu; infer_instance

theorem meas_part (E : End) (Y : ℝ) : MeasurableSet (cyl (E.rad ∩ Iio Y)) := ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo

theorem u_eq {Y : ℝ} {p : ℝ × ℝ} (hp : p ∈ cyl (E.rad ∩ Iio Y)) (σ : ℝ) : u1 E U R σ p = (U R σ).1 p ∧ u2 E U R σ p = (U R σ).2 p := by
  have : p ∈ cyl E.rad := ⟨hp.1.1, hp.2⟩
  simp only [u1, u2, indicator_of_mem this, and_self]

theorem kr (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (B Y : ℝ) : ∃ C, Kr (mu E Y) B C (u1 E U R) ∧ Kr (mu E Y) B C (u2 E U R) := by
  obtain ⟨C, hC, h⟩ := mass hE hU hR B Y
  have m1 := (meas hU hR).1
  have m2 := (meas hU hR).2
  have e : ∀ σ, (fun p => (U R σ).1 p ^ 2 + (U R σ).2 p ^ 2) =ᵐ[mu E Y] fun p => u1 E U R σ p ^ 2 + u2 E U R σ p ^ 2 := fun σ =>
    (ae_restrict_mem (meas_part E Y)).mono fun p hp => by simp only [(u_eq hp σ).1, (u_eq hp σ).2]
  have i1 : ∀ σ ∈ Icc (-B) B, Integrable (fun p => u1 E U R σ p ^ 2) (mu E Y) := fun σ hσ =>
    ((h σ hσ).1.congr (e σ)).mono' ((m1.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_right (sq_nonneg _))
  have i2 : ∀ σ ∈ Icc (-B) B, Integrable (fun p => u2 E U R σ p ^ 2) (mu E Y) := fun σ hσ =>
    ((h σ hσ).1.congr (e σ)).mono' ((m2.comp measurable_prodMk_left).pow_const 2).aestronglyMeasurable (.of_forall fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact le_add_of_nonneg_left (sq_nonneg _))
  have s : ∀ σ ∈ Icc (-B) B, (∫ p, u1 E U R σ p ^ 2 ∂mu E Y) + ∫ p, u2 E U R σ p ^ 2 ∂mu E Y ≤ C := fun σ hσ => by
    rw [← integral_add (i1 σ hσ) (i2 σ hσ), ← integral_congr_ae (e σ)]; exact (h σ hσ).2
  have n1 : ∀ σ, 0 ≤ ∫ p, u1 E U R σ p ^ 2 ∂mu E Y := fun σ => integral_nonneg fun _ => sq_nonneg _
  have n2 : ∀ σ, 0 ≤ ∫ p, u2 E U R σ p ^ 2 ∂mu E Y := fun σ => integral_nonneg fun _ => sq_nonneg _
  exact ⟨C, ⟨m1, i1, fun σ hσ => by linarith [s σ hσ, n2 σ]⟩, ⟨m2, i2, fun σ hσ => by linarith [s σ hσ, n1 σ]⟩⟩

/-- The density of the inner product of two superpositions. -/
noncomputable def dn (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (R L : ℕ) (c c' : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  sup (u1 E U R) c p * sup (u1 E U L) c' p + sup (u2 E U R) c p * sup (u2 E U L) c' p

theorem dn_int (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (h : Co c B) (h' : Co c' B) (Y : ℝ) :
    Integrable (dn E U R L c c') (mu E Y) := by
  obtain ⟨C, k1, k2⟩ := kr hE hU hR B Y
  obtain ⟨C', k1', k2'⟩ := kr hE hU hL B Y
  exact ((sup_memLp k1 h).integrable_mul (sup_memLp k1' h')).add ((sup_memLp k2 h).integrable_mul (sup_memLp k2' h'))

theorem dn_eq (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (h : Co c B) (h' : Co c' B) (Y : ℝ) :
    Integrable (fun p : ℝ × ℝ => c p.1 * c' p.2 * ∫ x in cyl (E.rad ∩ Iio Y), ov U R L p.1 p.2 x) ∧
      ∫ x, dn E U R L c c' x ∂mu E Y = ∫ p : ℝ × ℝ, c p.1 * c' p.2 * ∫ x in cyl (E.rad ∩ Iio Y), ov U R L p.1 p.2 x := by
  obtain ⟨C, k1, k2⟩ := kr hE hU hR B Y
  obtain ⟨C', k1', k2'⟩ := kr hE hU hL B Y
  obtain ⟨a1, a2⟩ := pair_two k1 k1' h h'
  obtain ⟨b1, b2⟩ := pair_two k2 k2' h h'
  have e : ∀ p : ℝ × ℝ, c p.1 * c' p.2 * (∫ x in cyl (E.rad ∩ Iio Y), ov U R L p.1 p.2 x) =
      c p.1 * c' p.2 * (∫ x, u1 E U R p.1 x * u1 E U L p.2 x ∂mu E Y) + c p.1 * c' p.2 * ∫ x, u2 E U R p.1 x * u2 E U L p.2 x ∂mu E Y := fun p => by
    by_cases h1 : p.1 ∈ Icc (-B) B
    · by_cases h2 : p.2 ∈ Icc (-B) B
      · have g1 : Integrable (fun x => u1 E U R p.1 x * u1 E U L p.2 x) (mu E Y) :=
          mul_int (k1.meas.comp measurable_prodMk_left).aestronglyMeasurable (k1'.meas.comp measurable_prodMk_left).aestronglyMeasurable (k1.int _ h1) (k1'.int _ h2)
        have g2 : Integrable (fun x => u2 E U R p.1 x * u2 E U L p.2 x) (mu E Y) :=
          mul_int (k2.meas.comp measurable_prodMk_left).aestronglyMeasurable (k2'.meas.comp measurable_prodMk_left).aestronglyMeasurable (k2.int _ h1) (k2'.int _ h2)
        rw [← mul_add, ← integral_add g1 g2]
        congr 1
        refine setIntegral_congr_fun (meas_part E Y) fun x hx => ?_
        simp only [Wave.ov, (u_eq hx _).1, (u_eq hx _).2]
      · rw [h'.zero p.2 (not_le.1 fun h3 => h2 (abs_le.1 h3))]; ring
    · rw [h.zero p.1 (not_le.1 fun h3 => h1 (abs_le.1 h3))]; ring
  simp only [e]
  refine ⟨a1.add b1, ?_⟩
  rw [integral_add a1 b1, ← a2, ← b2]
  exact integral_add ((sup_memLp k1 h).integrable_mul (sup_memLp k1' h')) ((sup_memLp k2 h).integrable_mul (sup_memLp k2' h'))

theorem Co.int (h : Co c B) : Integrable c := by
  have := (show Four.Bd (fun x => (c x : ℂ)) B from ⟨by have := h.meas; fun_prop, fun x => by simpa using h.le x, fun x hx => by simp [h.zero x hx]⟩).int.re
  simpa using this

/-- The double integral of the error tends to `0`. -/
theorem err (h : Co c B) (h' : Co c' B) {K : ℝ} {f : ℝ → ℝ × ℝ → ℝ} (hf : ∀ Y ≥ 1, ∀ p : ℝ × ℝ, |p.1| ≤ B → |p.2| ≤ B → |f Y p| ≤ K * Real.exp (-(Y / 2))) :
    Tendsto (fun Y => ∫ p : ℝ × ℝ, c p.1 * c' p.2 * f Y p) atTop (𝓝 0) := by
  have hi : Integrable fun p : ℝ × ℝ => c p.1 * c' p.2 := (Co.int h).mul_prod (Co.int h')
  have e0 : Tendsto (fun Y : ℝ => Real.exp (-(Y / 2))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
  refine squeeze_zero_norm' (a := fun Y => (∫ p : ℝ × ℝ, ‖c p.1 * c' p.2‖) * (K * Real.exp (-(Y / 2)))) ?_ (by simpa using (e0.const_mul K).const_mul (∫ p : ℝ × ℝ, ‖c p.1 * c' p.2‖))
  filter_upwards [eventually_ge_atTop 1] with Y hY
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (hi.norm.mul_const _) (.of_forall fun p => ?_)
  rw [norm_mul]
  by_cases h1 : |p.1| ≤ B ∧ |p.2| ≤ B
  · exact mul_le_mul_of_nonneg_left (hf Y hY p h1.1 h1.2) (norm_nonneg _)
  · have : c p.1 * c' p.2 = 0 := by
      rcases not_and_or.1 h1 with h1 | h1
      · rw [h.zero _ (not_le.1 h1), zero_mul]
      · rw [h'.zero _ (not_le.1 h1), mul_zero]
    simp [this]

theorem lim_cross (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (hne : R ≠ L) (h : Co c B) (h' : Co c' B) :
    Tendsto (fun Y => ∫ x, dn E U R L c c' x ∂mu E Y) atTop (𝓝 0) := by
  obtain ⟨K, hK, hk⟩ := unif hE hU hR hL B
  simp only [(dn_eq hE hU hR hL h h' _).2]
  refine err h h' (K := K) fun Y hY p h1 h2 => ?_
  simpa [hne] using hk Y hY p.1 (abs_le.1 h1) p.2 (abs_le.1 h2)

theorem lim_same (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (h : Co c B) :
    Tendsto (fun Y => ∫ x, dn E U R R c c x ∂mu E Y) atTop (𝓝 (Real.pi * R * ∫ σ, c σ ^ 2)) := by
  obtain ⟨K, hK, hk⟩ := unif hE hU hR hR B
  obtain ⟨km, ks, kb⟩ := kernel hU hR
  obtain ⟨M, hM, kb⟩ := kb B
  have hθ : Measurable (θ R) := (theta_smooth hU hR).continuous.measurable
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR.1
  obtain ⟨iH, e⟩ := Four.half_line h.meas hθ h.le h.zero hR0 km.aestronglyMeasurable kb ks
  have iL := Four.dbl_int h.meas h.le h.zero km.aestronglyMeasurable kb
  have hcc : Integrable fun p : ℝ × ℝ => c p.1 * c p.2 := (Co.int h).mul_prod (Co.int h)
  have mc := h.meas
  -- the double integral of the main term
  have m : ∀ Y ≥ 0, Integrable (fun p : ℝ × ℝ => c p.1 * c p.2 * main R θ p.1 p.2 Y) ∧
      ∫ p : ℝ × ℝ, c p.1 * c p.2 * main R θ p.1 p.2 Y = (∫ y in (0 : ℝ)..Y, ‖Four.wave (Four.ph c (θ R)) (y / R)‖ ^ 2) + ∫ p : ℝ × ℝ, c p.1 * c p.2 * lm R R (θ R) (θ R) p.1 p.2 := by
    intro Y hY
    have hf : IsFiniteMeasure (volume.restrict (Ioc 0 Y)) := ⟨by simp⟩
    have i1 : Integrable (Function.uncurry fun (y : ℝ) (p : ℝ × ℝ) => c p.1 * c p.2 * Real.cos ((p.1 - p.2) * (y / R) + (θ R p.1 - θ R p.2))) ((volume.restrict (Ioc 0 Y)).prod volume) := by
      have h1 : Integrable (fun q : ℝ × ℝ × ℝ => (1 : ℝ) * (c q.2.1 * c q.2.2)) ((volume.restrict (Ioc 0 Y)).prod volume) := (integrable_const (1 : ℝ)).mul_prod hcc
      refine h1.norm.mono' (by unfold Function.uncurry; fun_prop) (.of_forall fun q => ?_)
      simp only [Function.uncurry, one_mul]
      rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one _)
    have i2 : Integrable fun p : ℝ × ℝ => c p.1 * c p.2 * ∫ y in (0 : ℝ)..Y, Real.cos ((p.1 - p.2) * (y / R) + (θ R p.1 - θ R p.2)) := by
      refine i1.integral_prod_right.congr (.of_forall fun p => ?_)
      simp only [Function.uncurry]
      rw [intervalIntegral.integral_of_le hY, integral_const_mul]
    simp only [main, mul_add]
    refine ⟨i2.add iL, ?_⟩
    rw [integral_add i2 iL, intervalIntegral.integral_of_le hY]
    congr 1
    simp only [Four.wave_sq h.meas hθ h.le h.zero]
    rw [integral_integral_swap i1]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only
    rw [intervalIntegral.integral_of_le hY, integral_const_mul]
  have t1 := (intervalIntegral_tendsto_integral_Ioi 0 iH.integrableOn tendsto_id).add_const (∫ p : ℝ × ℝ, c p.1 * c p.2 * lm R R (θ R) (θ R) p.1 p.2)
  rw [e] at t1
  have t2 := err h h (K := K) (f := fun Y p => (∫ x in cyl (E.rad ∩ Iio Y), ov U R R p.1 p.2 x) - main R θ p.1 p.2 Y) fun Y hY p h1 h2 => by
    simpa using hk Y hY p.1 (abs_le.1 h1) p.2 (abs_le.1 h2)
  have t3 := t2.add t1
  rw [zero_add] at t3
  refine t3.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with Y hY
  obtain ⟨d1, d2⟩ := dn_eq hE hU hR hR h h Y
  simp only [id]
  rw [d2, ← (m Y hY).2, ← integral_add]
  · refine integral_congr_ae (.of_forall fun p => ?_)
    simp only; ring
  · refine (d1.sub (m Y hY).1).congr (.of_forall fun p => ?_)
    simp only [Pi.sub_apply]; ring
  · exact (m Y hY).1

theorem cover (E : End) : AECover (volume.restrict (cyl E.rad)) atTop fun Y : ℝ => cyl (E.rad ∩ Iio Y) := by
  refine ⟨(ae_restrict_mem (CutW.meas E)).mono fun p hp => ?_, fun Y => meas_part E Y⟩
  filter_upwards [eventually_gt_atTop p.1] with Y hY using ⟨⟨hp.1, hY⟩, hp.2⟩

theorem mu_eq (E : End) (Y : ℝ) : (volume.restrict (cyl E.rad)).restrict (cyl (E.rad ∩ Iio Y)) = mu E Y := by
  rw [Measure.restrict_restrict (meas_part E Y), inter_eq_left.2 (show cyl (E.rad ∩ Iio Y) ⊆ cyl E.rad from prod_mono inter_subset_left le_rfl)]; rfl

/-- **The superposition is in `L²`**, with its norm. -/
theorem norm_sup (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (h : Co c B) :
    MemLp (sup (u1 E U R) c) 2 (volume.restrict (cyl E.rad)) ∧ MemLp (sup (u2 E U R) c) 2 (volume.restrict (cyl E.rad)) ∧
      ∫ p in cyl E.rad, dn E U R R c c p = Real.pi * R * ∫ σ, c σ ^ 2 := by
  have m1 := sup_meas (meas hU hR).1 h.meas
  have m2 := sup_meas (meas hU hR).2 h.meas
  have hi : Integrable (dn E U R R c c) (volume.restrict (cyl E.rad)) := by
    refine (cover E).integrable_of_integral_tendsto_of_nonneg_ae _ (fun Y => ?_) (.of_forall fun p => ?_) (by simpa only [mu_eq] using lim_same hE hU hR h)
    · rw [IntegrableOn, mu_eq]; exact dn_int hE hU hR hR h h Y
    · simp only [dn, ← sq, Pi.zero_apply]; positivity
  refine ⟨(memLp_two_iff_integrable_sq m1.aestronglyMeasurable).2 ?_, (memLp_two_iff_integrable_sq m2.aestronglyMeasurable).2 ?_, ?_⟩
  · refine hi.mono' (m1.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [dn, ← sq]; exact le_add_of_nonneg_right (sq_nonneg _)
  · refine hi.mono' (m2.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [dn, ← sq]; exact le_add_of_nonneg_left (sq_nonneg _)
  · refine tendsto_nhds_unique ((cover E).integral_tendsto_of_countably_generated hi) ?_
    simpa only [mu_eq] using lim_same hE hU hR h

theorem orth_sup (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (hL : E.Freq L) (hne : R ≠ L) (h : Co c B) (h' : Co c' B) :
    ∫ p in cyl E.rad, dn E U R L c c' p = 0 := by
  obtain ⟨a1, a2, -⟩ := norm_sup hE hU hR h
  obtain ⟨b1, b2, -⟩ := norm_sup hE hU hL h'
  have hi : Integrable (dn E U R L c c') (volume.restrict (cyl E.rad)) := (a1.integrable_mul b1).add (a2.integrable_mul b2)
  refine tendsto_nhds_unique ((cover E).integral_tendsto_of_countably_generated hi) ?_
  simpa only [mu_eq] using lim_cross hE hU hR hL hne h h'

end WaveTransform.Iso
