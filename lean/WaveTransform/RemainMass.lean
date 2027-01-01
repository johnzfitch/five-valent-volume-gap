/-
Theorem 8.1, part 12: the square norm of `κ G₀` is the quadratic form of `K_Y` up to a small error.
-/
import WaveTransform.RemainSource

namespace WaveTransform.RMass

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.OvC RKer RLim RProf

variable {E : End}

/-- A bound of a function that goes to zero, uniform beyond `Y`. -/
theorem exists_sup {f : ℝ → ℝ} (hf : Tendsto f atTop (𝓝 0)) : ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∃ Y₀, ∀ Y ≥ Y₀, ∀ ρ > Y, |f ρ| ≤ g Y := by
  have ev : ∀ δ > 0, ∃ N, ∀ ρ ≥ N, |f ρ| ≤ δ := fun δ hδ => by
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hf δ hδ
    exact ⟨N, fun ρ hρ => by have := hN ρ hρ; rw [Real.dist_eq, sub_zero] at this; exact this.le⟩
  refine ⟨fun Y => sSup ((fun ρ => |f ρ|) '' Ioi Y), Metric.tendsto_atTop.2 fun δ hδ => ?_, ?_⟩
  · obtain ⟨N, hN⟩ := ev (δ / 2) (half_pos hδ)
    refine ⟨N, fun Y hY => ?_⟩
    have h1 : sSup ((fun ρ => |f ρ|) '' Ioi Y) ≤ δ / 2 := csSup_le (nonempty_Ioi.image _) (by rintro _ ⟨ρ, hρ, rfl⟩; exact hN ρ (hY.trans (le_of_lt hρ)))
    have h2 : 0 ≤ sSup ((fun ρ => |f ρ|) '' Ioi Y) := Real.sSup_nonneg (by rintro _ ⟨ρ, hρ, rfl⟩; exact abs_nonneg _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg h2]; linarith
  · obtain ⟨N, hN⟩ := ev 1 one_pos
    refine ⟨N, fun Y hY ρ hρ => le_csSup ⟨1, ?_⟩ ⟨ρ, hρ, rfl⟩⟩
    rintro _ ⟨ρ, hρ, rfl⟩; exact hN ρ (hY.trans (le_of_lt hρ))

theorem mass {I : Set ℝ} (hI : MeasurableSet I) {G : ℝ × ℝ → ℝ} (hG : AEStronglyMeasurable G (volume.restrict (cyl I))) {M : ℝ}
    (hi : ∀ Y, IntegrableOn (fun p => G p ^ 2) (cyl (I ∩ Iio Y))) (hm : Tendsto (fun Y => Y - ∫ p in cyl (I ∩ Iio Y), G p ^ 2) atTop (𝓝 M)) {d : ℝ} (hd : 0 < d) :
    ∃ g : ℝ → ℝ, Tendsto g atTop (𝓝 0) ∧ ∃ Y₀, ∀ Y ≥ Y₀, ∀ (h : X) (w : Cyl I), w =ᵐ[volume.restrict (cyl I)] (fun p => kap d Y h p.1 * G p) →
      |‖w‖ ^ 2 - inner ℝ h (KY hd M Y h)| ≤ g Y * ‖h‖ ^ 2 := by
  set μ := (volume : Measure (ℝ × ℝ)).restrict (cyl I) with hμ
  set ν : Measure ℝ := (μ.withDensity fun p => ENNReal.ofReal (G p ^ 2)).map Prod.fst with hν
  have mc : ∀ Y, MeasurableSet (cyl (I ∩ Iio Y)) := fun Y => (hI.inter measurableSet_Iio).prod measurableSet_Ioo
  have aG : AEMeasurable (fun p => ENNReal.ofReal (G p ^ 2)) μ := (hG.aemeasurable.pow_const 2).ennreal_ofReal
  have hν1 : ∀ ρ, ν (Iio ρ) = ENNReal.ofReal (∫ p in cyl (I ∩ Iio ρ), G p ^ 2) := fun ρ => by
    have e : (Prod.fst ⁻¹' Iio ρ : Set (ℝ × ℝ)) ∩ cyl I = cyl (I ∩ Iio ρ) := by
      ext p; exact ⟨fun h => ⟨⟨h.2.1, h.1⟩, h.2.2⟩, fun h => ⟨h.1.2, h.1.1, h.2⟩⟩
    rw [hν, Measure.map_apply measurable_fst measurableSet_Iio, withDensity_apply _ (measurable_fst measurableSet_Iio), hμ, Measure.restrict_restrict (measurable_fst measurableSet_Iio), e,
      ofReal_integral_eq_lintegral_ofReal (hi ρ) (ae_of_all _ fun p => sq_nonneg _)]
  have hν2 : ∀ ρ, (ν (Iio ρ)).toReal = ∫ p in cyl (I ∩ Iio ρ), G p ^ 2 := fun ρ => by
    rw [hν1, ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]
  have ht : Tendsto (fun ρ => (ν (Iio ρ)).toReal - (ρ - M)) atTop (𝓝 0) := by
    have := (hm.const_sub M); rw [sub_self] at this
    exact this.congr fun ρ => by rw [hν2]; ring
  obtain ⟨g, hg, Y₀, hY₀⟩ := exists_sup ht
  refine ⟨fun Y => g Y / (2 * d), by simpa using hg.div_const (2 * d), Y₀, fun Y hY h w hw => ?_⟩
  obtain ⟨-, h2⟩ := form hd (ν := ν) (fun ρ => by rw [hν1]; exact ENNReal.ofReal_lt_top) (hY₀ Y hY) h
  have h3 : ‖w‖ ^ 2 = ∫ y, kap d Y h y ^ 2 ∂ν := by
    rw [hν, integral_map measurable_fst.aemeasurable (((kap_meas Y h).pow_const 2).aestronglyMeasurable),
      integral_withDensity_eq_integral_toReal_smul₀ aG (ae_of_all _ fun p => ENNReal.ofReal_lt_top), ← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hw] with p hp
    rw [hp, ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]; ring
  rw [h3]; exact h2

/-- `e^{-Y/4} ‖K_Y‖ → 0`. -/
theorem KY_small {d : ℝ} (hd : 0 < d) (M : ℝ) : Tendsto (fun Y => Real.exp (-(Y / 4)) * ‖KY hd M Y‖) atTop (𝓝 0) := by
  have h0 : Tendsto (fun Y : ℝ => Real.exp (-(Y / 4))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have h1 : Tendsto (fun Y : ℝ => Y / 4 * Real.exp (-(Y / 4))) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
    simp only [pow_one] at this
    exact this
  have h2 := (((KY_norm hd M).mul h0).add (h1.const_mul 4)).add (h0.const_mul (1 / (4 * d) - M))
  have h3 := h2.const_mul (1 / (2 * d))
  simp only [mul_zero, add_zero] at h3
  refine h3.congr fun Y => ?_
  field_simp; ring

/-- The two limits, from an approximation of the part outside the zero modes. -/
theorem finish {I : Set ℝ} {Z : Submodule ℝ (Cyl I)} [Z.HasOrthogonalProjection] {d : ℝ} (hd : 0 < d) {A b M C₀ C₁ Y₀ : ℝ} (hA : A ≠ 0) (hb : b ^ 2 = A ^ 2 / (8 * d ^ 2)) (h0 : 0 ≤ C₀) (h1 : 0 ≤ C₁)
    {g : ℝ → ℝ} (hg : Tendsto g atTop (𝓝 0)) (B : ℝ → X →L[ℝ] X) (hB : ∀ Y ≥ Y₀, (B Y : X →ₗ[ℝ] X).IsSymmetric)
    (H : ∀ Y ≥ Y₀, ∀ h ∈ Pr, ∃ J w : Cyl I, inner ℝ h (B Y h) = Metric.infDist J (Z : Set (Cyl I)) ^ 2 ∧ |‖w‖ ^ 2 - inner ℝ h (KY hd M Y h)| ≤ g Y * ‖h‖ ^ 2 ∧
      Metric.infDist (J - (b * Real.exp (-(d * Y))) • w) (Z : Set (Cyl I)) ≤ C₀ * Real.exp (-((d + 1 / 4) * Y)) * ‖h‖ ∧
      ∀ z ∈ Z, |inner ℝ z w| ≤ C₁ * Real.exp (-(Y / 4)) * ‖z‖ * ‖h‖) :
    Tendsto (fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y‖) atTop (𝓝 0) ∧
      Tendsto (fun Y => Real.exp (2 * d * Y) * ‖B Y‖ * (16 * d ^ 3 / A ^ 2) - (Y + 1 / (4 * d) - M)) atTop (𝓝 0) := by
  set c := C₀ + |b| * C₁ with hc
  have hc0 : 0 ≤ c := by positivity
  have q0 : Tendsto (fun Y : ℝ => Real.exp (-(Y / 4))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
  have hε : Tendsto (fun Y => c * (2 * |b| * (Real.exp (-(Y / 4)) * (1 + |g Y|) + Real.exp (-(Y / 4)) * ‖KY hd M Y‖) + c * Real.exp (-(Y / 4))) + b ^ 2 * |g Y|) atTop (𝓝 0) := by
    have a1 := q0.mul (hg.abs.const_add 1)
    have a2 := ((((a1.add (KY_small hd M)).const_mul (2 * |b|)).add (q0.const_mul c)).const_mul c).add (hg.abs.const_mul (b ^ 2))
    simpa using a2
  refine limits hd hA M B (Y₀ := max Y₀ 0) (fun Y hY => hB Y ((le_max_left _ _).trans hY)) dense hε fun Y hY h hh => ?_
  have hY0 : 0 ≤ Y := (le_max_right _ _).trans hY
  obtain ⟨J, w, e1, e2, e3, e4⟩ := H Y ((le_max_left _ _).trans hY) h hh
  set β := b * Real.exp (-(d * Y)) with hβ
  set q := Real.exp (-(Y / 4)) with hq
  set D := Real.exp (-(d * Y)) with hD
  have hq0 : 0 < q := Real.exp_pos _
  have hD0 : 0 < D := Real.exp_pos _
  have hDq : Real.exp (-((d + 1 / 4) * Y)) = D * q := by rw [hD, hq, ← Real.exp_add]; congr 1; ring
  have hq1 : q ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  let O : Cyl I →L[ℝ] Cyl I := Defect.off Z (ContinuousLinearMap.id ℝ _)
  have hO : ∀ x, O x = x - Z.starProjection x := fun x => Defect.off_apply _ _ _
  have nO : ∀ x, ‖O x‖ = Metric.infDist x (Z : Set (Cyl I)) := fun x => Defect.norm_off _ _ _
  have hw1 : ‖Z.starProjection w‖ ≤ C₁ * q * ‖h‖ := by
    have m1 : Z.starProjection w ∈ Z := Z.starProjection_apply_mem w
    have m2 : inner ℝ (Z.starProjection w) w = ‖Z.starProjection w‖ ^ 2 := by
      have : inner ℝ (Z.starProjection w) (w - Z.starProjection w) = 0 := Submodule.inner_right_of_mem_orthogonal m1 (Z.sub_starProjection_mem_orthogonal w)
      rw [inner_sub_right, real_inner_self_eq_norm_sq] at this; linarith
    have m3 := e4 _ m1
    rw [m2, abs_of_nonneg (sq_nonneg _)] at m3
    rcases (norm_nonneg (Z.starProjection w)).eq_or_lt with h3 | h3
    · rw [← h3]; positivity
    · refine le_of_mul_le_mul_right ?_ h3; linarith
  have key : ‖O J - β • w‖ ≤ c * (D * q) * ‖h‖ := by
    have : O J - β • w = O (J - β • w) - β • Z.starProjection w := by rw [map_sub, map_smul, hO w, smul_sub]; abel
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [nO, norm_smul, Real.norm_eq_abs, hβ, abs_mul, abs_of_pos hD0]
    rw [hDq] at e3
    have := mul_le_mul_of_nonneg_left hw1 (by positivity : 0 ≤ |b| * D)
    rw [hc]; linarith
  have hw2 : ‖w‖ ≤ (1 + (‖KY hd M Y‖ + |g Y|)) * ‖h‖ := by
    have f1 : ‖w‖ ^ 2 ≤ (‖KY hd M Y‖ + |g Y|) * ‖h‖ ^ 2 := by
      have f2 := (abs_le.1 e2).2
      have f3 : inner ℝ h (KY hd M Y h) ≤ ‖KY hd M Y‖ * ‖h‖ ^ 2 := (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by nlinarith [(KY hd M Y).le_opNorm h, norm_nonneg h]))
      have f4 := mul_le_mul_of_nonneg_right (le_abs_self (g Y)) (sq_nonneg ‖h‖)
      linarith
    set T := ‖KY hd M Y‖ + |g Y| with hT
    have hT0 : 0 ≤ T := by positivity
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 (f1.trans ?_)
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  -- the comparison of the squares
  have hDD : Real.exp (2 * d * Y) * (D * D) = 1 := by rw [hD, ← Real.exp_add, ← Real.exp_add]; simp; ring
  have n1 : |‖O J‖ ^ 2 - β ^ 2 * ‖w‖ ^ 2| ≤ c * (D * q) * ‖h‖ * (2 * (|b| * D * ((1 + (‖KY hd M Y‖ + |g Y|)) * ‖h‖)) + c * (D * q) * ‖h‖) := by
    have g1 : ‖β • w‖ = |b| * D * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, hβ, abs_mul, abs_of_pos hD0]
    have g2 : β ^ 2 * ‖w‖ ^ 2 = ‖β • w‖ ^ 2 := by rw [norm_smul, Real.norm_eq_abs, mul_pow |β|, sq_abs β]
    have g3 : |‖O J‖ - ‖β • w‖| ≤ c * (D * q) * ‖h‖ := (abs_norm_sub_norm_le _ _).trans key
    have g4 : ‖β • w‖ ≤ |b| * D * ((1 + (‖KY hd M Y‖ + |g Y|)) * ‖h‖) := by rw [g1]; exact mul_le_mul_of_nonneg_left hw2 (by positivity)
    rw [g2, sq_sub_sq, abs_mul, mul_comm]
    refine mul_le_mul g3 ?_ (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    linarith [(abs_le.1 g3).2]
  rw [e1, ← nO, ← hb]
  have n2 : Real.exp (2 * d * Y) * ‖O J‖ ^ 2 - b ^ 2 * inner ℝ h (KY hd M Y h) = Real.exp (2 * d * Y) * (‖O J‖ ^ 2 - β ^ 2 * ‖w‖ ^ 2) + b ^ 2 * (‖w‖ ^ 2 - inner ℝ h (KY hd M Y h)) := by
    have : Real.exp (2 * d * Y) * β ^ 2 = b ^ 2 := by rw [hβ]; linear_combination b ^ 2 * hDD
    linear_combination (‖w‖ ^ 2) * this
  rw [n2]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, Real.abs_exp, abs_of_nonneg (sq_nonneg b)]
  have n3 := mul_le_mul_of_nonneg_left n1 (Real.exp_pos (2 * d * Y)).le
  have n4 := mul_le_mul_of_nonneg_left (e2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))) (sq_nonneg b)
  have n5 : Real.exp (2 * d * Y) * (c * (D * q) * ‖h‖ * (2 * (|b| * D * ((1 + (‖KY hd M Y‖ + |g Y|)) * ‖h‖)) + c * (D * q) * ‖h‖)) =
      c * (2 * |b| * (q * (1 + |g Y|) + q * ‖KY hd M Y‖) + c * (q * q)) * ‖h‖ ^ 2 := by
    linear_combination (c * q * ‖h‖ ^ 2 * (2 * |b| * (1 + (‖KY hd M Y‖ + |g Y|)) + c * q)) * hDD
  have n6 : c * (c * (q * q)) * ‖h‖ ^ 2 ≤ c * (c * q) * ‖h‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hq0.le hq1) hc0) hc0) (sq_nonneg _)
  rw [n5] at n3
  linarith

end WaveTransform.RMass
