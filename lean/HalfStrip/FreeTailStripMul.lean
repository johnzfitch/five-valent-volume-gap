/-
Multipliers with a parameter: the exchange of "almost every", the multiplier of the logarithmic mean, and the limit `δ → 0`. For Section 3 of
`HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripMean

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal

/-- The Fourier transform of the class of a real function. -/
noncomputable def hat (g : ℝ → ℝ) : LC := 𝓕 (cls fun U => (g U : ℂ))

theorem isMul_iff {a : ℝ → ℂ} (ha : Measurable a) {M : ℝ} (hM : ∀ ξ, ‖a ξ‖ ≤ M) {g u : ℝ → ℝ} : IsMul a g u ↔
    MemLp (fun U => (g U : ℂ)) 2 volume ∧ MemLp (fun U => (u U : ℂ)) 2 volume ∧ hat u = cls fun ξ => a ξ * hat g ξ := by
  constructor
  · rintro ⟨A, B, hA, hB, h⟩
    have h1 : MemLp (fun U => (g U : ℂ)) 2 volume := (memLp_congr_ae hA).1 (Lp.memLp A)
    have h2 : MemLp (fun U => (u U : ℂ)) 2 volume := (memLp_congr_ae hB).1 (Lp.memLp B)
    refine ⟨h1, h2, ?_⟩
    rw [hat, hat, cls_eq h1 hA, cls_eq h2 hB]
    exact (cls_eq (memLp_mul ha hM _) h).symm
  · rintro ⟨h1, h2, h⟩
    refine ⟨_, _, coe_cls h1, coe_cls h2, ?_⟩
    change hat u =ᵐ[volume] fun ξ => a ξ * hat g ξ
    rw [h]; exact coe_cls (memLp_mul ha hM _)

theorem stronglyMeasurable_hat {α : Type*} [MeasurableSpace α] {G : α → ℝ → ℝ} (hG : Measurable (Function.uncurry G)) :
    StronglyMeasurable fun a => hat (G a) :=
  (Lp.fourierTransformₗᵢ ℝ ℂ).continuous.comp_stronglyMeasurable
    (stronglyMeasurable_cls (G := fun a U => (G a U : ℂ)) (Complex.measurable_ofReal.comp hG))

/-- The exchange of "almost every `δ`" and "almost every `v`". -/
theorem isMul_swap {μ ν : Measure ℝ} [SFinite μ] [SFinite ν] {a : ℝ → ℝ → ℝ → ℂ} (ha : Measurable fun p : ℝ × ℝ × ℝ => a p.1 p.2.1 p.2.2)
    {M : ℝ} (hM : ∀ δ v ξ, ‖a δ v ξ‖ ≤ M) {K : ℝ → ℝ → ℝ} {Kd : ℝ → ℝ → ℝ → ℝ} (hK : Measurable fun p : ℝ × ℝ => K p.1 p.2)
    (hKd : Measurable fun p : ℝ × ℝ × ℝ => Kd p.1 p.2.1 p.2.2) (h : ∀ᵐ δ ∂μ, ∀ᵐ v ∂ν, IsMul (a δ v) (K v) (Kd δ v)) :
    ∀ᵐ v ∂ν, ∀ᵐ δ ∂μ, IsMul (a δ v) (K v) (Kd δ v) := by
  refine (Measure.ae_ae_comm (p := fun δ v => IsMul (a δ v) (K v) (Kd δ v)) ?_).1 h
  have hr : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.1, q.1.2, q.2) := by fun_prop
  have ha1 : ∀ δ v, Measurable (a δ v) := fun δ v => ha.comp (by fun_prop : Measurable fun ξ : ℝ => (δ, v, ξ))
  have e : {p : ℝ × ℝ | IsMul (a p.1 p.2) (K p.2) (Kd p.1 p.2)} = {p : ℝ × ℝ | MemLp (fun U => (K p.2 U : ℂ)) 2 volume} ∩
      ({p : ℝ × ℝ | MemLp (fun U => (Kd p.1 p.2 U : ℂ)) 2 volume} ∩
        {p : ℝ × ℝ | hat (Kd p.1 p.2) = cls fun ξ => a p.1 p.2 ξ * hat (K p.2) ξ}) := by
    ext p; exact isMul_iff (ha1 _ _) (hM _ _)
  have m1 : Measurable (Function.uncurry fun (p : ℝ × ℝ) U => K p.2 U) := hK.comp (by fun_prop : Measurable fun q : (ℝ × ℝ) × ℝ => (q.1.2, q.2))
  have m2 : Measurable (Function.uncurry fun (p : ℝ × ℝ) U => Kd p.1 p.2 U) := hKd.comp hr
  have m3 : Measurable (Function.uncurry fun (p : ℝ × ℝ) ξ => a p.1 p.2 ξ) := ha.comp hr
  rw [e]
  refine (measurableSet_memLp (G := fun (p : ℝ × ℝ) U => (K p.2 U : ℂ)) (Complex.measurable_ofReal.comp m1)).inter
    ((measurableSet_memLp (G := fun (p : ℝ × ℝ) U => (Kd p.1 p.2 U : ℂ)) (Complex.measurable_ofReal.comp m2)).inter ?_)
  exact StronglyMeasurable.measurableSet_eq_fun (stronglyMeasurable_hat m2) (stronglyMeasurable_mul m3 (fun p => hM _ _) (stronglyMeasurable_hat m1))

theorem measurable_flat' (δ w : ℝ) : Measurable (flat δ w) := by
  have h1 : Measurable fun ξ : ℝ => (δ, w, ξ) := by fun_prop
  have h2 := measurable_flat.comp h1
  simpa only [Function.comp_def] using h2

/-- The norm of the difference in terms of the symbol. -/
theorem lintegral_sub_sq {a : ℝ → ℂ} (ha : Measurable a) {M : ℝ} (hM : ∀ ξ, ‖a ξ‖ ≤ M) {g u : ℝ → ℝ} (h : IsMul a g u) :
    ∫⁻ U, ENNReal.ofReal ((g U - u U) ^ 2) = ∫⁻ ξ, ‖(1 - a ξ) * hat g ξ‖ₑ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := (isMul_iff ha hM).1 h
  have e1 : hat g - hat u = 𝓕 (cls (fun U => (g U : ℂ)) - cls fun U => (u U : ℂ)) := ((Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _).symm
  have e2 : ‖hat g - hat u‖ₑ = ‖cls (fun U => (g U : ℂ)) - cls fun U => (u U : ℂ)‖ₑ := by
    rw [e1, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  have e3 := congrArg (fun x : ℝ≥0∞ => x ^ 2) e2
  simp only [sq_enorm] at e3
  refine Eq.trans ?_ (e3.symm.trans ?_)
  · refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (cls fun U => (g U : ℂ)) (cls fun U => (u U : ℂ)), coe_cls h1, coe_cls h2] with U f1 f2 f3
    rw [f1, Pi.sub_apply, f2, f3, ← Complex.ofReal_sub, ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  · refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (hat g) (hat u), coe_cls (memLp_mul ha hM (hat g))] with ξ f1 f2
    rw [f1, Pi.sub_apply, h3, f2]; congr 2; ring

theorem lintegral_hat {g : ℝ → ℝ} (h : MemLp (fun U => (g U : ℂ)) 2 volume) : ∫⁻ ξ, ‖hat g ξ‖ₑ ^ 2 = ∫⁻ U, ENNReal.ofReal (g U ^ 2) := by
  have e2 : ‖hat g‖ₑ = ‖cls (fun U => (g U : ℂ))‖ₑ := by rw [hat, ← ofReal_norm, ← ofReal_norm, Lp.norm_fourier_eq]
  rw [← sq_enorm, e2, sq_enorm]
  refine lintegral_congr_ae ((coe_cls h).mono fun U f => ?_)
  simp only
  rw [f, ← ofReal_norm, Complex.norm_real, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]

theorem norm_one_sub_flat {δ : ℝ} (hδ : 0 < δ) (w ξ : ℝ) : ‖1 - flat δ w ξ‖ ≤ 2 := by
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one]; linarith [norm_flat_le hδ w ξ]

theorem flat_diff_le {δ w : ℝ} (hδ : 0 < δ) {g u : ℝ → ℝ} (h : IsMul (flat δ w) g u) :
    ∫⁻ U, ENNReal.ofReal ((g U - u U) ^ 2) ≤ 4 * ∫⁻ U, ENNReal.ofReal (g U ^ 2) := by
  have h1 := (isMul_iff (measurable_flat' δ w) (norm_flat_le hδ w)).1 h
  rw [lintegral_sub_sq (measurable_flat' δ w) (norm_flat_le hδ w) h, ← lintegral_hat h1.1, ← lintegral_const_mul' _ _ (by simp)]
  refine lintegral_mono fun ξ => ?_
  rw [enorm_mul, mul_pow]
  gcongr
  calc ‖1 - flat δ w ξ‖ₑ ^ 2 ≤ (2 : ℝ≥0∞) ^ 2 := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (norm_one_sub_flat hδ w ξ)
    _ = 4 := by norm_num

/-- The flattened functions converge at fixed `v`. -/
theorem flat_tendsto {w : ℝ} (hw : 0 ≤ w) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hlim : Tendsto δ atTop (𝓝 0)) {g : ℝ → ℝ} {u : ℕ → ℝ → ℝ}
    (h : ∀ n, IsMul (flat (δ n) w) g (u n)) : Tendsto (fun n => ∫⁻ U, ENNReal.ofReal ((g U - u n U) ^ 2)) atTop (𝓝 0) := by
  have h1 := (isMul_iff (measurable_flat' (δ 0) w) (norm_flat_le (hδ 0) w)).1 (h 0)
  have hg : Measurable (hat g) := (Lp.stronglyMeasurable _).measurable
  simp_rw [fun n => lintegral_sub_sq (measurable_flat' (δ n) w) (norm_flat_le (hδ n) w) (h n)]
  have h2 : ∫⁻ ξ, 4 * ‖hat g ξ‖ₑ ^ 2 ≠ ⊤ := by
    rw [lintegral_const_mul' _ _ (by simp), ← sq_enorm]
    exact ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top enorm_ne_top)
  have h3 := tendsto_lintegral_of_dominated_convergence (μ := volume) (F := fun n ξ => ‖(1 - flat (δ n) w ξ) * hat g ξ‖ₑ ^ 2) (f := fun _ => 0)
    (fun ξ => 4 * ‖hat g ξ‖ₑ ^ 2) (fun n => (((measurable_const.sub (measurable_flat' (δ n) w)).mul hg).enorm.pow_const 2)) (fun n => .of_forall fun ξ => ?_) h2 ?_
  · simpa using h3
  · simp only
    rw [enorm_mul, mul_pow]
    gcongr
    calc ‖1 - flat (δ n) w ξ‖ₑ ^ 2 ≤ (2 : ℝ≥0∞) ^ 2 := by
          gcongr
          rw [← ofReal_norm, ← ENNReal.ofReal_ofNat]; exact ENNReal.ofReal_le_ofReal (norm_one_sub_flat (hδ n) w ξ)
      _ = 4 := by norm_num
  · filter_upwards [ae_zeta_ne hw] with ξ hξ
    have e1 : Tendsto (fun n => (1 - flat (δ n) w ξ) * hat g ξ) atTop (𝓝 ((1 - 1) * hat g ξ)) :=
      (tendsto_const_nhds.sub ((tendsto_flat hξ).comp hlim)).mul_const _
    have e2 := (ENNReal.continuous_pow 2).continuousAt.tendsto.comp e1.enorm
    simpa [Function.comp_def] using e2

/-- One term of the logarithmic mean. -/
theorem mean_step {w x y δ : ℝ} (hx0 : 0 < x) (hy : 0 ≤ y) (hyx : y ≤ x) {g u : ℝ → ℝ} (hδ : 0 < δ) (h1 : IsMul (flat δ w) g u) {H H' : ℝ → ℂ}
    (hH : H = fun U => (y : ℂ) * ((g U : ℂ) - u U)) (hH' : H' = fun ξ => (y : ℂ) * ((1 - flat δ w ξ) * hat g ξ)) :
    MemLp H 2 volume ∧ MemLp H' 2 volume ∧ 𝓕 (cls H) = cls H' ∧ ‖cls H‖ ≤ x * (‖hat g‖ + ‖hat g‖) := by
  obtain ⟨hG, h3, h4⟩ := (isMul_iff (measurable_flat' δ w) (norm_flat_le hδ w)).1 h1
  have m1 : MemLp H 2 volume := by rw [hH]; exact (hG.sub h3).const_mul _
  have m2 : MemLp H' 2 volume := by
    rw [hH']; exact (memLp_mul (measurable_const.sub (measurable_flat' δ w)) (norm_one_sub_flat hδ w) (hat g)).const_mul _
  have e1 : cls H = (y : ℂ) • (cls (fun U => (g U : ℂ)) - cls fun U => (u U : ℂ)) := by
    refine cls_eq m1 ?_
    filter_upwards [Lp.coeFn_smul (y : ℂ) (cls (fun U => (g U : ℂ)) - cls fun U => (u U : ℂ)),
      Lp.coeFn_sub (cls (fun U => (g U : ℂ))) (cls fun U => (u U : ℂ)), coe_cls hG, coe_cls h3] with U f1 f2 f3 f4
    rw [f1, Pi.smul_apply, f2, Pi.sub_apply, f3, f4, smul_eq_mul, hH]
  have e2 : 𝓕 (cls H) = (y : ℂ) • (hat g - hat u) := by
    rw [e1]
    exact ((Lp.fourierTransformₗᵢ ℝ ℂ).map_smul _ _).trans (congrArg _ ((Lp.fourierTransformₗᵢ ℝ ℂ).map_sub _ _))
  have e5 := coe_cls (memLp_mul (measurable_flat' δ w) (norm_flat_le hδ w) (hat g))
  rw [← h4] at e5
  refine ⟨m1, m2, ?_, ?_⟩
  · rw [e2]
    refine (cls_eq m2 ?_).symm
    filter_upwards [Lp.coeFn_smul (y : ℂ) (hat g - hat u), Lp.coeFn_sub (hat g) (hat u), e5] with ξ f1 f2 f3
    rw [f1, Pi.smul_apply, f2, Pi.sub_apply, f3, smul_eq_mul, hH']; ring
  · rw [← Lp.norm_fourier_eq, e2, norm_smul, Complex.norm_real, Real.norm_of_nonneg hy]
    have e3 : ‖hat u‖ ≤ ‖hat g‖ := by
      have := Lp.norm_le_mul_norm_of_ae_le_mul (f := hat u) (g := hat g) (c := 1) (by
        filter_upwards [e5] with ξ f1
        rw [f1, norm_mul]; gcongr; exact norm_flat_le hδ w ξ)
      rwa [one_mul] at this
    exact mul_le_mul hyx ((norm_sub_le _ _).trans (by gcongr)) (norm_nonneg _) hx0.le

/-- The logarithmic mean of the differences has the symbol `meanSym`. -/
theorem mean_isMul {w L : ℝ} (hL : 1 ≤ L) {g : ℝ → ℝ} (hg : Measurable g) {u : ℝ → ℝ → ℝ} (hu : Measurable (Function.uncurry u))
    (h : ∀ᵐ δ ∂volume.restrict (Ioc (Real.exp (-L)) 1), IsMul (flat δ w) g (u δ)) :
    IsMul (meanSym L w) g (fun U => ∫ δ in Ioc (Real.exp (-L)) 1, (L * δ)⁻¹ * (g U - u δ U)) := by
  set x := Real.exp (-L) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := by rw [hx, Real.exp_lt_one_iff]; linarith
  have hL0 : 0 < L := by linarith
  set ν := volume.restrict (Ioc x 1) with hν
  have hν0 : ν ≠ 0 := by
    rw [hν, Ne, Measure.restrict_eq_zero, Real.volume_Ioc, ENNReal.ofReal_eq_zero, not_le]; linarith
  have : (ae ν).NeBot := ae_neBot.2 hν0
  have hmem : ∀ᵐ δ ∂ν, δ ∈ Ioc x 1 := ae_restrict_mem measurableSet_Ioc
  have hG : MemLp (fun U => (g U : ℂ)) 2 volume := by
    obtain ⟨δ, h1, h2⟩ := (h.and hmem).exists
    exact ((isMul_iff (measurable_flat' δ w) (norm_flat_le (hx0.trans h2.1) w)).1 h1).1
  set H : ℝ → ℝ → ℂ := fun δ U => ((L * δ)⁻¹ : ℝ) * ((g U : ℂ) - u δ U) with hH
  set H' : ℝ → ℝ → ℂ := fun δ ξ => ((L * δ)⁻¹ : ℝ) * ((1 - flat δ w ξ) * hat g ξ) with hH'
  have hgm : Measurable (hat g) := (Lp.stronglyMeasurable _).measurable
  have mH : Measurable (Function.uncurry H) := by
    have e1 : Measurable fun p : ℝ × ℝ => u p.1 p.2 := hu
    have : Measurable fun p : ℝ × ℝ => (((L * p.1)⁻¹ : ℝ) : ℂ) * ((g p.2 : ℂ) - u p.1 p.2) := by fun_prop
    exact this
  have mH' : Measurable (Function.uncurry H') := by
    have e1 : Measurable fun p : ℝ × ℝ => flat p.1 w p.2 := by
      have h1 : Measurable fun p : ℝ × ℝ => (p.1, w, p.2) := by fun_prop
      have h2 := measurable_flat.comp h1
      simpa only [Function.comp_def] using h2
    have : Measurable fun p : ℝ × ℝ => (((L * p.1)⁻¹ : ℝ) : ℂ) * ((1 - flat p.1 w p.2) * hat g p.2) := by fun_prop
    exact this
  have key : ∀ᵐ δ ∂ν, MemLp (H δ) 2 volume ∧ MemLp (H' δ) 2 volume ∧ 𝓕 (cls (H δ)) = cls (H' δ) ∧ ‖cls (H δ)‖ ≤ (L * x)⁻¹ * (‖hat g‖ + ‖hat g‖) := by
    filter_upwards [h, hmem] with δ h1 h2
    have hδ : 0 < δ := hx0.trans h2.1
    have := h2.1.le
    exact mean_step (y := (L * δ)⁻¹) (by positivity) (by positivity) (by gcongr) hδ h1 rfl rfl
  have i1 : Integrable (fun δ => cls (H δ)) ν :=
    Integrable.of_bound (stronglyMeasurable_cls mH).aestronglyMeasurable _ (key.mono fun δ h => h.2.2.2)
  have i2 : Integrable (fun δ => cls (H' δ)) ν := by
    refine Integrable.of_bound (stronglyMeasurable_cls mH').aestronglyMeasurable ((L * x)⁻¹ * (‖hat g‖ + ‖hat g‖)) (key.mono fun δ h => ?_)
    rw [← h.2.2.1, Lp.norm_fourier_eq]; exact h.2.2.2
  have c1 := coe_integral mH (key.mono fun δ h => h.1) i1
  have c2 := coe_integral mH' (key.mono fun δ h => h.2.1) i2
  have e1 : 𝓕 (∫ δ, cls (H δ) ∂ν : LC) = ∫ δ, cls (H' δ) ∂ν := by
    refine ((Lp.fourierTransformₗᵢ ℝ ℂ).toLinearIsometry.integral_comp_comm (fun δ => cls (H δ))).symm.trans ?_
    exact integral_congr_ae (key.mono fun δ h => h.2.2.1)
  refine ⟨cls fun U => (g U : ℂ), ∫ δ, cls (H δ) ∂ν, coe_cls hG, c1.trans (.of_forall fun U => ?_), ?_⟩
  · simp only [hH]
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (.of_forall fun δ => by push_cast; ring)
  · rw [e1]
    refine c2.trans (.of_forall fun ξ => ?_)
    simp only [hH']
    change _ = meanSym L w ξ * hat g ξ
    rw [meanSym, intervalIntegral.integral_of_le hx1.le, ← integral_const_mul, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun δ => ?_)
    simp only
    push_cast
    rw [mul_inv]; ring

end HalfStrip.FreeTail.Strip
