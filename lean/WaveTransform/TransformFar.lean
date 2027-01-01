/-
The transform, part 26: far movers are almost in the range of `W`, so the kernel of `T` is almost orthogonal to them.
-/
import WaveTransform.TransformInv
import WaveTransform.TransformOsc

namespace WaveTransform.Op

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves WaveTransform.Wave WaveTransform.Ker WaveTransform.Nice WaveTransform.Iso WaveTransform.Mover WaveTransform.Syn Omega
  WaveTransform.Vec ZeroWaves.Wall WaveTransform.Four

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ} {R : ℕ} {η : ℝ → ℝ} {n d ε τ : ℝ}

/-- The mover. -/
noncomputable def gg (E : End) (η : ℝ → ℝ) (R : ℕ) (ε τ : ℝ) : P2 E :=
  WithLp.toLp 2 (vec E.rad (fun y => η (y - R * τ)) (sn R), ε • vec E.rad (fun y => η (y - R * τ)) (cs R))

theorem gg_norm (h : Tst E η n d) (hR : E.Freq R) (hε : ε * ε = 1) (hτ : 0 ≤ τ) : ‖gg E η R ε τ‖ ^ 2 = Real.pi * ∫ y, η y ^ 2 := by
  have hs := shift h (a := R * τ) (by positivity)
  obtain ⟨t1, t2⟩ := OvB.trig (R := R) (L := R) hR.1 Iff.rfl
  rw [ite_eq_left rfl] at t1 t2
  have e : ∫ y, η (y - R * τ) * η (y - R * τ) = ∫ y, η y ^ 2 := by
    rw [integral_sub_right_eq_self (fun y => η y * η y)]; simp only [sq]
  have n1 : ‖vec E.rad (fun y => η (y - R * τ)) (sn R)‖ ^ 2 = (∫ y, η y ^ 2) * (Real.pi / 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_vec hs hs (sn_cont R) (sn_cont R), e]; exact congrArg _ t1
  have n2 : ‖vec E.rad (fun y => η (y - R * τ)) (cs R)‖ ^ 2 = (∫ y, η y ^ 2) * (Real.pi / 2) := by
    rw [← real_inner_self_eq_norm_sq, inner_vec hs hs (cs_cont R) (cs_cont R), e]; exact congrArg _ t2
  rw [norm_pair]
  change ‖vec E.rad (fun y => η (y - R * τ)) (sn R)‖ ^ 2 + ‖ε • vec E.rad (fun y => η (y - R * τ)) (cs R)‖ ^ 2 = _
  rw [norm_smul, mul_pow, n1, n2, Real.norm_eq_abs, sq_abs, sq ε, hε]; ring

/-- The free coefficient, as an integral over the strip. -/
theorem free_co (h : Tst E η n d) (hR : E.Freq R) (hτ : 0 ≤ τ) (t σ : ℝ) :
    ∫ p in cyl E.rad, (η (p.1 - R * τ) * sn R p.2 * (freeWave R σ t).1 p + ε * (η (p.1 - R * τ) * cs R p.2) * (freeWave R σ t).2 p) =
      √(2 / Real.pi) * (Real.pi / 2) * fc η (fun _ => t) ε R τ σ := by
  have hs := shift h (a := R * τ) (by positivity)
  obtain ⟨t1, t2⟩ := OvB.trig (R := R) (L := R) hR.1 Iff.rfl
  rw [ite_eq_left rfl, intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo] at t1 t2
  have cη := hs.smooth.continuous
  have c0 := h.smooth.continuous
  have key : ∀ f b : ℝ → ℝ, Continuous f → Continuous b → IntegrableOn (fun p : ℝ × ℝ => (η (p.1 - R * τ) * f p.1) * b p.2) (cyl E.rad) ∧
      ∫ p in cyl E.rad, (η (p.1 - R * τ) * f p.1) * b p.2 = (∫ y, η (y - R * τ) * f y) * ∫ s in Ioo 0 Real.pi, b s := fun f b hf hb => by
    constructor
    · have i1 : IntegrableOn (fun p : ℝ × ℝ => (η (p.1 - R * τ) * f p.1) * b p.2) (Icc (n + R * τ) (d + R * τ) ×ˢ Icc 0 Real.pi) := by
        apply ContinuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
        have : Continuous fun p : ℝ × ℝ => η (p.1 - R * τ) := cη.comp continuous_fst
        exact ((this.mul (hf.comp continuous_fst)).mul (hb.comp continuous_snd)).continuousOn
      have i2 : IntegrableOn (fun p : ℝ × ℝ => (η (p.1 - R * τ) * f p.1) * b p.2) (univ ×ˢ Icc 0 Real.pi) := by
        refine i1.of_forall_sdiff_eq_zero (MeasurableSet.univ.prod measurableSet_Icc) fun p hp => ?_
        rw [zero_Icc hs p.1 fun h' => hp.2 ⟨h', hp.1.2⟩]; ring
      exact i2.mono_set (prod_mono (subset_univ _) Ioo_subset_Icc_self)
    · rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := E.rad) fun y hy => ?_, ← setIntegral_prod_mul]
      · rfl
      · rw [hs.zero y fun h1 => hy (hs.sub (Ioo_subset_Icc_self h1)), zero_mul]
  obtain ⟨a1, a2⟩ := key (fun y => √(2 / Real.pi) * Real.sin (σ / R * y + t)) (fun s => Real.sin (R / 2 * s) * Real.sin (R / 2 * s)) (by fun_prop) (by fun_prop)
  obtain ⟨b1, b2⟩ := key (fun y => √(2 / Real.pi) * (ε * Real.cos (σ / R * y + t))) (fun s => Real.cos (R / 2 * s) * Real.cos (R / 2 * s)) (by fun_prop) (by fun_prop)
  have e : ∀ p : ℝ × ℝ, η (p.1 - R * τ) * sn R p.2 * (freeWave R σ t).1 p + ε * (η (p.1 - R * τ) * cs R p.2) * (freeWave R σ t).2 p =
      η (p.1 - R * τ) * (√(2 / Real.pi) * Real.sin (σ / R * p.1 + t)) * (Real.sin (R / 2 * p.2) * Real.sin (R / 2 * p.2)) +
        η (p.1 - R * τ) * (√(2 / Real.pi) * (ε * Real.cos (σ / R * p.1 + t))) * (Real.cos (R / 2 * p.2) * Real.cos (R / 2 * p.2)) := fun p => by
    simp only [freeWave, sn, cs]; ring
  simp only [e]
  rw [integral_add a1 b1, a2, b2, t1, t2, fc, ← add_mul, ← integral_add]
  · rw [mul_right_comm, ← integral_const_mul]
    congr 1
    exact integral_congr_ae (.of_forall fun y => by simp only; ring)
  all_goals
    refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.intro (isCompact_Icc (a := n + R * τ) (b := d + R * τ)) fun y hy => ?_)
    rw [zero_Icc hs y hy, zero_mul]

/-- The coefficients of the far mover are almost the free ones. -/
theorem near (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (h : Tst E η n d) (hε : ε * ε = 1) (S : ℝ) : ∃ K, 0 ≤ K ∧ ∀ τ ≥ 0, 1 ≤ n + R * τ → ∀ σ ∈ Icc (-S) S,
    |co E U (gg E η R ε τ) R σ - √(2 / Real.pi) * (Real.pi / 2) * fc η (θ R) ε R τ σ| ≤ K * Real.exp (-(τ / 2)) := by
  obtain ⟨C, hC, hf⟩ := far hE hU hR S
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := n) (b := d)).exists_bound_of_continuousOn h.smooth.continuous.continuousOn
  have hM' : ∀ y, |η y| ≤ |M| := fun y => by
    by_cases hy : y ∈ Icc n d
    · exact (hM y hy).trans (le_abs_self M)
    · rw [zero_Icc h y hy, abs_zero]; positivity
  have hε1 : |ε| = 1 := by
    have h1 := abs_mul_abs_self ε
    rw [hε] at h1
    nlinarith [abs_nonneg ε]
  have hd := h.lt
  refine ⟨2 * |M| * C * Real.exp (-(n / 2)) * ((d - n) * Real.pi), by have := sub_pos.2 hd; positivity, fun τ hτ hn σ hσ => ?_⟩
  have hs := shift h (a := R * τ) (by positivity)
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR.1
  have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
  set f1 : ℝ × ℝ → ℝ := fun p => η (p.1 - R * τ) * sn R p.2
  set f2 : ℝ × ℝ → ℝ := fun p => η (p.1 - R * τ) * cs R p.2
  set K : Set (ℝ × ℝ) := Icc (n + R * τ) (d + R * τ) ×ˢ Icc 0 Real.pi with hK
  have mK : MeasurableSet K := measurableSet_Icc.prod measurableSet_Icc
  have hKv : volume K ≠ ⊤ := (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  have vK : volume.real K = (d - n) * Real.pi := by
    have : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume := rfl
    rw [this, hK, measureReal_prod_prod, Real.volume_real_Icc_of_le (by linarith), Real.volume_real_Icc_of_le Real.pi_pos.le]; ring
  have e1 : co E U (gg E η R ε τ) R σ = ∫ p in cyl E.rad, (f1 p * (U R σ).1 p + ε * f2 p * (U R σ).2 p) := by
    refine integral_congr_ae ?_
    filter_upwards [vec_ae E.rad hs.smooth.continuous (zero_Icc hs) (sn_cont R), vec_ae E.rad hs.smooth.continuous (zero_Icc hs) (cs_cont R),
      Lp.coeFn_smul ε (vec E.rad (fun y => η (y - R * τ)) (cs R))] with p a1 a2 a3
    change vec E.rad (fun y => η (y - R * τ)) (sn R) p * _ + (ε • vec E.rad (fun y => η (y - R * τ)) (cs R) : Cyl E.rad) p * _ = _
    rw [a3, Pi.smul_apply, a1, a2, smul_eq_mul]
  have e2 := free_co (ε := ε) h hR hτ (θ R σ) σ
  have e3 : fc η (fun _ => θ R σ) ε R τ σ = fc η (θ R) ε R τ σ := rfl
  rw [e3] at e2
  have cη := hs.smooth.continuous
  -- both integrands live on the box and are continuous there
  have ibox : ∀ g1 g2 : ℝ × ℝ → ℝ, ContinuousOn g1 (E.rad ×ˢ Icc 0 Real.pi) → ContinuousOn g2 (E.rad ×ˢ Icc 0 Real.pi) →
      Integrable (fun p => f1 p * g1 p + ε * f2 p * g2 p) (volume.restrict (cyl E.rad)) := fun g1 g2 c1 c2 => by
    have sub : K ⊆ E.rad ×ˢ Icc 0 Real.pi := prod_mono hs.sub le_rfl
    have cf1 : Continuous f1 := (cη.comp continuous_fst).mul ((sn_cont R).comp continuous_snd)
    have cf2 : Continuous f2 := (cη.comp continuous_fst).mul ((cs_cont R).comp continuous_snd)
    have i1 : IntegrableOn (fun p => f1 p * g1 p + ε * f2 p * g2 p) K :=
      ((cf1.continuousOn.mul (c1.mono sub)).add ((continuous_const.mul cf2).continuousOn.mul (c2.mono sub))).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have i2 : IntegrableOn (fun p => f1 p * g1 p + ε * f2 p * g2 p) (E.rad ×ˢ Icc 0 Real.pi) := by
      refine i1.of_forall_sdiff_eq_zero ((Fun.rad_open E).measurableSet.prod measurableSet_Icc) fun p hp => ?_
      have : η (p.1 - R * τ) = 0 := zero_Icc hs p.1 fun h' => hp.2 ⟨h', hp.1.2⟩
      simp only [f1, f2, this]; ring
    exact i2.mono_set (prod_mono le_rfl Ioo_subset_Icc_self)
  have j1 := ibox _ _ (hU.solution R hR σ).smooth.1.continuousOn (hU.solution R hR σ).smooth.2.continuousOn
  have j2 := ibox (freeWave R σ (θ R σ)).1 (freeWave R σ (θ R σ)).2 (by unfold freeWave; fun_prop) (by unfold freeWave; fun_prop)
  rw [e1, ← e2, ← integral_sub j1 j2]
  have bd : ∀ᵐ p ∂volume.restrict (cyl E.rad), ‖f1 p * (U R σ).1 p + ε * f2 p * (U R σ).2 p - (f1 p * (freeWave R σ (θ R σ)).1 p + ε * f2 p * (freeWave R σ (θ R σ)).2 p)‖ ≤
      K.indicator (fun _ => 2 * |M| * C * Real.exp (-(n / 2)) * Real.exp (-(τ / 2))) p := by
    filter_upwards [mem] with p hp
    by_cases hk : p.1 ∈ Icc (n + R * τ) (d + R * τ)
    · have hpK : p ∈ K := ⟨hk, Ioo_subset_Icc_self hp.2⟩
      obtain ⟨g1, g2, -, -⟩ := hf σ hσ p hp (hn.trans hk.1)
      have hexp : Real.exp (-(p.1 / 2)) ≤ Real.exp (-(n / 2)) * Real.exp (-(τ / 2)) := by
        rw [← Real.exp_add]
        refine Real.exp_le_exp.2 ?_
        have := mul_le_mul_of_nonneg_right hR1 hτ
        linarith [hk.1]
      have g1' := g1.trans (mul_le_mul_of_nonneg_left hexp hC)
      have g2' := g2.trans (mul_le_mul_of_nonneg_left hexp hC)
      have l1 : |f1 p| ≤ |M| := by
        simp only [f1]; rw [abs_mul]
        exact (mul_le_mul (hM' _) (Real.abs_sin_le_one _) (abs_nonneg _) (abs_nonneg _)).trans (by rw [mul_one])
      have l2 : |f2 p| ≤ |M| := by
        simp only [f2]; rw [abs_mul]
        exact (mul_le_mul (hM' _) (Real.abs_cos_le_one _) (abs_nonneg _) (abs_nonneg _)).trans (by rw [mul_one])
      rw [indicator_of_mem hpK, Real.norm_eq_abs, show f1 p * (U R σ).1 p + ε * f2 p * (U R σ).2 p - (f1 p * (freeWave R σ (θ R σ)).1 p + ε * f2 p * (freeWave R σ (θ R σ)).2 p) =
        f1 p * ((U R σ).1 p - (freeWave R σ (θ R σ)).1 p) + ε * (f2 p * ((U R σ).2 p - (freeWave R σ (θ R σ)).2 p)) by ring]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul ε, hε1, one_mul, abs_mul (f1 p), abs_mul (f2 p)]
      have m1 := mul_le_mul l1 g1' (abs_nonneg _) (abs_nonneg M)
      have m2 := mul_le_mul l2 g2' (abs_nonneg _) (abs_nonneg M)
      linarith
    · have : η (p.1 - R * τ) = 0 := zero_Icc hs p.1 hk
      simp only [f1, f2, this]
      rw [show ∀ a b c d e f : ℝ, 0 * a * b + ε * (0 * c) * d - (0 * a * e + ε * (0 * c) * f) = 0 by intros; ring, norm_zero]
      exact indicator_nonneg (fun _ _ => by positivity) _
  have hi : Integrable (K.indicator fun _ => 2 * |M| * C * Real.exp (-(n / 2)) * Real.exp (-(τ / 2))) (volume.restrict (cyl E.rad)) :=
    ((integrable_indicator_iff mK).2 (integrableOn_const hKv)).restrict
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hi bd).trans ?_
  refine (setIntegral_le_integral ((integrable_indicator_iff mK).2 (integrableOn_const hKv)) (.of_forall fun p => indicator_nonneg (fun _ _ => by positivity) _)).trans (le_of_eq ?_)
  rw [integral_indicator mK, setIntegral_const, vK, smul_eq_mul]; ring

/-- **Far movers are almost in the range of `W`.** -/
theorem far_mass (hE : E.Adm) (hU : IsWaveFamily E U θ) (hR : E.Freq R) (h : Tst E η n d) (hε : ε * ε = 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ τ in atTop, Real.pi * (∫ y, η y ^ 2) - δ ≤ ‖T hE hU (gg E η R ε τ)‖ ^ 2 := by
  have hR0 : (0 : ℝ) < R := Nat.cast_pos.2 hR.1
  have hw := wt_pos hR
  have hwR : wt R * (Real.pi * R) = 1 := by unfold wt; have := Real.pi_pos; field_simp
  set a := √(2 / Real.pi) * (Real.pi / 2) with ha
  have ha0 : 0 ≤ a := by positivity
  have ha2 : a * a = Real.pi / 2 := by
    rw [ha, show ∀ x y : ℝ, x * y * (x * y) = (x * x) * (y * y) by intros; ring, Real.mul_self_sqrt (by positivity)]
    have := Real.pi_pos; field_simp
  have hη := h.smooth.continuous
  have h0 : ∀ y, max |n| |d| < |y| → η y = 0 := fun y hy => zero_Icc h y fun h' => absurd (abs_le_max_abs_abs h'.1 h'.2) (not_le.2 hy)
  have cθ := (theta_smooth hU hR).continuous
  obtain ⟨S, hS, ho⟩ := osc hη h0 cθ hε hR0 (δ := δ * R) (by positivity)
  obtain ⟨K, hK, hn⟩ := near hE hU hR h hε S
  set A := 2 * ∫ y, |η y| with hA
  have hA0 : 0 ≤ A := mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _)
  have t : Tendsto (fun τ : ℝ => wt R * (2 * S * (2 * (a * A) * (K * Real.exp (-(τ / 2)))))) atTop (𝓝 (wt R * (2 * S * (2 * (a * A) * (K * 0))))) :=
    ((((Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)).const_mul K).const_mul _).const_mul _).const_mul _
  simp only [mul_zero] at t
  filter_upwards [ho, t.eventually_lt_const (show 0 < δ / 2 by linarith), eventually_ge_atTop 0, eventually_ge_atTop ((1 - n) / R)] with τ h1 h2 h3 h4
  have h5 : 1 ≤ n + R * τ := by rw [div_le_iff₀ hR0] at h4; linarith
  set x := T hE hU (gg E η R ε τ) ⟨R, hR⟩ with hx
  have b1 : ‖x‖ ≤ ‖T hE hU (gg E η R ε τ)‖ := lp.norm_apply_le_norm two_ne_zero _ _
  have hs := shift h (a := R * τ) (by positivity)
  have bnd : ∀ᵐ p ∂volume.restrict (cyl E.rad), d + R * τ ≤ p.1 → (gg E η R ε τ).fst p = 0 ∧ (gg E η R ε τ).snd p = 0 := by
    filter_upwards [vec_ae E.rad hs.smooth.continuous (zero_Icc hs) (sn_cont R), vec_ae E.rad hs.smooth.continuous (zero_Icc hs) (cs_cont R),
      Lp.coeFn_smul ε (vec E.rad (fun y => η (y - R * τ)) (cs R))] with p a1 a2 a3 hp
    have z : η (p.1 - R * τ) = 0 := hs.zero p.1 fun h' => absurd h'.2 (not_lt.2 hp)
    constructor
    · change vec E.rad (fun y => η (y - R * τ)) (sn R) p = 0
      rw [a1, z, zero_mul]
    · change (ε • vec E.rad (fun y => η (y - R * τ)) (cs R) : Cyl E.rad) p = 0
      rw [a3, Pi.smul_apply, a2, z, zero_mul, smul_zero]
  have hb := band hE hU hR bnd
  have ix : Integrable fun σ => x σ ^ 2 := (integrable_smul_measure (ENNReal.ofReal_pos.2 hw).ne' ENNReal.ofReal_ne_top).1 (Lp.memLp x).integrable_sq
  have b2 : ‖x‖ ^ 2 = wt R * ∫ σ, x σ ^ 2 := by rw [← real_inner_self_eq_norm_sq, inner_ms hw]; simp only [sq]
  have b3 : ∫ σ in Icc (-S) S, x σ ^ 2 ≤ ∫ σ, x σ ^ 2 := setIntegral_le_integral ix (.of_forall fun _ => sq_nonneg _)
  have ifc : IntegrableOn (fun σ => a * a * fc η (θ R) ε R τ σ ^ 2 - 2 * (a * A) * (K * Real.exp (-(τ / 2)))) (Icc (-S) S) := by
    have c : Continuous fun σ => fc η (θ R) ε R τ σ := by
      obtain ⟨B, hB⟩ := eta_bd hη h0
      have cw := wave_cont hB
      simp only [fc_eq hη h0 hR0.ne']
      exact Complex.continuous_re.comp (by fun_prop)
    exact Continuous.integrableOn_Icc (by fun_prop)
  have b4 : ∫ σ in Icc (-S) S, (a * a * fc η (θ R) ε R τ σ ^ 2 - 2 * (a * A) * (K * Real.exp (-(τ / 2)))) ≤ ∫ σ in Icc (-S) S, x σ ^ 2 := by
    refine setIntegral_mono_on_ae ifc ix.integrableOn measurableSet_Icc ?_
    filter_upwards [hb] with σ e hσ
    have g1 := hn τ h3 h5 σ hσ
    have g2 := fc_le (θ := θ R) hη h0 hε hR0.ne' τ σ
    rw [hx, e]
    set u := co E U (gg E η R ε τ) R σ
    set v := fc η (θ R) ε R τ σ
    have g3 : |a * v| ≤ a * A := by rw [abs_mul, abs_of_nonneg ha0]; exact mul_le_mul_of_nonneg_left g2 ha0
    have g4 : |2 * (a * v) * (u - a * v)| ≤ 2 * (a * A) * (K * Real.exp (-(τ / 2))) := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul (mul_le_mul_of_nonneg_left g3 zero_le_two) g1 (abs_nonneg _) (by positivity)
    have g5 := neg_abs_le (2 * (a * v) * (u - a * v))
    nlinarith [sq_nonneg (u - a * v)]
  have e1 : ∫ σ in Icc (-S) S, (a * a * fc η (θ R) ε R τ σ ^ 2 - 2 * (a * A) * (K * Real.exp (-(τ / 2)))) =
      Real.pi / 2 * (∫ σ in Icc (-S) S, fc η (θ R) ε R τ σ ^ 2) - 2 * S * (2 * (a * A) * (K * Real.exp (-(τ / 2)))) := by
    have ic : IntegrableOn (fun _ : ℝ => 2 * (a * A) * (K * Real.exp (-(τ / 2)))) (Icc (-S) S) := Continuous.integrableOn_Icc continuous_const
    have ib : IntegrableOn (fun σ => a * a * fc η (θ R) ε R τ σ ^ 2) (Icc (-S) S) := by
      have := ifc.add ic
      refine this.congr (.of_forall fun σ => ?_)
      simp only [Pi.add_apply]; ring
    rw [integral_sub ib ic, integral_const_mul, setIntegral_const, Real.volume_real_Icc_of_le (by linarith), smul_eq_mul, ha2]; ring
  rw [e1] at b4
  have b5 := mul_le_mul_of_nonneg_left (b4.trans b3) hw.le
  rw [← b2] at b5
  have b6 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ wt R * (Real.pi / 2) by positivity)
  have b7 : ‖x‖ ^ 2 ≤ ‖T hE hU (gg E η R ε τ)‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) b1 2
  have b8 : wt R * (Real.pi / 2) * (2 * Real.pi * R * (∫ y, η y ^ 2) - δ * R) = Real.pi * (∫ y, η y ^ 2) - δ / 2 := by
    linear_combination (Real.pi * (∫ y, η y ^ 2) - δ / 2) * hwR
  rw [b8] at b6
  nlinarith

theorem far_Nn (hE : E.Adm) (hU : IsWaveFamily E U θ) : Far (Nn hE hU) := by
  intro R hR η n d h ε hε δ hδ
  filter_upwards [far_mass hE hU hR h hε (show 0 < δ ^ 2 by positivity), eventually_ge_atTop 0] with τ h1 h2 u hu
  set g := gg E η R ε τ with hg
  have e : inner ℝ u.fst (vec E.rad (fun y => η (y - R * τ)) (sn R)) + ε * inner ℝ u.snd (vec E.rad (fun y => η (y - R * τ)) (cs R)) = inner ℝ u (g - W hE hU (T hE hU g)) := by
    rw [inner_sub_right, ← inner_T, hu.1, inner_zero_left, sub_zero, inner_pair, ← inner_smul_right]; rfl
  have n1 : ‖g - W hE hU (T hE hU g)‖ ^ 2 = ‖g‖ ^ 2 - ‖T hE hU g‖ ^ 2 := by
    rw [@norm_sub_sq_real, ← inner_T, real_inner_self_eq_norm_sq, (W hE hU).norm_map]; ring
  rw [e, mul_comm]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine abs_le_of_sq_le_sq' ?_ hδ.le |>.2
  rw [n1, gg_norm h hR hε h2]; linarith

/-- **Completeness**: the kernel of `T` is the kernel of `Ω`. -/
theorem ker_iff (hE : E.Adm) (hU : IsWaveFamily E U θ) (h : P2 E) : T hE hU h = 0 ↔ Om E.graph h 0 := by
  refine ⟨fun h0 => ?_, ker_T hE hU⟩
  set Z : Submodule ℝ (P2 E) := (graphOm E.graph).comap (LinearMap.inl ℝ (P2 E) (P2 E))
  have mZ : ∀ z, z ∈ Z ↔ Om E.graph z 0 := fun z => Iff.rfl
  have cZ : IsClosed (Z : Set (P2 E)) := (isClosed_graphOm (Close.graph_closed E)).preimage (by change Continuous fun z : P2 E => (z, (0 : P2 E)); fun_prop)
  have : CompleteSpace Z := cZ.completeSpace_coe
  obtain ⟨y, hy, z, hz, e⟩ := Z.exists_add_mem_mem_orthogonal h
  have hzN : z ∈ Nn hE hU := by
    refine ⟨?_, fun w hw => (Submodule.mem_orthogonal' _ _).1 hz w ((mZ w).2 hw)⟩
    have := ker_T hE hU ((mZ y).1 hy)
    rw [e, map_add, this, zero_add] at h0; exact h0
  rw [e, eq_zero (inv hE hU) (far_Nn hE hU) hzN, add_zero]
  exact (mZ y).1 hy

end WaveTransform.Op
