/-
The outer part of a tail, 30: the proof of `exists_outer`.
-/
import HalfStrip.FreeTailOuterTrace

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ}

/-- Products of `f` with functions of the weighted space on one line. -/
theorem pair_line (hf : Measurable f) {v : ℝ} {φ : ℝ → ℝ} (hφ : AEStronglyMeasurable φ) : ∫⁻ U, ‖f (U, v) * φ U‖ₑ ≤
    Nm f v * (∫⁻ U, ENNReal.ofReal (bra U * φ U ^ 2)) ^ (1 / 2 : ℝ) := by
  have := cs_bra' (g := fun U => f (U, v)) (G := fun U => (φ U : ℂ)) (hf.comp (by fun_prop)) (Complex.continuous_ofReal.comp_aestronglyMeasurable hφ)
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · congr 1; ext U
    rw [← ofReal_norm, ← ofReal_norm, ← Complex.ofReal_mul, Complex.norm_real]
  · rw [Nm]; congr 3; ext U
    rw [enorm_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (bra_pos U).le]

theorem isMul_meas {a : ℝ → ℂ} {g u : ℝ → ℝ} (h : IsMul a g u) : AEStronglyMeasurable u := by
  obtain ⟨A, B, -, hB, -⟩ := h
  have := (Lp.aestronglyMeasurable B).congr hB
  simpa using this.re

/-- The trace at `v = c`, against a test function. -/
theorem trace_test (hc : 0 < c) (hδ : 0 < δ) {fδ kδ : ℝ × ℝ → ℝ} (h : IsTail c lam U₀ f k) (h' : IsFlattened c lam U₀ δ f k fδ kδ) {G : ℝ × ℝ → ℝ} (cG : Continuous G)
    {ψ : ℝ → ℝ} (c1 : ContDiff ℝ ∞ ψ) (c2 : HasCompactSupport ψ)
    (hG : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, G (U, v) * ψ U = ∫ U, f (U, v) * ((2 * Real.pi)⁻¹ * (mult (c ^ 2 - v ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re)) :
    ∫ U, fδ (U, c) * ψ U = ∫ U, G (U, c) * ψ U := by
  obtain ⟨C, hC⟩ := lipschitz_multiplier
  obtain ⟨M, hM⟩ := flat_lipschitz c hδ
  obtain ⟨K, hK⟩ := inner_small hc hδ
  set P := ∫⁻ U, ENNReal.ofReal (bra U * ψ U ^ 2) with hP
  have hPt : P < ⊤ := by
    have : Integrable fun U => bra U * ψ U ^ 2 := by
      have := c1.continuous
      have := continuous_bra
      refine Continuous.integrable_of_hasCompactSupport (by fun_prop) (c2.mono fun U hU hh => hU ?_)
      simp [hh]
    exact this.lintegral_lt_top
  have cont : ∀ {F : ℝ × ℝ → ℝ}, ContinuousOn F (univ ×ˢ Icc (-c) c) → ContinuousOn (fun v => ∫ U, F (U, v) * ψ U) (Icc (-c) c) := by
    intro F hF
    refine continuousOn_integral_of_compact_support (k := tsupport ψ) (f := fun v U => F (U, v) * ψ U) c2.isCompact ?_ fun v U _ hU => by
      rw [image_eq_zero_of_notMem_tsupport hU, mul_zero]
    refine ContinuousOn.mul (hF.comp (by fun_prop) fun p hp => ⟨mem_univ _, hp.1⟩) ?_
    exact (c1.continuous.comp continuous_snd).continuousOn
  have hD := (cont h'.1.cont).sub (cont (F := G) cG.continuousOn)
  have fin : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), Nm f v < ⊤ := ae_lt_top (measurable_Nm h.meas) (Nm_f_int hc h).ne
  have est : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ENNReal.ofReal (((∫ U, fδ (U, v) * ψ U) - ∫ U, G (U, v) * ψ U) ^ 2 * (wall c v ^ 3)⁻¹) ≤
      ENNReal.ofReal (|C| * K ^ 2) * P * (Nm f v ^ 2 * ENNReal.ofReal (wall c v)⁻¹) := by
    filter_upwards [hG, fin, h'.2, ae_restrict_mem measurableSet_Ioo] with v h1 h2 h3 hv
    have w0 := wall_pos hv
    obtain ⟨m1, m2, m3⟩ := hM (wall c v) ⟨w0.le, wall_le hc v⟩
    obtain ⟨b, i⟩ := fourier_test c1 c2
    set φ₁ : ℝ → ℝ := fun U => (2 * Real.pi)⁻¹ * (mult (c ^ 2 - v ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re with hφ₁
    have s1 := exists_out hδ hv m1 m3 c1 c2
    obtain ⟨φ₂, s2, -⟩ := exists_symbol (lip_conj m2).continuous.measurable (M := M) (fun ξ => by rw [RCLike.norm_conj]; exact m1 ξ) (fun ξ => by rw [flat_neg]) b i
    have s3 := isMul_sub s2 s1
    obtain ⟨k1, k2⟩ := hK ⟨wall c v, w0.le⟩ (wall_le hc v)
    have n1 := hC _ _ (fun ξ => by
      rw [RCLike.norm_conj]; unfold outer; split_ifs
      · exact m1 ξ
      · rw [norm_zero]; exact M.2) (lip_conj m3) _ _ s1
    have n3 := hC _ _ k1 k2 _ _ s3
    have j : ∀ {φ : ℝ → ℝ}, AEStronglyMeasurable φ → ∫⁻ U, ENNReal.ofReal (bra U * φ U ^ 2) < ⊤ → Integrable fun U => f (U, v) * φ U := fun hφ hh =>
      ⟨(h.meas.comp (by fun_prop : Measurable fun U : ℝ => (U, v))).aestronglyMeasurable.mul hφ, (pair_line h.meas hφ).trans_lt
        (ENNReal.mul_lt_top h2 (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hh.ne))⟩
    have j1 := j (isMul_meas s1) (n1.trans_lt (ENNReal.mul_lt_top (by simp) hPt))
    have j3 := j (isMul_meas s3) (n3.trans_lt (ENNReal.mul_lt_top (by simp) hPt))
    have e : (∫ U, fδ (U, v) * ψ U) - ∫ U, G (U, v) * ψ U = ∫ U, f (U, v) * (φ₂ U - φ₁ U) := by
      rw [h1, h3.2 ψ φ₂ c1 c2 s2, sub_eq_iff_eq_add, ← integral_add j3 j1]
      congr 1; ext U; ring
    rw [e]
    set I := ∫ U, f (U, v) * (φ₂ U - φ₁ U) with hI
    have b1 : ENNReal.ofReal (I ^ 2) ≤ Nm f v ^ 2 * (ENNReal.ofReal (|C| * K ^ 2 * wall c v ^ 2) * P) := by
      have a1 : ‖I‖ₑ ≤ _ := (enorm_integral_le_lintegral_enorm _).trans (pair_line h.meas (isMul_meas s3))
      have a2 : ENNReal.ofReal (I ^ 2) = ‖I‖ₑ ^ 2 := by
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
      rw [a2]
      refine (pow_le_pow_left₀ (by simp) a1 2).trans ?_
      rw [mul_pow, rpow_half_sq]
      refine mul_le_mul_right (n3.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)) _
      change C * ((K : ℝ) * wall c v) ^ 2 ≤ _
      rw [mul_pow, ← mul_assoc]
      gcongr; exact le_abs_self C
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    calc _ ≤ Nm f v ^ 2 * (ENNReal.ofReal (|C| * K ^ 2 * wall c v ^ 2) * P) * ENNReal.ofReal (wall c v ^ 3)⁻¹ := mul_le_mul_left b1 _
      _ = P * Nm f v ^ 2 * (ENNReal.ofReal (|C| * K ^ 2 * wall c v ^ 2) * ENNReal.ofReal (wall c v ^ 3)⁻¹) := by ring
      _ = P * Nm f v ^ 2 * (ENNReal.ofReal (|C| * K ^ 2) * ENNReal.ofReal (wall c v)⁻¹) := by
        have ew : |C| * K ^ 2 * wall c v ^ 2 * (wall c v ^ 3)⁻¹ = |C| * K ^ 2 * (wall c v)⁻¹ := by
          have := w0.ne'
          field_simp
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ew]
      _ = _ := by ring
  refine sub_eq_zero.mp (trace_zero hc hD ((lintegral_mono_ae est).trans_lt ?_))
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hPt.ne)]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPt) (Nm_sq_int h)

theorem exists_outer {c lam U₀ δ : ℝ} (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) {f k fδ kδ : ℝ × ℝ → ℝ} (h : IsTail c lam U₀ f k)
    (h' : IsFlattened c lam U₀ δ f k fδ kδ) : ∃ g e l : ℝ × ℝ → ℝ, Measurable g ∧ Measurable e ∧ Measurable l ∧
      ContinuousOn g (univ ×ˢ Icc (-c) c) ∧
      (∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (outer (wall c v) (flat δ (wall c v))) (fun U => k (U, v)) (fun U => l (U, v))) ∧
      (∀ U, ∀ v ∈ Icc (-c) c, IntegrableOn (fun x => e (U, x)) (Ioo (-c) v) ∧ g (U, v) = ∫ x in Ioo (-c) v, e (U, x)) ∧
      (∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ U₁ U₂, U₁ ≤ U₂ → IntegrableOn (fun U => l (U, v)) (Ioc U₁ U₂) ∧
        e (U₂, v) - e (U₁, v) = 1 / 4 * ∫ U in Ioc U₁ U₂, (l (U, v) + U * v * g (U, v) - lam * g (U, v))) ∧
      ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 / wall c p.2) < ⊤ ∧
      ∫⁻ p in band c, ENNReal.ofReal (l p ^ 2 * (bra p.1 * wall c p.2)) < ⊤ ∧
      ∫⁻ p in band c, ENNReal.ofReal (e p ^ 2 * wall c p.2 / bra p.1) < ⊤ ∧
      ∀ U, g (U, c) = fδ (U, c) := by
  obtain ⟨g, e, l, mg, me, ml, ng, ne, nl, R⟩ := exists_fun hc hU hδ h
  have hw := measurable_wall c
  have hb := continuous_bra.measurable
  have W : Weak c lam g e l := ⟨fun Ψ t => (R Ψ t).1, fun Ψ t => (R Ψ t).2.1, fun Ψ t => (R Ψ t).2.2.1, fun Ψ t => (R Ψ t).2.2.2.2.2.1, fun Ψ t => (R Ψ t).2.2.2.2.2.2⟩
  obtain ⟨Cp, -, P⟩ := outer_pairing hc hU hδ h
  have ng' : ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 * wall c p.2 / bra p.1) < ⊤ := by
    have : ∫⁻ p in band c, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (g p ^ 2 / wall c p.2) < ⊤ := by
      rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_lt_top (by simp) ng
    refine (setLIntegral_mono' (measurableSet_band c) fun p hp => ?_).trans_lt this
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ((div_le_self (mul_nonneg (sq_nonneg _) (wall_pos hp.2).le) (one_le_bra _)).trans ?_)
    have h1 := wall_pos hp.2
    have h2 : wall c p.2 ≤ c ^ 2 / wall c p.2 := by
      rw [le_div_iff₀ h1, ← sq]; exact pow_le_pow_left₀ h1.le (wall_le hc _) 2
    calc _ ≤ g p ^ 2 * (c ^ 2 / wall c p.2) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  have nl' : ∫⁻ p in band c, ENNReal.ofReal (l p ^ 2 * wall c p.2 / bra p.1) < ⊤ := (setLIntegral_mono' (measurableSet_band c) fun p hp =>
    ENNReal.ofReal_le_ofReal (div_le_self (mul_nonneg (sq_nonneg _) (wall_pos hp.2).le) (one_le_bra _))).trans_lt nl
  have jf : ∀ {u : ℝ × ℝ → ℝ}, Measurable u → ∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 * wall c p.2 / bra p.1) < ⊤ → ∀ q, Integrable (fun p => u p * fam q p.1) (volume.restrict (band c)) := by
    intro u hu hf q
    have cf := (fam_smooth q).continuous
    have cb := continuous_bra
    have hi : Integrable fun U => fam q U ^ 2 * bra U :=
      Continuous.integrable_of_hasCompactSupport (by fun_prop) ((fam_supp q).mono fun U hU hh => hU (by simp [hh]))
    have := int_band hc hu hf cf.measurable hi (θ := fun _ => 1) measurable_const (B := 1) (by simp)
    simpa only [prd, mul_one] using this
  obtain ⟨G, E, mE, cG, iE, eG, F⟩ := rep mg me ml W (str_of hc mg ng') (str_of hc me ne) (str_of hc ml nl') (jf mg ng') (jf me ne)
  have aE : E =ᵐ[volume.restrict (band c)] e := ae_band mE me (F.mono fun v hv => hv.2.2.1)
  have aG : G =ᵐ[volume.restrict (band c)] g := ae_band cG.measurable mg (F.mono fun v hv => hv.2.2.2.1)
  obtain ⟨M, hM⟩ := flat_lipschitz c hδ
  have iN : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), Nk k v < ⊤ := ae_lt_top (measurable_Nk h.meas') (Nk_int hc h).ne
  -- the multiplier on almost every line
  have mul : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (outer (wall c v) (flat δ (wall c v))) (fun U => k (U, v)) (fun U => l (U, v)) := by
    have sp : ∀ q, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), _ := fun q =>
      slice_pair (c := c) (δ := δ) (g := k) (l := l) (fun Ψ t => ⟨(P Ψ t).2.1, (R Ψ t).2.2.1, (R Ψ t).2.2.2.2.1⟩) (fam_smooth q) (fam_supp q)
    filter_upwards [ae_all_iff.mpr sp, iN, F, ae_restrict_mem measurableSet_Ioo] with v h1 h2 h3 hv
    obtain ⟨m1, -, m3⟩ := hM (wall c v) ⟨(wall_pos hv).le, wall_le hc v⟩
    have mk : Measurable fun U => k (U, v) := h.meas'.comp (by fun_prop)
    have k2 : MemLp (fun U => (k (U, v) : ℂ)) 2 := by
      have mC : Measurable fun U => (k (U, v) : ℂ) := Complex.measurable_ofReal.comp mk
      rw [memLp_two_iff_integrable_sq_norm mC.aestronglyMeasurable]
      refine ⟨(mC.norm.pow_const 2).aestronglyMeasurable, ?_⟩
      have f2 : ∫⁻ U, ENNReal.ofReal (bra U * k (U, v) ^ 2) < ⊤ := by
        rw [← rpow_half_sq (∫⁻ U, ENNReal.ofReal (bra U * k (U, v) ^ 2))]; exact ENNReal.pow_lt_top h2
      refine (lintegral_mono fun U => ?_).trans_lt f2
      simp only [Complex.norm_real]
      rw [← ofReal_norm, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, sq_abs]
      exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) (one_le_bra U))
    refine isMul_of_pairing m3.continuous.measurable (M := M) (fun ξ => ?_) k2 h3.1 fun q => ⟨_, exists_out hδ hv m1 m3 (fam_smooth q) (fam_supp q), h1 q⟩
    unfold outer; split_ifs
    · exact m1 ξ
    · rw [norm_zero]; exact M.2
  refine ⟨G, E, l, cG.measurable, mE, ml, cG.continuousOn, mul, fun U v hv => ⟨(iE U).mono_set (Ioo_subset_Ioo_right hv.2), eG U v hv⟩, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [F] with v hv U₁ U₂ h12
    refine ⟨(hv.1.integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
    rw [hv.2.2.2.2, intervalIntegral.integral_of_le h12, ← integral_const_mul]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [hv.2.2.2.1] with U hU'
    rw [hU', rh]
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ng
    filter_upwards [aG] with p hp; rw [hp]
  · obtain ⟨C, hC⟩ := lipschitz_multiplier
    have mk := h.meas'
    have : ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (C * M ^ 2) * (Nk k v ^ 2 * ENNReal.ofReal (wall c v)) < ⊤ := by
      rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_lt_top (by simp) (Nk_sq_int h)
    refine lt_of_le_of_lt ?_ this
    rw [band_measure, lintegral_prod_symm' _ (by fun_prop)]
    refine lintegral_mono_ae ?_
    filter_upwards [mul, ae_restrict_mem measurableSet_Ioo] with v h1 hv
    obtain ⟨m1, -, m3⟩ := hM (wall c v) ⟨(wall_pos hv).le, wall_le hc v⟩
    have n := hC _ _ (fun ξ => by
      unfold outer; split_ifs
      · exact m1 ξ
      · rw [norm_zero]; exact M.2) m3 _ _ h1
    calc _ = (∫⁻ U, ENNReal.ofReal (bra U * l (U, v) ^ 2)) * ENNReal.ofReal (wall c v) := by
          rw [← lintegral_mul_const _ (by fun_prop)]
          congr 1; ext U
          rw [← ENNReal.ofReal_mul (mul_nonneg (bra_pos U).le (sq_nonneg _))]; congr 1; ring
      _ ≤ _ := by
          rw [← mul_assoc, Nk, rpow_half_sq]; exact mul_le_mul_left n _
  · refine lt_of_eq_of_lt (lintegral_congr_ae ?_) ne
    filter_upwards [aE] with p hp; rw [hp]
  · -- the trace
    have cf : Continuous fun U => fδ (U, c) := by
      rw [← continuousOn_univ]
      exact h'.1.cont.comp (by fun_prop) fun U _ => ⟨mem_univ _, by linarith, le_rfl⟩
    have cg : Continuous fun U => G (U, c) := by fun_prop
    have : (fun U => G (U, c)) =ᵐ[volume] fun U => fδ (U, c) := by
      refine ae_eq_of_integral_contDiff_smul_eq cg.locallyIntegrable cf.locallyIntegrable fun ψ c1 c2 => ?_
      have hG : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, G (U, v) * ψ U = ∫ U, f (U, v) * ((2 * Real.pi)⁻¹ * (mult (c ^ 2 - v ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re) := by
        filter_upwards [slice_pair (c := c) (δ := δ) (g := f) (l := g) (fun Ψ t => ⟨(P Ψ t).1, (R Ψ t).1, (R Ψ t).2.2.2.1⟩) c1 c2, F] with v h1 h2
        rw [← h1]
        refine integral_congr_ae ?_
        filter_upwards [h2.2.2.2.1] with U h3
        rw [h3]
      have := trace_test hc hδ h h' cG c1 c2 hG
      simpa only [smul_eq_mul, mul_comm] using this.symm
    exact fun U => congrFun (cg.ae_eq_iff_eq volume cf |>.mp this) U

end HalfStrip.FreeTail.Outer
