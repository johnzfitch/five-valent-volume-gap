/-
The mass at the right end, part 2: on a bounded part of the strip a function with zero values at `s = 0` and at `t = 0` is controlled by its
image `ℒ' F`, by the double primitive and Gronwall's inequality.
-/
import FreeEnd.RightMassOp

namespace FreeEnd.RightMass

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

theorem sq_setIntegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ] {f : α → ℝ} (hf : Integrable f μ)
    (hf2 : Integrable (fun x => f x ^ 2) μ) : (∫ x, f x ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  set v := μ.real univ with hv
  set I := ∫ x, f x ∂μ with hI
  have hv0 : 0 ≤ v := measureReal_nonneg
  rcases hv0.eq_or_lt with h | h
  · have h0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero]
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).1 h.symm
    have : I = 0 := by rw [hI, h0, integral_zero_measure]
    rw [this, ← h]; simp
  have h1 : 0 ≤ ∫ x, (v * f x - I) ^ 2 ∂μ := integral_nonneg fun x => sq_nonneg _
  have h2 : ∫ x, (v * f x - I) ^ 2 ∂μ = v ^ 2 * ∫ x, f x ^ 2 ∂μ - 2 * v * I * I + v * I ^ 2 := by
    have e : ∀ x, (v * f x - I) ^ 2 = v ^ 2 * f x ^ 2 - 2 * v * I * f x + I ^ 2 := fun x => by ring
    have i1 : Integrable (fun x => v ^ 2 * f x ^ 2) μ := hf2.const_mul _
    have i2 : Integrable (fun x => 2 * v * I * f x) μ := hf.const_mul _
    have i3 : Integrable (fun x => v ^ 2 * f x ^ 2 - 2 * v * I * f x) μ := i1.sub i2
    simp_rw [e]
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul, integral_const_mul, integral_const, smul_eq_mul]
  rw [h2] at h1
  have h3 : 0 ≤ v * (v * ∫ x, f x ^ 2 ∂μ - I ^ 2) := by nlinarith
  linarith [nonneg_of_mul_nonneg_right h3 h]

theorem setIntegral_box {f : ℝ × ℝ → ℝ} (hf : Continuous f) {s : ℝ} (hs : 0 ≤ s) :
    ∫ p in box s Real.pi, f p = ∫ x in (0 : ℝ)..s, ∫ t in (0 : ℝ)..Real.pi, f (x, t) := by
  have hi : IntegrableOn f (box s Real.pi) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  unfold box at hi ⊢
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, intervalIntegral.integral_of_le hs]
  simp_rw [intervalIntegral.integral_of_le Real.pi_pos.le]

/-- The estimate on `s ≤ S`. -/
theorem local_bound (lam c : ℝ) {S : ℝ} (hS : 0 < S) : ∃ C : ℝ, 0 ≤ C ∧ ∀ F : ℝ × ℝ → ℝ, ContDiff ℝ 2 F →
    (∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) → (∀ s, 0 ≤ s → F (s, 0) = 0) → IntegrableOn (fun p => lop lam c F p ^ 2) strip →
      ∫ p in box S Real.pi, F p ^ 2 ≤ C * ∫ p in strip, lop lam c F p ^ 2 := by
  have hpi := Real.pi_pos
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (s := Icc 0 S ×ˢ Icc 0 Real.pi) (continuous_W lam c).continuousOn
  set M := max M₀ 1 with hMd
  have hM1 : 1 ≤ M := le_max_right _ _
  set A := S * Real.pi / 2 with hA
  have hA0 : 0 < A := by positivity
  set K := Real.pi * A * M ^ 2 with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Real.pi * A / K * (Real.exp (K * S) - 1), mul_nonneg (by positivity) (by linarith [Real.add_one_le_exp (K * S), mul_pos hK0 hS]),
    fun F hF h1 h2 hi => ?_⟩
  set N := ∫ p in strip, lop lam c F p ^ 2 with hN
  have hN0 : 0 ≤ N := integral_nonneg fun p => sq_nonneg _
  have hFc := hF.continuous
  have hLc := continuous_lop lam c hF
  have hWc := continuous_W lam c
  have hint : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ s t, IntegrableOn f (box s t) := fun hf s t =>
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  -- the pointwise estimate
  have hpt : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 Real.pi, F (s, t) ^ 2 ≤ A * (N + M ^ 2 * ∫ p in box s Real.pi, F p ^ 2) := by
    intro s hs t ht
    have hsub : box s t ⊆ box s Real.pi := prod_mono le_rfl (Ioc_subset_Ioc_right ht.2)
    have e1 : 2 * F (s, t) = ∫ p in box s t, (lop lam c F p - W lam c p * F p) := by
      rw [dprim_mixed hF hs.1 ht.1 (fun x hx => h1 x ⟨hx.1, hx.2.trans ht.2⟩) (h2 s hs.1), ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [lop]; ring
    have hc1 : Continuous fun p => lop lam c F p - W lam c p * F p := hLc.sub (hWc.mul hFc)
    have e2 := sq_setIntegral_le (hint hc1 s t) (hint (hc1.pow 2) s t)
    have e3 : (volume.restrict (box s t)).real univ = s * t := by
      rw [measureReal_restrict_apply_univ, box, Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le hs.1,
        Real.volume_real_Ioc_of_le ht.1, sub_zero, sub_zero]
    have e4 : ∫ p in box s t, (lop lam c F p - W lam c p * F p) ^ 2 ≤ 2 * (∫ p in box s t, lop lam c F p ^ 2) +
        2 * M ^ 2 * ∫ p in box s t, F p ^ 2 := by
      have i1 : IntegrableOn (fun p => 2 * lop lam c F p ^ 2) (box s t) := hint (by fun_prop) s t
      have i2 : IntegrableOn (fun p => 2 * M ^ 2 * F p ^ 2) (box s t) := hint (by fun_prop) s t
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
      refine setIntegral_mono_on (hint (hc1.pow 2) s t) (i1.add i2) (measurableSet_box _ _) fun p hp => ?_
      have b1 : |W lam c p| ≤ M := (hM₀ p ⟨⟨hp.1.1.le, hp.1.2.trans hs.2⟩, hp.2.1.le, hp.2.2.trans ht.2⟩).trans (le_max_left _ _)
      have b2 : W lam c p ^ 2 ≤ M ^ 2 := by rw [← sq_abs]; gcongr
      have b3 := mul_le_mul_of_nonneg_right b2 (sq_nonneg (F p))
      change _ ≤ 2 * lop lam c F p ^ 2 + 2 * M ^ 2 * F p ^ 2
      nlinarith [sq_nonneg (lop lam c F p + W lam c p * F p)]
    have e5 : ∫ p in box s t, lop lam c F p ^ 2 ≤ N := by
      refine (setIntegral_mono_set (hint (hLc.pow 2) s Real.pi) (.of_forall fun p => sq_nonneg _) hsub.eventuallyLE).trans ?_
      have hr := restrict_box_le s
      exact integral_mono_measure hr (.of_forall fun p => sq_nonneg _) hi
    have e6 : ∫ p in box s t, F p ^ 2 ≤ ∫ p in box s Real.pi, F p ^ 2 :=
      setIntegral_mono_set (hint (hFc.pow 2) s Real.pi) (.of_forall fun p => sq_nonneg _) hsub.eventuallyLE
    rw [← e1, e3] at e2
    have e7 : 0 ≤ ∫ p in box s Real.pi, F p ^ 2 := integral_nonneg fun p => sq_nonneg _
    have e8 : s * t ≤ S * Real.pi := mul_le_mul hs.2 ht.2 ht.1 hS.le
    have e9 : ∫ p in box s t, (lop lam c F p - W lam c p * F p) ^ 2 ≤ 2 * (N + M ^ 2 * ∫ p in box s Real.pi, F p ^ 2) := by
      have := mul_le_mul_of_nonneg_left e6 (by positivity : 0 ≤ 2 * M ^ 2)
      linarith
    have e10 := e2.trans (mul_le_mul e8 e9 (integral_nonneg fun p => sq_nonneg _) (by positivity))
    rw [hA]; nlinarith
  -- Gronwall
  have hsq : Continuous fun p : ℝ × ℝ => F p ^ 2 := hFc.pow 2
  set h : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..Real.pi, F (x, t) ^ 2 with hh
  have hhc : Continuous h := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun x t => F (x, t) ^ 2) hsq 0 Real.pi
  have hbox : ∀ s, 0 ≤ s → ∫ p in box s Real.pi, F p ^ 2 = ∫ x in (0 : ℝ)..s, h x := fun s hs => setIntegral_box hsq hs
  have hd : ∀ s, HasDerivAt (fun s => ∫ x in (0 : ℝ)..s, h x) (h s) s := fun s => hhc.integral_hasStrictDerivAt 0 s |>.hasDerivAt
  have hh0 : ∀ x, 0 ≤ h x := fun x => intervalIntegral.integral_nonneg hpi.le fun t _ => sq_nonneg _
  have hE0 : ∀ s, 0 ≤ s → 0 ≤ ∫ x in (0 : ℝ)..s, h x := fun s hs => intervalIntegral.integral_nonneg hs fun x _ => hh0 x
  have hh1 : ∀ s ∈ Ico 0 S, h s ≤ K * (∫ x in (0 : ℝ)..s, h x) + Real.pi * A * N := fun s hs => by
    have i1 : IntervalIntegrable (fun t => F (s, t) ^ 2) volume 0 Real.pi := (by fun_prop : Continuous fun t => F (s, t) ^ 2).intervalIntegrable _ _
    have := intervalIntegral.integral_mono_on hpi.le i1 intervalIntegrable_const fun t ht => hpt s ⟨hs.1, hs.2.le⟩ t ht
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, hbox s hs.1] at this
    refine this.trans (le_of_eq ?_)
    rw [hK]; ring
  have hg := norm_le_gronwallBound_of_norm_deriv_right_le (f := fun s => ∫ x in (0 : ℝ)..s, h x) (f' := h) (δ := 0) (K := K) (ε := Real.pi * A * N)
    (a := 0) (b := S) (fun s _ => (hd s).continuousAt.continuousWithinAt) (fun s _ => (hd s).hasDerivWithinAt) (by simp)
    (fun s hs => by rw [Real.norm_of_nonneg (hh0 s), Real.norm_of_nonneg (hE0 s hs.1)]; exact hh1 s hs) S ⟨hS.le, le_rfl⟩
  rw [Real.norm_of_nonneg (hE0 S hS.le), ← hbox S hS.le, gronwallBound_of_K_ne_0 hK0.ne'] at hg
  refine hg.trans (le_of_eq ?_)
  simp only [sub_zero, zero_mul, zero_add]
  ring

end FreeEnd.RightMass
