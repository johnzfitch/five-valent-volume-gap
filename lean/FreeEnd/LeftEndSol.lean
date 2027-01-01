/-
The left end, part 15: the products are solutions at the left end in the sense of `IsLeft`: they vanish at the sides, they are `O(sinh s)`, and they
satisfy the integral equation.
-/
import FreeEnd.LeftEndSpan
import FreeEnd.LeftEndCalc
import FreeEnd.PartsDefs

namespace FreeEnd.LeftEnd

open Polynomial Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

theorem ww_le (cl : Bool) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi) : √(ww cl (s, t)) ≤ Real.sinh s ∧ √(ww cl (s, t)) ≤ t := by
  have s0 := Real.sinh_nonneg_iff.2 hs
  have t0 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2
  have hX := Real.one_le_cosh s
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have h3 := Real.sin_sq_add_cos_sq t
  have h4 := Real.cosh_sq s
  have h5 : Real.sin t ^ 2 ≤ t ^ 2 := by have := Real.sin_le ht.1; gcongr
  have h6 := Real.one_sub_sq_div_two_le_cos (x := t)
  cases cl
  · simp only [ww, Bool.false_eq_true, ite_false]
    constructor
    · refine Real.sqrt_le_iff.2 ⟨s0, div_le_of_le_mul₀ (by linarith) (by positivity) ?_⟩
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 hX), mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 h2), mul_nonneg (mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 h2)) (sub_nonneg.2 hX), sq_nonneg (Real.sinh s)]
    · refine Real.sqrt_le_iff.2 ⟨ht.1, (div_le_of_le_mul₀ (by linarith) (by linarith : 0 ≤ 1 - Real.cos t) ?_).trans (by nlinarith [sq_nonneg t])⟩
      nlinarith [mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 h2), sq_nonneg (1 - Real.cos t)]
  · simp only [ww, ite_true]
    have e : (Real.cosh s - Real.cos t) * (Real.cosh s + Real.cos t) = Real.sinh s ^ 2 + Real.sin t ^ 2 := by nlinarith
    rw [e]
    constructor
    · exact Real.sqrt_le_iff.2 ⟨s0, div_le_of_le_mul₀ (by positivity) (by positivity) (by nlinarith [sq_nonneg (Real.sinh s * Real.sinh s)])⟩
    · exact Real.sqrt_le_iff.2 ⟨ht.1, (div_le_of_le_mul₀ (by positivity) (by positivity : 0 ≤ Real.sin t ^ 2) (by nlinarith [sq_nonneg (Real.sin t * Real.sin t)])).trans h5⟩

theorem tXY_le {s t : ℝ} : tX (s, t) ∈ Icc (-1) 1 ∧ tY (s, t) ∈ Icc (-1) 1 := by
  have hX := Real.one_le_cosh s
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  have a := mul_nonneg (sub_nonneg.2 hX) (by linarith : 0 ≤ 1 + Real.cos t)
  have b := mul_nonneg (by linarith : 0 ≤ Real.cosh s + 1) (sub_nonneg.2 h2)
  have c := mul_nonneg (sub_nonneg.2 hX) (sub_nonneg.2 h2)
  have d := mul_nonneg (by linarith : 0 ≤ Real.cosh s + 1) (by linarith : 0 ≤ 1 + Real.cos t)
  constructor
  · refine abs_le.1 ?_
    rw [tX, abs_div, abs_of_nonneg (by simp only; linarith : 0 ≤ Real.cosh (s, t).1 - Real.cos (s, t).2)]
    exact div_le_one_of_le₀ (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩) (by simp only; linarith)
  · refine abs_le.1 ?_
    rw [tY, abs_div, abs_of_nonneg (by simp only; linarith : 0 ≤ Real.cosh (s, t).1 + Real.cos (s, t).2)]
    exact div_le_one_of_le₀ (abs_le.2 ⟨by simp only; linarith, by simp only; linarith⟩) (by simp only; linarith)

/-- The bounds at the sides. -/
theorem zz_bound (cl : Bool) (j : ℕ) (p q : ℝ[X]) : ∃ C, 0 ≤ C ∧ ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi →
    |zz' cl j p q (s, t)| ≤ C * Real.sinh s ∧ |zz' cl j p q (s, t)| ≤ C * t := by
  obtain ⟨A, hA⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) p.continuous.continuousOn
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 1) q.continuous.continuousOn
  refine ⟨Real.pi ^ (2 * j) * |A| * |B|, by positivity, fun s t hs ht => ?_⟩
  obtain ⟨h1, h2⟩ := ww_le cl hs ht
  obtain ⟨h3, h4⟩ := tXY_le (s := s) (t := t)
  have h0 := Real.sqrt_nonneg (ww cl (s, t))
  have key : |zz' cl j p q (s, t)| ≤ Real.pi ^ (2 * j) * |A| * |B| * √(ww cl (s, t)) := by
    rw [zz', abs_mul, abs_mul, abs_of_nonneg (by positivity), pow_succ]
    have k1 : √(ww cl (s, t)) ^ (2 * j) ≤ Real.pi ^ (2 * j) := pow_le_pow_left₀ h0 (h2.trans ht.2) _
    have k2 := (hA _ h3).trans (le_abs_self A)
    have k3 := (hB _ h4).trans (le_abs_self B)
    rw [Real.norm_eq_abs] at k2 k3
    calc _ ≤ Real.pi ^ (2 * j) * √(ww cl (s, t)) * |A| * |B| := by gcongr
      _ = _ := by ring
  exact ⟨key.trans (by gcongr), key.trans (by gcongr)⟩

theorem zz_cont (cl : Bool) (j : ℕ) (p q : ℝ[X]) : ContinuousOn (zz' cl j p q) closedStrip := by
  obtain ⟨C, hC, h⟩ := zz_bound cl j p q
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  rcases eq_or_lt_of_le (show 0 ≤ s from hs) with h0 | h0
  · subst h0
    have e : zz' cl j p q (0, t) = 0 := by have := (h 0 t le_rfl ht).1; rw [Real.sinh_zero, mul_zero] at this; exact abs_nonpos_iff.1 this
    rw [ContinuousWithinAt, e]
    have c : Tendsto (fun r : ℝ × ℝ => C * Real.sinh r.1) (𝓝[closedStrip] (0, t)) (𝓝 0) := by
      have : Continuous fun r : ℝ × ℝ => C * Real.sinh r.1 := by fun_prop
      have := (this.tendsto (0, t)).mono_left (nhdsWithin_le_nhds (s := closedStrip))
      simpa using this
    exact squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun r hr => (h r.1 r.2 hr.1 hr.2).1) c
  · have := (zz_smooth cl j p q).continuousOn (s, t) ⟨h0, ht⟩
    refine this.mono_of_mem_nhdsWithin ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_fst).mem_nhds (show (0 : ℝ) < s from h0))] with r h1 h2
    exact ⟨h2, h1.2⟩

theorem sin_rpow_int : IntegrableOn (fun t => Real.sin t ^ (-(1 / 2) : ℝ)) (Ioc 0 Real.pi) := by
  have hp := Real.pi_pos
  have h1 : IntervalIntegrable (fun t : ℝ => t ^ (-(1 / 2) : ℝ)) volume 0 Real.pi := intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h2 : IntervalIntegrable (fun t : ℝ => (Real.pi - t) ^ (-(1 / 2) : ℝ)) volume 0 Real.pi := by
    have := (h1.comp_sub_left Real.pi).symm; simpa using this
  have h3 := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hp.le).1 (h1.add h2)).const_mul ((2 / Real.pi) ^ (-(1 / 2) : ℝ))
  rw [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine h3.mono' (Real.measurable_sin.pow_const _).aestronglyMeasurable ((ae_restrict_mem measurableSet_Ioo).mono fun t ht => ?_)
  have ht' : 0 < Real.pi - t := by linarith [ht.2]
  have hc : 0 < 2 / Real.pi := by positivity
  have hn := Real.sin_pos_of_mem_Ioo ht
  have a1 : 0 ≤ t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht.1.le _
  have a2 : 0 ≤ (Real.pi - t) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg ht'.le _
  have a3 : 0 ≤ (2 / Real.pi) ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hc.le _
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hn.le _)]
  rcases le_total t (Real.pi / 2) with h | h
  · have k := Real.rpow_le_rpow_of_nonpos (mul_pos hc ht.1) (Real.mul_le_sin ht.1.le h) (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    rw [Real.mul_rpow hc.le ht.1.le] at k
    nlinarith [mul_nonneg a3 a2]
  · have k0 := Real.mul_le_sin ht'.le (by linarith)
    rw [Real.sin_pi_sub] at k0
    have k := Real.rpow_le_rpow_of_nonpos (mul_pos hc ht') k0 (by norm_num : (-(1 / 2) : ℝ) ≤ 0)
    rw [Real.mul_rpow hc.le ht'.le] at k
    nlinarith [mul_nonneg a3 a1]

/-- `u³ v / (u² + v²)² ` bounds with the exponent `-1/2`. -/
theorem uv_bound {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : u * v / (u ^ 2 + v ^ 2) ^ 2 * u ≤ u ^ (-(1 / 2) : ℝ) * v ^ (-(1 / 2) : ℝ) := by
  have e : ∀ x : ℝ, 0 < x → x ^ (-(1 / 2) : ℝ) = 1 / √x := fun x hx => by rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow, one_div]
  rw [e u hu, e v hv]
  have ha := Real.sqrt_pos.2 hu
  have hb := Real.sqrt_pos.2 hv
  have ea : u = √u ^ 2 := (Real.sq_sqrt hu.le).symm
  have eb : v = √v ^ 2 := (Real.sq_sqrt hv.le).symm
  generalize √u = a at *
  generalize √v = b at *
  subst ea; subst eb
  rw [div_mul_eq_mul_div, div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  have hx : 0 ≤ a ^ 8 := by positivity
  have hy : 0 ≤ b ^ 8 := by positivity
  have hz : 0 ≤ a ^ 4 * b ^ 4 := by positivity
  rcases le_total b a with h | h
  · have : a ^ 5 * b ^ 3 ≤ a ^ 5 * a ^ 3 := by gcongr
    nlinarith
  · have : a ^ 5 * b ^ 3 ≤ b ^ 5 * b ^ 3 := by gcongr
    nlinarith

theorem cc_bound (m n : ℝ) {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om) : |cc m n (s, t)| ≤
    (|m ^ 2 - 1 / 4| + |n ^ 2 - 1 / 4|) * (Real.cosh s + 1) ^ 2 * (Real.sinh s * Real.sin t / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : 0 < Real.cosh s - Real.cos t := by linarith
  have a2 : 0 < Real.cosh s + Real.cos t := by linarith
  have e : Real.sinh s ^ 2 + Real.sin t ^ 2 = (Real.cosh s - Real.cos t) * (Real.cosh s + Real.cos t) := by rw [Real.sinh_sq, Real.sin_sq]; ring
  have k1 : 1 / (Real.cosh s - Real.cos t) ^ 2 ≤ (Real.cosh s + 1) ^ 2 / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2 := by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity), mul_pow, one_mul, mul_comm]; gcongr
  have k2 : 1 / (Real.cosh s + Real.cos t) ^ 2 ≤ (Real.cosh s + 1) ^ 2 / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2 := by
    rw [e, div_le_div_iff₀ (by positivity) (by positivity), mul_pow, one_mul]; gcongr; linarith
  rw [cc]
  simp only
  rw [abs_mul, abs_of_pos (mul_pos h1 h2)]
  have k3 : |(m ^ 2 - 1 / 4) / (Real.cosh s - Real.cos t) ^ 2 - (n ^ 2 - 1 / 4) / (Real.cosh s + Real.cos t) ^ 2| ≤
      (|m ^ 2 - 1 / 4| + |n ^ 2 - 1 / 4|) * ((Real.cosh s + 1) ^ 2 / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_div, abs_div, abs_of_pos (by positivity : 0 < (Real.cosh s - Real.cos t) ^ 2), abs_of_pos (by positivity : 0 < (Real.cosh s + Real.cos t) ^ 2),
      ← mul_one_div, ← mul_one_div |n ^ 2 - 1 / 4|, add_mul]
    gcongr
  refine (mul_le_mul_of_nonneg_left k3 (by positivity)).trans (le_of_eq (by ring))

theorem cc_cont (m n : ℝ) : ContinuousOn (cc m n) (Ioi 0 ×ˢ Icc 0 Real.pi) := by
  unfold cc
  have hX : ∀ p : ℝ × ℝ, p ∈ (Ioi 0 ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) → 1 < Real.cosh p.1 := fun p hp => Real.one_lt_cosh.2 (ne_of_gt hp.1)
  refine ContinuousOn.mul (by fun_prop) (ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_))
  · have := hX p hp; have := Real.cos_le_one p.2
    exact pow_ne_zero _ (by linarith)
  · have := hX p hp; have := Real.neg_one_le_cos p.2
    exact pow_ne_zero _ (by linarith)

/-- The product of the potential and a function that is `O(sinh s)` is integrable. -/
theorem cc_int (m n : ℝ) {P : ℝ × ℝ → ℝ} (hP : ContinuousOn P (Ioi 0 ×ˢ Icc 0 Real.pi)) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → |P (s, t)| ≤ C * Real.sinh s) (S : ℝ) : IntegrableOn (fun p => cc m n p * P p) (box S Real.pi) := by
  have hsub : box S Real.pi ⊆ Ioi 0 ×ˢ Icc 0 Real.pi := prod_mono Ioc_subset_Ioi_self Ioc_subset_Icc_self
  set M := (|m ^ 2 - 1 / 4| + |n ^ 2 - 1 / 4|) * (Real.cosh S + 1) ^ 2 * C with hM
  have i1 : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2) : ℝ)) (Ioc 0 S) := by
    rcases le_total 0 S with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
    · rw [Ioc_eq_empty_of_le h]; exact integrableOn_empty
  have i2 : Integrable (fun p : ℝ × ℝ => M * (p.1 ^ (-(1 / 2) : ℝ) * Real.sin p.2 ^ (-(1 / 2) : ℝ))) (volume.restrict (box S Real.pi)) := by
    rw [restrict_box_eq]; exact (i1.mul_prod sin_rpow_int).const_mul M
  refine i2.mono' ((((cc_cont m n).mul hP).mono hsub).aestronglyMeasurable (measurableSet_box _ _)) ?_
  have hnull : ∀ᵐ p : ℝ × ℝ ∂volume.restrict (box S Real.pi), p.2 ≠ Real.pi := by
    rw [restrict_box_eq]
    exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_of_ae (Measure.ae_ne volume Real.pi))
  filter_upwards [ae_restrict_mem (measurableSet_box S Real.pi), hnull] with p hp hp2
  obtain ⟨s, t⟩ := p
  have hO : ((s, t) : ℝ × ℝ) ∈ Om := ⟨hp.1.1, hp.2.1, lt_of_le_of_ne hp.2.2 hp2⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts hO
  have hs : 0 < s := hp.1.1
  rw [Real.norm_eq_abs, abs_mul]
  have k1 := cc_bound m n hO
  have k2 := h s t hs.le ⟨hp.2.1.le, hp.2.2⟩
  have k3 := uv_bound h1 h2
  have k4 : Real.sinh s ^ (-(1 / 2) : ℝ) ≤ s ^ (-(1 / 2) : ℝ) := Real.rpow_le_rpow_of_nonpos hs (Real.self_le_sinh_iff.2 hs.le) (by norm_num)
  have k5 : 0 ≤ Real.sin t ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg h2.le _
  have k6 : Real.cosh s ≤ Real.cosh S := Real.cosh_le_cosh.2 (by rw [abs_of_pos hs, abs_of_pos (hs.trans_le hp.1.2)]; exact hp.1.2)
  have k7 : 0 ≤ Real.sinh s * Real.sin t / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2 := by positivity
  calc _ ≤ ((|m ^ 2 - 1 / 4| + |n ^ 2 - 1 / 4|) * (Real.cosh s + 1) ^ 2 * (Real.sinh s * Real.sin t / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2)) * (C * Real.sinh s) := by gcongr
    _ = (|m ^ 2 - 1 / 4| + |n ^ 2 - 1 / 4|) * (Real.cosh s + 1) ^ 2 * C * (Real.sinh s * Real.sin t / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2 * Real.sinh s) := by ring
    _ ≤ M * (s ^ (-(1 / 2) : ℝ) * Real.sin t ^ (-(1 / 2) : ℝ)) := by
      have k8 := k3.trans (mul_le_mul_of_nonneg_right k4 k5)
      rw [hM]
      have : 0 ≤ Real.sinh s * Real.sin t / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2 * Real.sinh s := by positivity
      gcongr

/-- The double primitive is continuous in the upper limit. -/
theorem dprim_cont_t {k : ℝ × ℝ → ℝ} {s T : ℝ} (hT : 0 ≤ T) (hk : IntegrableOn k (box s T)) : ContinuousOn (fun x => dprim k (s, x)) (Icc 0 T) := by
  rw [IntegrableOn, restrict_box_eq] at hk
  have h1 := hk.integral_prod_right
  have h2 := intervalIntegral.continuousOn_primitive_interval (μ := volume) (f := fun t => ∫ a in Ioc 0 s, k (a, t)) (a := 0) (b := T)
    (by rw [uIcc_of_le hT, integrableOn_Icc_iff_integrableOn_Ioc]; exact h1)
  rw [uIcc_of_le hT] at h2
  refine h2.congr fun x hx => ?_
  have h3 : Integrable k ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 x))) :=
    hk.mono_measure (Measure.prod_mono le_rfl (Measure.restrict_mono (Ioc_subset_Ioc_right hx.2) le_rfl))
  simp only [dprim]
  rw [restrict_box_eq, integral_prod_symm _ h3, intervalIntegral.integral_of_le hx.1]

end FreeEnd.LeftEnd
