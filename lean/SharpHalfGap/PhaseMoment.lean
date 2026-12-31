/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 4.1: the moments of `F` and the constant
`C(r) = ∏ (1 + i r/j)² / (1 + 2 i r/j)`, with argument `2 S(r) - S(2 r)`. The moment recurrence is used
along `z = i r + n`, where the boundary term at zero is exactly `C`.
-/
import SharpHalfGap.PhaseSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace SharpHalfGap

open Filter Topology Set MeasureTheory

/-- `t^s` for `t > 0`. -/
noncomputable def qq (s : ℂ) (t : ℝ) : ℂ := Complex.exp (s * (Real.log t : ℝ))

lemma qq_ne (s : ℂ) (t : ℝ) : qq s t ≠ 0 := Complex.exp_ne_zero _

lemma qq_add_one (s : ℂ) {t : ℝ} (ht : 0 < t) : qq (s + 1) t = qq s t * t := by
  rw [qq, add_mul, Complex.exp_add, one_mul, ← Complex.ofReal_exp, Real.exp_log ht, qq]

lemma qq_nat (n : ℕ) {t : ℝ} (ht : 0 < t) : qq n t = (t : ℂ) ^ n := by
  rw [qq, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log ht]

lemma norm_qq (s : ℂ) {t : ℝ} (ht : 0 < t) : ‖qq s t‖ = t ^ s.re := by
  rw [qq, Complex.norm_exp, Real.rpow_def_of_pos ht, mul_comm (Real.log t)]; simp

lemma norm_qq_le {s : ℂ} (hs : 0 ≤ s.re) {t : ℝ} (ht : 0 < t) (h1 : t ≤ 1) : ‖qq s t‖ ≤ 1 := by
  rw [norm_qq s ht]; exact Real.rpow_le_one ht.le h1 hs

lemma qq_deriv (s : ℂ) {t : ℝ} (ht : 0 < t) : HasDerivAt (qq (s + 1)) ((s + 1) * qq s t) t := by
  have h2 := ((Real.hasDerivAt_log ht.ne').ofReal_comp.const_mul (s + 1)).cexp
  have e : (s + 1) * qq s t = Complex.exp ((s + 1) * (Real.log t : ℝ)) * ((s + 1) * ((t⁻¹ : ℝ) : ℂ)) := by
    change _ = qq (s + 1) t * _
    have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
    rw [qq_add_one s ht]; push_cast; field_simp
  rw [e]; exact h2

lemma qq_continuousOn (s : ℂ) : ContinuousOn (qq s) (Ioc 0 1) := fun t ht => by
  have h := qq_deriv (s - 1) ht.1
  rw [sub_add_cancel] at h
  exact h.continuousAt.continuousWithinAt

/-- Bounded functions, continuous on `(0, 1]`, are integrable. -/
lemma ii_of_bdd {f : ℝ → ℂ} {K : ℝ} (hf : ContinuousOn f (Ioc 0 1)) (hb : ∀ t ∈ Ioc (0 : ℝ) 1, ‖f t‖ ≤ K) :
    IntervalIntegrable f volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  exact IntegrableOn.of_bound (by simp) (hf.aestronglyMeasurable measurableSet_Ioc) K
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall hb))

/-- What the right solution satisfies for one `r`. -/
structure RightData (r K : ℝ) (C : ℂ) : Prop where
  hr : 0 ≤ r
  hK : 1 ≤ K
  hF : ∀ t : ℝ, 0 < t → t ≤ 1 → |fF r t| ≤ K
  hG : ∀ t : ℝ, 0 < t → t ≤ 1 → |gG r t| ≤ K * (1 - t)
  hF1 : ∀ t : ℝ, 0 < t → t ≤ 1 → |fF r t - 1| ≤ K * (1 - t)
  hC : ∀ t : ℝ, 0 < t → t ≤ 1 → ‖cv (fF r t) (gG r t) - C * tp r t‖ ≤ K * (t * (1 - Real.log t))

namespace RightData

variable {r K : ℝ} {C : ℂ} (h : RightData r K C)
include h

lemma F_cont : ContinuousOn (fun t => (fF r t : ℂ)) (Ioc 0 1) := fun t ht =>
  (fF_deriv' h.hr ht.1 (by linarith [ht.2])).ofReal_comp.continuousAt.continuousWithinAt

lemma G_cont : ContinuousOn (fun t => (gG r t : ℂ)) (Ioc 0 1) := fun t ht =>
  (gG_deriv h.hr ht.1 (by linarith [ht.2])).ofReal_comp.continuousAt.continuousWithinAt

lemma G_le {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : |gG r t| ≤ K :=
  (h.hG t h0 h1).trans (by nlinarith [h.hK])

lemma intF {s : ℂ} (hs : 0 ≤ s.re) : IntervalIntegrable (fun t => qq s t * fF r t) volume 0 1 :=
  ii_of_bdd (K := 1 * K) ((qq_continuousOn s).mul h.F_cont) fun t ht => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_qq_le hs ht.1 ht.2) (h.hF t ht.1 ht.2) (norm_nonneg _) zero_le_one

lemma intG {s : ℂ} (hs : 0 ≤ s.re) : IntervalIntegrable (fun t => qq s t * gG r t) volume 0 1 :=
  ii_of_bdd (K := 1 * K) ((qq_continuousOn s).mul h.G_cont) fun t ht => by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul (norm_qq_le hs ht.1 ht.2) (h.G_le ht.1 ht.2) (norm_nonneg _) zero_le_one

omit h in
lemma tendsto_of_le {f : ℝ → ℂ} {K : ℝ} {g : ℝ → ℝ} {l : Filter ℝ} (hg : Tendsto g l (𝓝 0))
    (hb : ∀ᶠ t in l, ‖f t‖ ≤ K * g t) : Tendsto f l (𝓝 0) :=
  squeeze_zero_norm' hb (by simpa using hg.const_mul K)

omit h in
lemma ev_right : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht using ⟨ht.1, ht.2.le⟩

omit h in
lemma ev_left : ∀ᶠ t : ℝ in 𝓝[<] 1, 0 < t ∧ t ≤ 1 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using ⟨ht.1, ht.2.le⟩

omit h in
lemma lim_right : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds

omit h in
lemma lim_left : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝 0) := by
  have : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
  rw [sub_self] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- `(s + 1) ∫ t^s G = r ∫ t^s F`. -/
lemma moment_G {s : ℂ} (hs : 0 ≤ s.re) :
    (s + 1) * ∫ t in (0 : ℝ)..1, qq s t * gG r t = r * ∫ t in (0 : ℝ)..1, qq s t * fF r t := by
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one' ℝ)
    (f := fun t => qq (s + 1) t * gG r t)
    (f' := fun t => (s + 1) * (qq s t * gG r t) - r * (qq s t * fF r t)) (fa := 0) (fb := 0)
    (fun t ht => by
      convert (qq_deriv s ht.1).mul (gG_deriv h.hr ht.1 (by linarith [ht.2])).ofReal_comp using 1
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      rw [qq_add_one s ht.1]; push_cast; field_simp; ring)
    (((h.intG hs).const_mul _).sub ((h.intF hs).const_mul _))
    (tendsto_of_le (K := K) lim_right (by
      filter_upwards [ev_right] with t ht
      rw [qq_add_one s ht.1, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1]
      have := norm_qq_le hs ht.1 ht.2
      have := h.G_le ht.1 ht.2
      calc _ ≤ 1 * t * K := by have := ht.1.le; gcongr
        _ = _ := by ring))
    (tendsto_of_le (K := K) lim_left (by
      filter_upwards [ev_left] with t ht
      rw [norm_mul, Complex.norm_real]
      have h2 := norm_qq_le (s := s + 1) (by simp; linarith) ht.1 ht.2
      calc _ ≤ 1 * (K * (1 - t)) := mul_le_mul h2 (h.hG t ht.1 ht.2) (abs_nonneg _) zero_le_one
        _ = _ := by ring))
  rw [intervalIntegral.integral_sub ((h.intG hs).const_mul _) ((h.intF hs).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, sub_zero, sub_eq_zero] at h1
  exact h1

/-- `(s + 2) ∫ t^(s+1) F = (s + 1) ∫ t^s F + r ∫ t^s G`. -/
lemma moment_F {s : ℂ} (hs : 0 ≤ s.re) :
    (s + 2) * ∫ t in (0 : ℝ)..1, qq (s + 1) t * fF r t =
      (s + 1) * (∫ t in (0 : ℝ)..1, qq s t * fF r t) + r * ∫ t in (0 : ℝ)..1, qq s t * gG r t := by
  have hs1 : 0 ≤ (s + 1).re := by simp; linarith
  have i1 := (h.intF hs).const_mul (s + 1)
  have i2 := (h.intG hs).const_mul (r : ℂ)
  have i3 := (h.intF hs1).const_mul (s + 2)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one' ℝ)
    (f := fun t => qq (s + 1) t * ((1 - t : ℝ) * fF r t))
    (f' := fun t => (s + 1) * (qq s t * fF r t) + r * (qq s t * gG r t) -
      (s + 2) * (qq (s + 1) t * fF r t)) (fa := 0) (fb := 0)
    (fun t ht => by
      have ht1 : (1 : ℂ) - t ≠ 0 := by exact_mod_cast (sub_pos.2 ht.2).ne'
      convert (qq_deriv s ht.1).mul ((hasDerivAt_one_sub t).ofReal_comp.mul
        (fF_deriv h.hr ht.1 ht.2).ofReal_comp) using 1
      have : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      rw [qq_add_one s ht.1]; simp only [Pi.mul_apply]; push_cast; field_simp; ring)
    ((i1.add i2).sub i3)
    (tendsto_of_le (K := K) lim_right (by
      filter_upwards [ev_right] with t ht
      rw [qq_add_one s ht.1, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ht.1,
        abs_of_nonneg (sub_nonneg.2 ht.2)]
      have h2 := norm_qq_le hs ht.1 ht.2
      have h3 := h.hF t ht.1 ht.2
      have h4 : (1 - t) * |fF r t| ≤ 1 * K := by
        gcongr
        linarith [ht.1]
      calc _ ≤ 1 * t * (1 * K) := by
            have := ht.1.le
            have := mul_nonneg (sub_nonneg.2 ht.2) (abs_nonneg (fF r t))
            gcongr
        _ = _ := by ring))
    (tendsto_of_le (K := K) lim_left (by
      filter_upwards [ev_left] with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.2 ht.2)]
      have h2 := norm_qq_le hs1 ht.1 ht.2
      have h3 := h.hF t ht.1 ht.2
      have h4 := sub_nonneg.2 ht.2
      calc _ ≤ 1 * ((1 - t) * K) := by gcongr
        _ = _ := by ring))
  rw [intervalIntegral.integral_sub (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, sub_zero, sub_eq_zero] at h1
  exact h1.symm

/-- The moment recurrence. -/
lemma moment_rec {s : ℂ} (hs : 0 ≤ s.re) :
    (s + 1) * ((s + 2) * ∫ t in (0 : ℝ)..1, qq (s + 1) t * fF r t) =
      ((s + 1) ^ 2 + r ^ 2) * ∫ t in (0 : ℝ)..1, qq s t * fF r t := by
  rw [h.moment_F hs]
  linear_combination (r : ℂ) * h.moment_G hs

omit h in
lemma ii_qq {s : ℂ} (hs : 0 ≤ s.re) : IntervalIntegrable (qq s) volume 0 1 :=
  ii_of_bdd (qq_continuousOn s) fun t ht => norm_qq_le hs ht.1 ht.2

omit h in
lemma int_qq {s : ℂ} (hs : 0 ≤ s.re) : (s + 1) * ∫ t in (0 : ℝ)..1, qq s t = 1 := by
  have iq := ii_qq hs
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one' ℝ)
    (f := qq (s + 1)) (f' := fun t => (s + 1) * qq s t) (fa := 0) (fb := 1)
    (fun t ht => qq_deriv s ht.1) (iq.const_mul _)
    (tendsto_of_le (K := 1) lim_right (by
      filter_upwards [ev_right] with t ht
      rw [qq_add_one s ht.1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
      have := norm_qq_le hs ht.1 ht.2
      have := ht.1
      gcongr))
    (by
      have h2 := ((qq_deriv s one_pos).continuousAt.tendsto).mono_left
        (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
      have h3 : qq (s + 1) 1 = 1 := by simp [qq]
      rwa [h3] at h2)
  rw [intervalIntegral.integral_const_mul, sub_zero] at h1
  exact h1

/-- Concentration at one. -/
lemma moment_limit {s : ℂ} (hs : 0 ≤ s.re) :
    ‖(s + 1) * (∫ t in (0 : ℝ)..1, qq s t * fF r t) - 1‖ ≤ ‖s + 1‖ * K / ((s.re + 1) * (s.re + 2)) := by
  have iq : IntervalIntegrable (qq s) volume 0 1 :=
    ii_of_bdd (qq_continuousOn s) fun t ht => norm_qq_le hs ht.1 ht.2
  have e1 := int_qq hs
  have e2 : (s + 1) * (∫ t in (0 : ℝ)..1, qq s t * fF r t) - 1 =
      (s + 1) * ∫ t in (0 : ℝ)..1, qq s t * ((fF r t - 1 : ℝ) : ℂ) := by
    have e3 : (s + 1) * (∫ t in (0 : ℝ)..1, qq s t * fF r t) - 1 = (s + 1) *
        (∫ t in (0 : ℝ)..1, qq s t * fF r t) - (s + 1) * ∫ t in (0 : ℝ)..1, qq s t := by rw [e1]
    rw [e3, ← mul_sub, ← intervalIntegral.integral_sub (h.intF hs) iq]
    congr 2; ext t; push_cast; ring
  have hint : ∫ t in (0 : ℝ)..1, K * (t ^ s.re - t ^ (s.re + 1)) = K / ((s.re + 1) * (s.re + 2)) := by
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)),
      integral_rpow (Or.inl (by linarith)), integral_rpow (Or.inl (by linarith))]
    rw [Real.one_rpow, Real.one_rpow, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    have h1 : s.re + 1 ≠ 0 := by linarith
    have h2 : s.re + 2 ≠ 0 := by linarith
    have h3 : s.re + 1 + 1 ≠ 0 := by linarith
    field_simp; ring
  have hb : ‖∫ t in (0 : ℝ)..1, qq s t * ((fF r t - 1 : ℝ) : ℂ)‖ ≤ K / ((s.re + 1) * (s.re + 2)) := by
    rw [← hint]
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun t ht => ?_)
      (((intervalIntegral.intervalIntegrable_rpow' (by linarith)).sub
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))).const_mul K)
    rw [norm_mul, norm_qq s ht.1, Complex.norm_real, Real.rpow_add ht.1, Real.rpow_one]
    calc _ ≤ t ^ s.re * (K * (1 - t)) :=
          mul_le_mul_of_nonneg_left (h.hF1 t ht.1 ht.2) (Real.rpow_nonneg ht.1.le _)
      _ = _ := by ring
  rw [e2, norm_mul, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)

/-- **The constant is a moment**: `C = (1 + i r) ∫ t^(i r) F`. -/
lemma C_eq : C = (r * Complex.I + 1) * ∫ t in (0 : ℝ)..1, qq (r * Complex.I) t * fF r t := by
  have hs : 0 ≤ ((r : ℂ) * Complex.I).re := by simp
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one' ℝ)
    (f := fun t => qq (r * Complex.I) t * ((1 - t : ℝ) * fF r t + Complex.I * gG r t))
    (f' := fun t => -(r * Complex.I + 1) * (qq (r * Complex.I) t * fF r t)) (fa := C) (fb := 0)
    (fun t ht => by
      have ht1 : (1 : ℂ) - t ≠ 0 := by exact_mod_cast (sub_pos.2 ht.2).ne'
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have hq := qq_deriv (r * Complex.I - 1) ht.1
      have hq2 := qq_add_one (r * Complex.I - 1) ht.1
      rw [sub_add_cancel] at hq hq2
      convert hq.mul (((hasDerivAt_one_sub t).ofReal_comp.mul
        (fF_deriv h.hr ht.1 ht.2).ofReal_comp).add
        ((gG_deriv h.hr ht.1 (by linarith [ht.2])).ofReal_comp.const_mul Complex.I)) using 1
      rw [hq2]; simp only [Pi.add_apply, Pi.mul_apply]; push_cast; field_simp
      ring_nf
      simp only [hI]
      ring)
    ((h.intF hs).const_mul _)
    (by
      have key : Tendsto (fun t => qq (r * Complex.I) t *
          ((1 - t : ℝ) * fF r t + Complex.I * gG r t) - C) (𝓝[>] 0) (𝓝 0) := by
        have hl : Tendsto (fun t : ℝ => t * (1 - Real.log t) + t) (𝓝[>] 0) (𝓝 0) := by
          have h3 := (Real.continuous_mul_log.tendsto 0).mono_left
            (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
          rw [zero_mul] at h3
          have h4 := (lim_right.sub h3).add lim_right
          rw [sub_zero, add_zero] at h4
          exact h4.congr fun t => by ring
        refine tendsto_of_le (K := K) hl ?_
        filter_upwards [ev_right] with t ht
        have e : qq (r * Complex.I) t * tp r t = 1 := by
          rw [qq, tp, ← Complex.exp_add]
          rw [show (r : ℂ) * Complex.I * (Real.log t : ℝ) + ((-(r * Real.log t) : ℝ) : ℂ) * Complex.I = 0 by
            push_cast; ring, Complex.exp_zero]
        have e2 : qq (r * Complex.I) t * ((1 - t : ℝ) * fF r t + Complex.I * gG r t) - C =
            qq (r * Complex.I) t * ((cv (fF r t) (gG r t) - C * tp r t) - t * fF r t) := by
          have e3 : cv (fF r t) (gG r t) = fF r t + Complex.I * gG r t := by
            apply Complex.ext <;> simp [cv]
          rw [e3]; push_cast; linear_combination C * e
        have h5 := norm_qq_le hs ht.1 ht.2
        have h6 : ‖(cv (fF r t) (gG r t) - C * tp r t) - t * fF r t‖ ≤
            K * (t * (1 - Real.log t)) + t * K := by
          refine (norm_sub_le _ _).trans (add_le_add (h.hC t ht.1 ht.2) ?_)
          rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht.1]
          exact mul_le_mul_of_nonneg_left (h.hF t ht.1 ht.2) ht.1.le
        rw [e2, norm_mul]
        calc _ ≤ 1 * (K * (t * (1 - Real.log t)) + t * K) :=
              mul_le_mul h5 h6 (norm_nonneg _) zero_le_one
          _ = _ := by ring
      simpa using key.add_const C)
    (tendsto_of_le (K := 2 * K) lim_left (by
      filter_upwards [ev_left] with t ht
      have h5 := norm_qq_le hs ht.1 ht.2
      have h4 := sub_nonneg.2 ht.2
      have h6 : ‖((1 - t : ℝ) : ℂ) * fF r t + Complex.I * gG r t‖ ≤ (1 - t) * K + K * (1 - t) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h4]
          exact mul_le_mul_of_nonneg_left (h.hF t ht.1 ht.2) h4
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]; exact h.hG t ht.1 ht.2
      rw [norm_mul]
      calc _ ≤ 1 * ((1 - t) * K + K * (1 - t)) := mul_le_mul h5 h6 (norm_nonneg _) zero_le_one
        _ = _ := by ring))
  rw [intervalIntegral.integral_const_mul, zero_sub] at h1
  linear_combination h1

end RightData

end SharpHalfGap
