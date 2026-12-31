/-
"The Sharp Five-Valent Gap at Common Spin One Half", Section 4.4, the conclusion: the phase of the left
end for `d = 2` is `2 S(r) - S(2r) + 2 S(r)`.
-/
import SharpHalfGap.PhaseLegendre

namespace SharpHalfGap

open Finset Filter Topology MeasureTheory RightData

/-- The difference of `F` and its leading term at zero, over `t`. -/
noncomputable def phi (r : ℝ) (C : ℂ) (t : ℝ) : ℝ := (fF r t - (C * tp r t).re) / t

variable {r K : ℝ} {C : ℂ}

lemma tp_eq_qq (r t : ℝ) : tp r t = qq (-(r * Complex.I)) t := by
  rw [tp, qq]; congr 1; push_cast; ring

lemma one_sub_log_le {t : ℝ} (h0 : 0 < t) : 1 - Real.log t ≤ 4 * t ^ (-(1 / 4) : ℝ) := by
  have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h0 (-(1 / 4)))
  rw [Real.log_rpow h0] at h1
  linarith

lemma phi_le (h : RightData r K C) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    |phi r C t| ≤ 4 * K * t ^ (-(1 / 4) : ℝ) := by
  have h2 := (abs_le_cv _ _).1.trans (show ‖cv (fF r t - (C * tp r t).re) (gG r t - (C * tp r t).im)‖ ≤
    K * (t * (1 - Real.log t)) by
      rw [← cv_sub]; exact h.hC t h0 h1)
  have hK := h.hK
  rw [phi, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have h3 := one_sub_log_le h0
  calc _ ≤ K * (t * (1 - Real.log t)) := h2
    _ ≤ K * (t * (4 * t ^ (-(1 / 4) : ℝ))) := by gcongr
    _ = _ := by ring

lemma phi_cont (h : RightData r K C) : ContinuousOn (phi r C) (Set.Ioc 0 1) := by
  refine ContinuousOn.div ?_ continuousOn_id fun t ht => ht.1.ne'
  refine ContinuousOn.sub (fun t ht =>
    (fF_deriv' h.hr ht.1 (by linarith [ht.2])).continuousAt.continuousWithinAt) ?_
  refine Complex.continuous_re.comp_continuousOn (continuousOn_const.mul ?_)
  exact (qq_continuousOn _).congr fun t _ => tp_eq_qq r t

/-- Functions bounded by a multiple of `t^(-1/4)`. -/
lemma phi_mul_int (h : RightData r K C) {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable (fun t => g t * phi r C t) volume 0 1 := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  have hi : IntervalIntegrable (fun t : ℝ => M * (4 * K * t ^ (-(1 / 4) : ℝ))) volume 0 1 :=
    ((intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _).const_mul _
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hi ⊢
  refine Integrable.mono' hi ((hg.continuousOn.mul (phi_cont h)).aestronglyMeasurable measurableSet_Ioc)
    ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun t ht => ?_))
  rw [norm_mul]
  exact mul_le_mul (hM t ⟨ht.1.le, ht.2⟩) (phi_le h ht.1 ht.2) (norm_nonneg _)
    ((norm_nonneg _).trans (hM t ⟨ht.1.le, ht.2⟩))

/-- `∫ L_n φ → 0`. -/
lemma int_lL_phi (h : RightData r K C) :
    Tendsto (fun n => ∫ t in (0 : ℝ)..1, lL n t * phi r C t) atTop (𝓝 0) := by
  have hb : ∀ n : ℕ, ‖∫ t in (0 : ℝ)..1, lL n t * phi r C t‖ ≤
      (1 + 32 * K ^ 2) * (1 / √(2 * n + 1)) := fun n => by
    set s := √(2 * (n : ℝ) + 1) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
    have hs2 : s ^ 2 = 2 * n + 1 := Real.sq_sqrt (by positivity)
    have i1 : IntervalIntegrable (fun t => s * lL n t ^ 2) volume 0 1 :=
      (continuous_const.mul ((lL_continuous n).pow 2)).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun t : ℝ => 16 * K ^ 2 / s * t ^ (-(1 / 2) : ℝ)) volume 0 1 :=
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num)).const_mul _
    have h1 := intervalIntegral.norm_integral_le_of_norm_le (f := fun t => lL n t * phi r C t)
      (μ := volume) (g := fun t => s * lL n t ^ 2 + 16 * K ^ 2 / s * t ^ (-(1 / 2) : ℝ)) zero_le_one
      (Eventually.of_forall fun t ht => by
        have h2 := phi_le h ht.1 ht.2
        have h3 : (t ^ (-(1 / 4) : ℝ)) ^ 2 = t ^ (-(1 / 2) : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht.1.le]; norm_num
        have h4 : phi r C t ^ 2 ≤ 16 * K ^ 2 * t ^ (-(1 / 2) : ℝ) := by
          have := pow_le_pow_left₀ (abs_nonneg _) h2 2
          rw [sq_abs, mul_pow, h3] at this
          linarith
        have h5 : s * lL n t ^ 2 + 1 / s * phi r C t ^ 2 - 2 * |lL n t * phi r C t| =
            1 / s * (s * |lL n t| - |phi r C t|) ^ 2 := by
          rw [abs_mul, ← sq_abs (lL n t), ← sq_abs (phi r C t)]; field_simp; ring
        have h6 : 0 ≤ 1 / s * (s * |lL n t| - |phi r C t|) ^ 2 := by positivity
        have h7 : 1 / s * phi r C t ^ 2 ≤ 1 / s * (16 * K ^ 2 * t ^ (-(1 / 2) : ℝ)) := by gcongr
        have e : 1 / s * (16 * K ^ 2 * t ^ (-(1 / 2) : ℝ)) = 16 * K ^ 2 / s * t ^ (-(1 / 2) : ℝ) := by ring
        rw [Real.norm_eq_abs]
        have := abs_nonneg (lL n t * phi r C t)
        linarith) (i1.add i2)
    rw [intervalIntegral.integral_add i1 i2, intervalIntegral.integral_const_mul, int_lL_sq,
      intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))] at h1
    refine h1.trans (le_of_eq ?_)
    rw [← hs2]
    norm_num
    field_simp
    ring
  refine squeeze_zero_norm hb ?_
  have h1 : Tendsto (fun n : ℕ => √(2 * (n : ℝ) + 1)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right _ _
      (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos))
  have h2 := (h1.inv_tendsto_atTop).const_mul (1 + 32 * K ^ 2)
  rw [mul_zero] at h2
  exact h2.congr fun n => by rw [one_div]; rfl

/-- `r ∫ φ = Im C`. -/
lemma int_phi (h : RightData r K C) : r * ∫ t in (0 : ℝ)..1, phi r C t = C.im := by
  have hi := phi_mul_int h (g := fun _ => 1) continuous_const
  simp only [one_mul] at hi
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (zero_lt_one' ℝ)
    (f := fun t => gG r t - (C * tp r t).im) (f' := fun t => -r * phi r C t) (fa := 0) (fb := 0 - C.im)
    (fun t ht => by
      have hq := qq_deriv (-(r * Complex.I) - 1) ht.1
      have hq2 := qq_add_one (-(r * Complex.I) - 1) ht.1
      rw [sub_add_cancel] at hq hq2
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have h2 : HasDerivAt (fun t => C * tp r t) (-(r * Complex.I) * (C * tp r t) / t) t := by
        have h3 := hq.const_mul C
        have e : (fun t => C * tp r t) = fun t => C * qq (-(r * Complex.I)) t := by
          funext t; rw [tp_eq_qq]
        rw [e]
        convert h3 using 1
        rw [tp_eq_qq, hq2]; field_simp
      have h4 : HasDerivAt (fun t => (C * tp r t).im) ((-(r * Complex.I) * (C * tp r t) / t).im) t := by
        have := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h2)
        exact this
      convert (gG_deriv h.hr ht.1 (by linarith [ht.2])).sub h4 using 1
      have e : -(r * Complex.I) * (C * tp r t) / t = ((-(r / t) : ℝ) : ℂ) * (Complex.I * (C * tp r t)) := by
        push_cast; field_simp
      rw [e, Complex.im_ofReal_mul, Complex.I_mul_im, phi]
      ring)
    (hi.const_mul _)
    (by
      have hl : Tendsto (fun t : ℝ => t * (1 - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
        have h3 := (Real.continuous_mul_log.tendsto 0).mono_left
          (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
        rw [zero_mul] at h3
        have h4 := lim_right.sub h3
        rw [sub_zero] at h4
        exact h4.congr fun t => by ring
      refine squeeze_zero_norm' ?_ (by simpa using hl.const_mul K)
      filter_upwards [ev_right] with t ht
      have h2 := h.hC t ht.1 ht.2
      exact (Complex.abs_im_le_norm (cv (fF r t) (gG r t) - C * tp r t)).trans h2)
    (by
      have h3 : Tendsto (gG r) (𝓝[<] 1) (𝓝 0) := by
        refine squeeze_zero_norm' ?_ (by simpa using lim_left.const_mul K)
        filter_upwards [ev_left] with t ht using h.hG t ht.1 ht.2
      have h4 : Tendsto (fun t => (C * tp r t).im) (𝓝[<] 1) (𝓝 C.im) := by
        have h5 : ContinuousWithinAt (fun t => (C * tp r t).im) (Set.Ioc 0 1) 1 := by
          refine (Complex.continuous_im.comp_continuousOn (continuousOn_const.mul ?_)) 1 (by simp)
          exact (qq_continuousOn _).congr fun t _ => tp_eq_qq r t
        have h6 := (h5.tendsto).mono_left (nhdsWithin_le_iff.2 (show Set.Ioc (0 : ℝ) 1 ∈ 𝓝[<] 1 by
          filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with t ht using ⟨ht.1, ht.2.le⟩))
        simpa [tp] using h6
      exact h3.sub h4)
  rw [intervalIntegral.integral_const_mul] at h1
  linarith

/-- The moments of the leading term. -/
lemma mm_split (h : RightData r K C) (k : ℕ) :
    mm r k = (C / (-(r * Complex.I) + (k + 1 : ℕ))).re + ∫ t in (0 : ℝ)..1, t ^ (k + 1) * phi r C t := by
  have hs : 0 ≤ (-((r : ℂ) * Complex.I) + k).re := by simp
  have i1 := (ii_qq hs).const_mul C
  have i2 : IntervalIntegrable (fun t => (C * qq (-(r * Complex.I) + k) t).re) volume 0 1 :=
    ⟨i1.1.re, i1.2.re⟩
  have hz : -((r : ℂ) * Complex.I) + k + 1 ≠ 0 := fun h0 => by
    have := congrArg Complex.re h0
    simp at this
    linarith [k.cast_nonneg (α := ℝ)]
  have e1 : ∫ t in (0 : ℝ)..1, (C * qq (-(r * Complex.I) + k) t).re =
      (C / (-(r * Complex.I) + (k + 1 : ℕ))).re := by
    have h1 := intervalIntegral.intervalIntegral_re i1
    have h2 := int_qq hs
    have h3 : ∫ t in (0 : ℝ)..1, qq (-(r * Complex.I) + k) t = 1 / (-(r * Complex.I) + k + 1) := by
      rw [eq_div_iff hz, mul_comm]; exact h2
    refine h1.trans ?_
    rw [intervalIntegral.integral_const_mul, h3, mul_one_div]
    push_cast; rw [add_assoc]; rfl
  rw [← e1, ← intervalIntegral.integral_add i2 (phi_mul_int h (continuous_pow (k + 1))), mm]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  have e2 : C * qq (-(r * Complex.I) + k) t = ((t ^ k : ℝ) : ℂ) * (C * tp r t) := by
    rw [tp_eq_qq, qq, add_mul, Complex.exp_add]
    have : Complex.exp ((k : ℂ) * (Real.log t : ℝ)) = (t : ℂ) ^ k := qq_nat k ht.1
    rw [this, qq]; push_cast; ring
  have ht0 := ht.1.ne'
  rw [e2, Complex.re_ofReal_mul, phi]
  field_simp
  ring

/-- **The asymptotics of `W_n`**: `W_n = Im (C P_n/conj P_n)/r + o(1)`. -/
lemma wW_asymp (h : RightData r K C) (hr : 0 < r) :
    Tendsto (fun n => wW r n - (C * (pP r n / (starRingEnd ℂ) (pP r n))).im / r) atTop (𝓝 0) := by
  have h0 := (int_lL_phi h).neg
  rw [neg_zero] at h0
  refine h0.congr fun n => ?_
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz : ∀ k : ℕ, -((r : ℂ) * Complex.I) + k ≠ 0 := fun k h1 => by
    have := congrArg Complex.im h1
    simp at this
    exact hr.ne' this
  have e1 : ∑ k ∈ range n, aL n (k + 1) * (C / (-(r * Complex.I) + (k + 1 : ℕ))).re =
      (C * ((1 / -(r * Complex.I)) * (pP r n / (starRingEnd ℂ) (pP r n) - 1))).re := by
    have h1 := sum_aL_div hz n
    rw [sum_range_succ', aL_zero] at h1
    have h2 : ∏ j ∈ range n, ((j : ℂ) + 1 - -(r * Complex.I)) / (j + 1 + -(r * Complex.I)) =
        pP r n / (starRingEnd ℂ) (pP r n) := by
      rw [pP, map_prod, ← prod_div_distrib]
      refine prod_congr rfl fun j _ => ?_
      have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast j.succ_ne_zero
      have e : (starRingEnd ℂ) (1 + ((r / (j + 1) : ℝ) : ℂ) * Complex.I) =
          1 - ((r / (j + 1) : ℝ) : ℂ) * Complex.I := by
        rw [map_add, map_one, map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [e]
      push_cast
      have a1 : 1 + (r : ℂ) / (j + 1) * Complex.I = (j + 1 + r * Complex.I) / (j + 1) := by field_simp
      have a2 : 1 - (r : ℂ) / (j + 1) * Complex.I = (j + 1 - r * Complex.I) / (j + 1) := by field_simp
      rw [a1, a2, div_div_div_cancel_right₀ hj]
      congr 1; ring
    rw [h2] at h1
    have h3 : ∑ k ∈ range n, (aL n (k + 1) : ℂ) / (-(r * Complex.I) + (k + 1 : ℕ)) =
        (1 / -(r * Complex.I)) * (pP r n / (starRingEnd ℂ) (pP r n) - 1) := by
      push_cast at h1 ⊢
      rw [add_zero] at h1
      linear_combination h1
    rw [← h3, mul_sum, Complex.re_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← Complex.re_ofReal_mul]; congr 1; ring
  have e2 : ∑ k ∈ range n, aL n (k + 1) * ∫ t in (0 : ℝ)..1, t ^ (k + 1) * phi r C t =
      (∫ t in (0 : ℝ)..1, lL n t * phi r C t) - ∫ t in (0 : ℝ)..1, phi r C t := by
    have hi := phi_mul_int h (g := fun _ => 1) continuous_const
    simp only [one_mul] at hi
    rw [← intervalIntegral.integral_sub (phi_mul_int h (lL_continuous n)) hi]
    simp only [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_finsetSum fun k _ =>
      (phi_mul_int h (continuous_pow (k + 1))).const_mul _]
    congr 1; funext t
    rw [lL, sum_range_succ', aL_zero, add_mul, sum_mul]
    simp only [mul_assoc]; ring
  have e3 : wW r n = -((C * ((1 / -(r * Complex.I)) * (pP r n / (starRingEnd ℂ) (pP r n) - 1))).re +
      ((∫ t in (0 : ℝ)..1, lL n t * phi r C t) - ∫ t in (0 : ℝ)..1, phi r C t)) := by
    rw [wW, ← e1, ← e2, ← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun k _ => by rw [mm_split h k]; ring
  have e4 : (C * ((1 / -(r * Complex.I)) * (pP r n / (starRingEnd ℂ) (pP r n) - 1))).re =
      (C.im - (C * (pP r n / (starRingEnd ℂ) (pP r n))).im) / r := by
    have e : C * ((1 / -(r * Complex.I)) * (pP r n / (starRingEnd ℂ) (pP r n) - 1)) =
        ((1 / r : ℝ) : ℂ) * (Complex.I * (C * (pP r n / (starRingEnd ℂ) (pP r n)) - C)) := by
      have hI := Complex.I_ne_zero
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      have a : 1 / -((r : ℂ) * Complex.I) = (1 / r) * Complex.I := by
        field_simp; rw [hI2]
      rw [a]; push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.sub_im]; field_simp; ring
  have e5 := int_phi h
  have e6 : ∫ t in (0 : ℝ)..1, phi r C t = C.im / r := by rw [eq_div_iff hr.ne', mul_comm]; exact e5
  rw [e3, e4, e6]; ring

/-- **The left constant for `d = 2`.** -/
theorem left_const_two {K' : ℝ} {c : ℂ} (h : RightData r K C)
    (hc : ∀ n, ‖vI 2 (2 * r) n - c * eH (2 * r) n‖ ≤ K' / ((n : ℝ) + 1)) :
    ∃ a : ℝ, 0 < a ∧ c = a * Complex.exp ((dR r + 2 * sS r : ℝ) * Complex.I) := by
  rcases h.hr.eq_or_lt with hr | hr
  · refine ⟨1, one_pos, ?_⟩
    subst hr
    have h1 : ∀ n, vI 2 (2 * 0) n / eH (2 * 0) n = 1 := fun n => by
      have hz : ∀ n, sZ rI (mI 2) 0 n = 1 ∧ sY rI (mI 2) 0 n = 0 := fun n => by
        induction n with
        | zero => simp
        | succ n ih => rw [sZ_succ, sY_succ, ih.1, ih.2]; simp
      have e : vI 2 (2 * 0) n = 1 := by
        rw [mul_zero, vI, (hz n).1, (hz n).2]; apply Complex.ext <;> simp [cv]
      rw [e]; simp [eH]
    have h2 := tendsto_nhds_unique (coef_tendsto hc) (tendsto_const_nhds.congr fun n => (h1 n).symm)
    rw [h2]; simp [dR, sS_zero]
  obtain ⟨l, hl, hW⟩ := wW_eq_sY h hr
  obtain ⟨a, ha, hC⟩ := h.C_polar
  obtain ⟨b, hb, hb1, hb2⟩ := pP_lim h.hr
  set u := Complex.exp ((sS r : ℝ) * Complex.I) with hu
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b ≠ 0)
  -- `P_n / conj P_n` against the rotation
  have h1 : Tendsto (fun n => pP r n / (starRingEnd ℂ) (pP r n) / eH (2 * r) n) atTop (𝓝 (u ^ 2)) := by
    have h2 := (hb2.div ((Complex.continuous_ofReal.tendsto _).comp hb1) hb0).pow 2
    rw [mul_div_cancel_left₀ _ hb0] at h2
    refine h2.congr fun n => ?_
    have hn : (‖pP r n‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 (pP_ne r n))
    have hs : pP r n * (starRingEnd ℂ) (pP r n) = (‖pP r n‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    have hcj : (starRingEnd ℂ) (pP r n) ≠ 0 := (map_ne_zero _).2 (pP_ne r n)
    change (pP r n / eH r n / (‖pP r n‖ : ℂ)) ^ 2 = _
    rw [eH_two, div_pow, div_pow, ← hs]
    field_simp [eH_ne r n, pP_ne r n]
  have h3 : ((l : ℂ) * c - C * u ^ 2 / r) = 0 := by
    refine eq_zero_of_im_tendsto (w := 2 * r) (by linarith) ?_
    have t1 := wW_asymp h hr
    have t2 : Tendsto (fun n => (l : ℂ) * (vI 2 (2 * r) n - c * eH (2 * r) n)) atTop (𝓝 0) := by
      have : Tendsto (fun n => vI 2 (2 * r) n - c * eH (2 * r) n) atTop (𝓝 0) :=
        squeeze_zero_norm hc (tendsto_div_succ K')
      simpa using this.const_mul (l : ℂ)
    have t3 : Tendsto (fun n => C / r * ((pP r n / (starRingEnd ℂ) (pP r n) / eH (2 * r) n - u ^ 2) *
        eH (2 * r) n)) atTop (𝓝 0) := by
      have h4 := h1.sub_const (u ^ 2)
      rw [sub_self] at h4
      have : Tendsto (fun n => (pP r n / (starRingEnd ℂ) (pP r n) / eH (2 * r) n - u ^ 2) *
          eH (2 * r) n) atTop (𝓝 0) := by
        refine squeeze_zero_norm (fun n => ?_) (tendsto_zero_iff_norm_tendsto_zero.1 h4)
        rw [norm_mul, norm_eH, mul_one]
      simpa using this.const_mul (C / r)
    have t2' := (Complex.continuous_im.tendsto _).comp t2
    have t3' := (Complex.continuous_im.tendsto _).comp t3
    have t := (t1.sub t2').add t3'
    simp only [Complex.zero_im, sub_zero, add_zero] at t
    refine t.congr fun n => ?_
    have e1 : wW r n = ((l : ℂ) * vI 2 (2 * r) n).im := by
      rw [Complex.im_ofReal_mul, hW]; rfl
    have e2 : (C * (pP r n / (starRingEnd ℂ) (pP r n))).im / r =
        (C * (pP r n / (starRingEnd ℂ) (pP r n)) / r).im := (Complex.div_ofReal_im _ _).symm
    rw [Function.comp_apply, Function.comp_apply, e1, e2, ← Complex.sub_im, ← Complex.sub_im, ← Complex.add_im]
    congr 1
    have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hcj : (starRingEnd ℂ) (pP r n) ≠ 0 := (map_ne_zero _).2 (pP_ne r n)
    field_simp [eH_ne (2 * r) n]
    ring
  have hrC : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hlC : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  refine ⟨a / (l * r), by positivity, ?_⟩
  have e : Complex.exp ((dR r + 2 * sS r : ℝ) * Complex.I) =
      Complex.exp ((dR r : ℝ) * Complex.I) * u ^ 2 := by
    rw [hu, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [e]
  rw [hC] at h3
  push_cast
  field_simp
  field_simp at h3
  linear_combination h3

end SharpHalfGap
