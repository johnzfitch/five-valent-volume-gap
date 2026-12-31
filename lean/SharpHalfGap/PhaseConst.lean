/-
"The Sharp Five-Valent Gap at Common Spin One Half", Lemma 4.1 and Section 4.3: the argument of
`C(r)`, the real moments of `F`, and the constant at the left end for `d = 1`.
-/
import SharpHalfGap.PhaseMoment
import Mathlib.NumberTheory.Harmonic.EulerMascheroni

namespace SharpHalfGap

open Filter Topology Set MeasureTheory

/-- The phase `2 S(r) - S(2 r)` of the right end. -/
noncomputable def dR (r : ℝ) : ℝ := 2 * sS r - sS (2 * r)

lemma eH_two (r : ℝ) (n : ℕ) : eH (2 * r) n = eH r n ^ 2 := by
  rw [eH, eH, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma tendsto_div_succ (K : ℝ) : Tendsto (fun n : ℕ => K / ((n : ℝ) + 1)) atTop (𝓝 0) := by
  have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
  rw [mul_zero] at this
  exact this.congr fun n => by ring

/-- `P_n / exp(i r H_n)` tends to `b exp(i S(r))`. -/
lemma pP_lim {r : ℝ} (hr : 0 ≤ r) : ∃ b : ℝ, 1 ≤ b ∧ Tendsto (fun n => ‖pP r n‖) atTop (𝓝 b) ∧
    Tendsto (fun n => pP r n / eH r n) atTop (𝓝 (b * Complex.exp ((sS r : ℝ) * Complex.I))) := by
  obtain ⟨K, -, h⟩ := pP_asymp hr
  obtain ⟨-, b, b1, -, b2, b3⟩ := h r hr le_rfl
  refine ⟨b, b1, b2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_div_succ K)
  have e : pP r n / eH r n - b * Complex.exp ((sS r : ℝ) * Complex.I) =
      (pP r n - b * Complex.exp ((sS r : ℝ) * Complex.I) * eH r n) / eH r n := by
    field_simp [eH_ne r n]
  rw [e, norm_div, norm_eH, div_one]
  exact b3 n

lemma pP_ne (r : ℝ) (n : ℕ) : pP r n ≠ 0 := by
  rw [pP, Finset.prod_ne_zero_iff]
  intro j _ h0
  have := (norm_one_add (r / (j + 1))).1
  rw [h0, norm_zero] at this
  linarith

namespace RightData

variable {r K : ℝ} {C : ℂ} (h : RightData r K C)
include h

/-- The moments along `i r + n`, normalised. -/
lemma moment_prod (n : ℕ) :
    ((r * Complex.I + n + 1) * ∫ t in (0 : ℝ)..1, qq (r * Complex.I + n) t * fF r t) * pP r n ^ 2 =
      C * pP (2 * r) n := by
  induction n with
  | zero => simpa [pP] using h.C_eq.symm
  | succ n ih =>
    have hs : 0 ≤ ((r : ℂ) * Complex.I + n).re := by simp
    have h1 := h.moment_rec hs
    have hn : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast n.succ_ne_zero
    have hs0 : (r : ℂ) * Complex.I + n + 1 ≠ 0 := fun h0 => by
      have := congrArg Complex.re h0
      simp at this
      linarith [n.cast_nonneg (α := ℝ)]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    rw [pP_succ, pP_succ]
    push_cast
    rw [show (r : ℂ) * Complex.I + (n + 1) = r * Complex.I + n + 1 by ring,
      show (r : ℂ) * Complex.I + n + 1 + 1 = r * Complex.I + n + 2 by ring]
    set M0 := ∫ t in (0 : ℝ)..1, qq (r * Complex.I + n) t * fF r t
    set M1 := ∫ t in (0 : ℝ)..1, qq (r * Complex.I + n + 1) t * fF r t
    have e1 : 1 + (r : ℂ) / (n + 1) * Complex.I = (r * Complex.I + n + 1) / (n + 1) := by
      field_simp; ring
    have e2 : 1 + 2 * (r : ℂ) / (n + 1) * Complex.I = (n + 1 + 2 * r * Complex.I) / (n + 1) := by
      field_simp
    rw [e1, e2]
    field_simp
    have e3 : ((r : ℂ) * Complex.I + n + 1) ^ 2 + r ^ 2 = (n + 1) * (n + 1 + 2 * r * Complex.I) := by
      linear_combination (r : ℂ) ^ 2 * hI
    rw [e3] at h1
    linear_combination ((r : ℂ) * Complex.I + n + 1) * pP r n ^ 2 * h1 +
      ((n : ℂ) + 1) * (n + 1 + 2 * r * Complex.I) * ih

lemma moment_tendsto : Tendsto (fun n : ℕ => (r * Complex.I + n + 1) *
    ∫ t in (0 : ℝ)..1, qq (r * Complex.I + n) t * fF r t) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_div_succ ((1 + r) * K))
  refine (h.moment_limit (by simp)).trans ?_
  have e : ((r : ℂ) * Complex.I + n).re = n := by simp
  have hr := h.hr
  have hK := h.hK
  have h1 : ‖(r : ℂ) * Complex.I + n + 1‖ ≤ (1 + r) * (n + 1) := by
    have e2 : (r : ℂ) * Complex.I + n + 1 = r * Complex.I + ((n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e2]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (by positivity)]
    nlinarith [n.cast_nonneg (α := ℝ)]
  rw [e]
  calc _ ≤ (1 + r) * (n + 1) * K / ((n + 1) * (n + 2)) := by gcongr
    _ = (1 + r) * K / (n + 2) := by field_simp
    _ ≤ _ := by gcongr; norm_num

/-- **Lemma 4.1**: `C = a exp(i (2 S(r) - S(2 r)))` with `a > 0`. -/
theorem C_polar : ∃ a : ℝ, 0 < a ∧ C = a * Complex.exp ((dR r : ℝ) * Complex.I) := by
  obtain ⟨b, hb, -, h1⟩ := pP_lim h.hr
  obtain ⟨b', hb', -, h2⟩ := pP_lim (r := 2 * r) (by linarith [h.hr])
  have h3 := h.moment_tendsto.mul (h1.pow 2)
  have h4 := h2.const_mul C
  have h5 : (1 : ℂ) * (b * Complex.exp ((sS r : ℝ) * Complex.I)) ^ 2 =
      C * (b' * Complex.exp ((sS (2 * r) : ℝ) * Complex.I)) := by
    refine tendsto_nhds_unique h3 (h4.congr fun n => ?_)
    rw [eH_two, div_pow, mul_div_assoc', mul_div_assoc', h.moment_prod]
  have hb0 : (b' : ℂ) ≠ 0 := by exact_mod_cast (by linarith : b' ≠ 0)
  refine ⟨b ^ 2 / b', by positivity, ?_⟩
  have e : Complex.exp ((sS r : ℝ) * Complex.I) ^ 2 =
      Complex.exp ((dR r : ℝ) * Complex.I) * Complex.exp ((sS (2 * r) : ℝ) * Complex.I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; rw [dR]; push_cast; ring
  rw [one_mul, mul_pow, e] at h5
  refine mul_right_cancel₀ (mul_ne_zero hb0 (Complex.exp_ne_zero ((sS (2 * r) : ℝ) * Complex.I))) ?_
  rw [← h5]; push_cast; field_simp

end RightData

/-! ### Real moments -/

/-- `∫ t^k F`. -/
noncomputable def mm (r : ℝ) (k : ℕ) : ℝ := ∫ t in (0 : ℝ)..1, t ^ k * fF r t

lemma mm_eq (r : ℝ) (k : ℕ) : ∫ t in (0 : ℝ)..1, qq k t * fF r t = (mm r k : ℂ) := by
  rw [mm, ← intervalIntegral.integral_ofReal]
  refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht => ?_)
  rw [uIoc_of_le zero_le_one] at ht
  rw [qq_nat k ht.1]; push_cast; ring

lemma mm_rec {r K : ℝ} {C : ℂ} (h : RightData r K C) (k : ℕ) :
    ((k : ℝ) + 1) * ((k + 2) * mm r (k + 1)) = ((k + 1) ^ 2 + r ^ 2) * mm r k := by
  have h1 := h.moment_rec (s := k) (by simp)
  have e := mm_eq r (k + 1)
  push_cast at e
  rw [e, mm_eq] at h1
  exact_mod_cast h1

lemma mm_pos {r K : ℝ} {C : ℂ} (h : RightData r K C) (k : ℕ) : 0 < mm r k := by
  by_contra hneg
  push Not at hneg
  have hall : ∀ n, k ≤ n → mm r n ≤ 0 := fun n hn => by
    induction n, hn using Nat.le_induction with
    | base => exact hneg
    | succ n _ ih =>
      have h1 := mm_rec h n
      have h2 : ((n : ℝ) + 1) * ((n + 2) * mm r (n + 1)) ≤ 0 := by
        rw [h1]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) ih
      by_contra h3
      push Not at h3
      have : 0 < ((n : ℝ) + 1) * ((n + 2) * mm r (n + 1)) := by positivity
      linarith
  have hlim : Tendsto (fun n : ℕ => ((n : ℝ) + 1) * mm r n) atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_div_succ K)
    have h1 := h.moment_limit (s := n) (by simp)
    rw [mm_eq] at h1
    have e : ((n : ℂ) + 1) * (mm r n : ℂ) - 1 = ((((n : ℝ) + 1) * mm r n - 1 : ℝ) : ℂ) := by push_cast; ring
    have e2 : (n : ℂ) + 1 = ((n + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [e, Complex.norm_real, e2, Complex.norm_real, Complex.natCast_re, Real.norm_eq_abs ((n : ℝ) + 1),
      abs_of_pos (by positivity)] at h1
    refine h1.trans ?_
    have hK := h.hK
    calc _ = K / ((n : ℝ) + 2) := by field_simp
      _ ≤ _ := by gcongr; norm_num
  have := le_of_tendsto hlim (eventually_atTop.2 ⟨k, fun n hn =>
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (hall n hn)⟩)
  linarith

/-! ### Rotations determine their coefficient -/

lemma hn_mul_sub {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun n : ℕ => hn (m * n) - hn n) atTop (𝓝 (Real.log m)) := by
  have h1 := Real.tendsto_harmonic_sub_log
  have h2 := h1.comp (tendsto_id.const_mul_atTop' (show 0 < m by omega))
  have h3 := (h2.sub h1).add_const (Real.log m)
  rw [sub_self, zero_add] at h3
  refine h3.congr' ((eventually_ge_atTop 1).mono fun n hn1 => ?_)
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simp only [Function.comp, id]
  rw [hn_eq, hn_eq]
  push_cast
  rw [Real.log_mul hm0 hn0]; ring

/-- If `Im (κ exp(i ω H_n)) → 0` then `κ = 0`. -/
lemma eq_zero_of_im_tendsto {κ : ℂ} {w : ℝ} (hw : 0 < w)
    (h : Tendsto (fun n => (κ * eH w n).im) atTop (𝓝 0)) : κ = 0 := by
  by_contra hκ
  have hs : ∀ m : ℕ, 1 ≤ m → Real.sin (w * Real.log m) = 0 := fun m hm => by
    have h1 := (hn_mul_sub hm).const_mul w
    have h2 := h.comp (tendsto_id.const_mul_atTop' (show 0 < m by omega))
    have hsin := (Real.continuous_sin.tendsto _).comp h1
    have hcos := (Real.continuous_cos.tendsto _).comp h1
    have h3 : Tendsto (fun n => (κ * eH w n).re * Real.sin (w * (hn (m * n) - hn n))) atTop (𝓝 0) := by
      have h4 := h2.sub (h.mul hcos)
      rw [zero_mul, sub_zero] at h4
      refine h4.congr fun n => ?_
      have e : eH w (m * n) = eH w n * Complex.exp ((w * (hn (m * n) - hn n) : ℝ) * Complex.I) := by
        rw [eH, eH, ← Complex.exp_add]; congr 1; push_cast; ring
      simp only [Function.comp, id]
      rw [e, ← mul_assoc, Complex.mul_im _ (Complex.exp _), Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
      ring
    have h5 := (h3.pow 2).add ((h.pow 2).mul (hsin.pow 2))
    have h6 : Tendsto (fun n => ‖κ‖ ^ 2 * Real.sin (w * (hn (m * n) - hn n)) ^ 2) atTop
        (𝓝 (‖κ‖ ^ 2 * Real.sin (w * Real.log m) ^ 2)) := (hsin.pow 2).const_mul _
    have h7 := tendsto_nhds_unique h6 (h5.congr fun n => by
      have e : ‖κ‖ ^ 2 = (κ * eH w n).re ^ 2 + (κ * eH w n).im ^ 2 := by
        have : ‖κ * eH w n‖ = ‖κ‖ := by rw [norm_mul, norm_eH, mul_one]
        rw [← this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [e]; simp only [Function.comp]; ring)
    have h8 : ‖κ‖ ^ 2 * Real.sin (w * Real.log m) ^ 2 = 0 := by rw [h7]; ring
    have h9 : ‖κ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hκ)
    exact pow_eq_zero_iff (two_ne_zero) |>.1 ((mul_eq_zero.1 h8).resolve_left h9)
  obtain ⟨m, hm⟩ := exists_nat_gt (w + 1)
  have hm1 : (1 : ℝ) < m := by linarith
  have hm0 : (0 : ℝ) < m := by linarith
  have a1 := hs m (by exact_mod_cast hm1.le)
  have a2 := hs (m + 1) (by omega)
  have e : Real.sin (w * Real.log (m + 1 : ℕ) - w * Real.log m) = 0 := by
    rw [Real.sin_sub, a1, a2]; ring
  have e2 : w * Real.log (m + 1 : ℕ) - w * Real.log m = w * Real.log (1 + 1 / m) := by
    rw [← mul_sub, ← Real.log_div (by positivity) hm0.ne']; congr 2; push_cast; field_simp
  have l1 : 0 < Real.log (1 + 1 / (m : ℝ)) := Real.log_pos (by
    have : 0 < 1 / (m : ℝ) := by positivity
    linarith)
  have l2 : Real.log (1 + 1 / (m : ℝ)) ≤ 1 / m := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (m : ℝ) by positivity); linarith
  have l3 : w * Real.log (1 + 1 / (m : ℝ)) < Real.pi := by
    have : w * Real.log (1 + 1 / (m : ℝ)) ≤ w * (1 / m) := by gcongr
    have : w * (1 / (m : ℝ)) ≤ 1 := by rw [mul_one_div, div_le_one hm0]; linarith
    linarith [Real.pi_gt_three]
  rw [e2] at e
  exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) l3).ne' e

/-- The coefficient of `vI` is a limit. -/
lemma coef_tendsto {d : ℕ} {w K : ℝ} {c : ℂ} (h : ∀ n, ‖vI d w n - c * eH w n‖ ≤ K / ((n : ℝ) + 1)) :
    Tendsto (fun n => vI d w n / eH w n) atTop (𝓝 c) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) (tendsto_div_succ K)
  have e : vI d w n / eH w n - c = (vI d w n - c * eH w n) / eH w n := by field_simp [eH_ne w n]
  rw [e, norm_div, norm_eH, div_one]
  exact h n

/-- **The left constant for `d = 1`.** -/
theorem left_const_one {r K K' K'' : ℝ} {C c : ℂ} (h : RightData r K C)
    (hC : ∀ n, ‖vI 1 r n - C * pP r n‖ ≤ K'' / ((n : ℝ) + 1))
    (hc : ∀ n, ‖vI 1 r n - c * eH r n‖ ≤ K' / ((n : ℝ) + 1)) :
    ∃ a : ℝ, 0 < a ∧ c = a * Complex.exp ((dR r + sS r : ℝ) * Complex.I) := by
  obtain ⟨a, ha, hCa⟩ := h.C_polar
  obtain ⟨b, hb, -, h1⟩ := pP_lim h.hr
  have h2 : Tendsto (fun n => (vI 1 r n - C * pP r n) / eH r n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (tendsto_div_succ K'')
    rw [norm_div, norm_eH, div_one]; exact hC n
  have h3 := h2.add (h1.const_mul C)
  have h4 : c = 0 + C * (b * Complex.exp ((sS r : ℝ) * Complex.I)) :=
    tendsto_nhds_unique (coef_tendsto hc) (h3.congr fun n => by ring)
  refine ⟨a * b, by positivity, ?_⟩
  rw [h4, hCa, Complex.ofReal_add, add_mul, Complex.exp_add]; push_cast; ring

end SharpHalfGap
