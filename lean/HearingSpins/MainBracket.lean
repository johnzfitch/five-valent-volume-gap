/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the bracket of the first exponentially small term is negative at the
approximate levels, and it is at least of the size `1 / L`.
-/
import HearingSpins.PhaseEq
import PhaseRule.RuleMain

namespace HearingSpins.MainBracket

open HalfStrip FreeEnd PhaseRule PhaseRule.Rule Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- The derivative of the phase is bounded on `(0, 1)`. -/
theorem deriv_bound (D : Fin 3 → ℝ) (r : ℝ) : ∃ M > 0, (∀ p ∈ Ioo (0 : ℝ) 1, |phaseDeriv D r p| ≤ M) ∧ ∀ p ∈ Icc (0 : ℝ) 1, |phase D r p| ≤ M * p := by
  obtain ⟨g, h1, h2, h3, h4⟩ := PhaseAux.exists_odd_extension D r
  have hc : Continuous (deriv g) := continuous_iff_continuousAt.2 fun x => (h1 x).deriv.continuousAt
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  refine ⟨M + 1, by linarith, fun p hp => ?_, fun p hp => ?_⟩
  · have := hM p ⟨hp.1.le, hp.2.le⟩
    rw [(h4 p hp.1.ne').deriv, Real.norm_eq_abs] at this
    linarith
  · have h5 := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (fun x _ => (h1 x).differentiableAt) hM (left_mem_Icc.2 zero_le_one) hp
    have h6 : g 0 = 0 := by have := h2 0; rw [neg_zero] at this; linarith
    rw [h6, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg hp.1] at h5
    rw [h3]
    nlinarith [hp.1]

/-- The number `|κ² - 1|²`. -/
noncomputable def den (r p : ℝ) : ℝ := (r ^ 2 - 1 - p ^ 2) ^ 2 + (2 * r * p) ^ 2

theorem den_pos {r p : ℝ} (hr : 0 < r) (hp : 0 < p) : 0 < den r p := by
  have : 0 < (2 * r * p) ^ 2 := by positivity
  rw [den]; nlinarith [sq_nonneg (r ^ 2 - 1 - p ^ 2)]

theorem im_first (r p : ℝ) : (1 / (((r : ℂ) + p * Complex.I) ^ 2 - 1)).im = -(2 * r * p / den r p) := by
  have h : ((r : ℂ) + p * Complex.I) ^ 2 - 1 = ((r ^ 2 - 1 - p ^ 2 : ℝ) : ℂ) + ((2 * r * p : ℝ) : ℂ) * Complex.I := by
    push_cast; linear_combination (p : ℂ) ^ 2 * Complex.I_sq
  rw [h, one_div, Complex.inv_im, Complex.normSq_add_mul_I, den]
  generalize r ^ 2 - 1 - p ^ 2 = A
  generalize 2 * r * p = B
  simp [neg_div]

theorem im_second {r p : ℝ} (hr : 0 < r) (hp : 0 < p) : (((r : ℂ) + p * Complex.I) / (((r : ℂ) + p * Complex.I) ^ 2 - 1) ^ 2).im =
    p * ((r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2 - 4 * r ^ 2 * (r ^ 2 - 1 - p ^ 2)) / den r p ^ 2 := by
  have h : (((r : ℂ) + p * Complex.I) ^ 2 - 1) ^ 2 = (((r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2 : ℝ) : ℂ) +
      ((2 * (r ^ 2 - 1 - p ^ 2) * (2 * r * p) : ℝ) : ℂ) * Complex.I := by
    have e : ((r : ℂ) + p * Complex.I) ^ 2 - 1 = ((r ^ 2 - 1 - p ^ 2 : ℝ) : ℂ) + ((2 * r * p : ℝ) : ℂ) * Complex.I := by
      push_cast; linear_combination (p : ℂ) ^ 2 * Complex.I_sq
    rw [e]; push_cast; linear_combination (2 * (r : ℂ) * p) ^ 2 * Complex.I_sq
  have h2 : ((r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2) ^ 2 + (2 * (r ^ 2 - 1 - p ^ 2) * (2 * r * p)) ^ 2 = den r p ^ 2 := by
    rw [den]; ring
  have h3 := (den_pos hr hp).ne'
  have h4 : p * ((r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2 - 4 * r ^ 2 * (r ^ 2 - 1 - p ^ 2)) =
      p * ((r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2) - r * (2 * (r ^ 2 - 1 - p ^ 2) * (2 * r * p)) := by ring
  rw [h, Complex.div_im, Complex.normSq_add_mul_I, h2, h4]
  generalize (r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2 = A
  generalize 2 * (r ^ 2 - 1 - p ^ 2) * (2 * r * p) = B
  simp
  ring

theorem bracket_eq {L : ℝ} {R : ℕ} {p : ℝ} (hR : 0 < R) (hp : 0 < p) (hL : L + phaseDeriv (triple m dn lam) (R / 2) p ≠ 0) :
    (1 / (((R : ℂ) / 2 + p * Complex.I) ^ 2 - 1)).im -
      R / (L + phaseDeriv (triple m dn lam) (R / 2) p) * (((R : ℂ) / 2 + p * Complex.I) / (((R : ℂ) / 2 + p * Complex.I) ^ 2 - 1) ^ 2).im =
    -(R * p / den (R / 2) p) * (1 + (((R / 2 : ℝ) ^ 2 - 1 - p ^ 2) ^ 2 - (2 * (R / 2) * p) ^ 2 - 4 * (R / 2) ^ 2 * ((R / 2 : ℝ) ^ 2 - 1 - p ^ 2)) /
      den (R / 2) p / (L + phaseDeriv (triple m dn lam) (R / 2) p)) := by
  have hr : (0 : ℝ) < R / 2 := by positivity
  have e : (R : ℂ) / 2 = ((R / 2 : ℝ) : ℂ) := by push_cast; rfl
  have h3 := (den_pos hr hp).ne'
  rw [e, im_first, im_second hr hp]
  field_simp
  ring

/-- The correction in the bracket is bounded below. -/
theorem corr_bound {R : ℕ} (hR : 0 < R) : ∃ K > 0, ∀ p ∈ Ioo (0 : ℝ) 1, -K ≤ (((R / 2 : ℝ) ^ 2 - 1 - p ^ 2) ^ 2 - (2 * (R / 2) * p) ^ 2 -
    4 * (R / 2) ^ 2 * ((R / 2 : ℝ) ^ 2 - 1 - p ^ 2)) / den (R / 2) p := by
  have hr : (0 : ℝ) < R / 2 := by positivity
  by_cases h2 : R = 2
  · subst h2
    refine ⟨1, one_pos, fun p hp => ?_⟩
    refine le_trans (by norm_num) (div_nonneg ?_ (den_pos hr hp.1).le)
    norm_num
    nlinarith [sq_nonneg (p ^ 2)]
  · set r : ℝ := R / 2 with hrd
    refine ⟨1 + 16 * r ^ 2 * (r ^ 2 + 2), by positivity, fun p hp => ?_⟩
    have h3 : 1 / 4 ≤ (r - 1) ^ 2 := by
      rcases Nat.lt_or_gt_of_ne h2 with h | h
      · have : (R : ℝ) ≤ 1 := by exact_mod_cast (by omega : R ≤ 1)
        nlinarith
      · have : (3 : ℝ) ≤ R := by exact_mod_cast (by omega : 3 ≤ R)
        nlinarith
    have h4 : 1 / 4 ≤ den r p := by
      have e : den r p = ((r - 1) ^ 2 + p ^ 2) * ((r + 1) ^ 2 + p ^ 2) := by rw [den]; ring
      rw [e]
      nlinarith [sq_nonneg p, mul_nonneg (sq_nonneg (r - 1)) (sq_nonneg p), sq_nonneg (p * p), mul_nonneg (sq_nonneg (r + 1)) (sq_nonneg p),
        mul_nonneg (sub_nonneg.2 h3) (by nlinarith : (0 : ℝ) ≤ (r + 1) ^ 2 - 1)]
    rw [le_div_iff₀ (den_pos hr hp.1)]
    have h5 : r ^ 2 - 1 - p ^ 2 ≤ r ^ 2 + 2 := by nlinarith [sq_nonneg p]
    have h6 : 4 * r ^ 2 * (r ^ 2 - 1 - p ^ 2) ≤ 4 * r ^ 2 * (r ^ 2 + 2) := by gcongr
    have h7 : 4 * r ^ 2 * (r ^ 2 + 2) ≤ 16 * r ^ 2 * (r ^ 2 + 2) * den r p := by
      nlinarith [mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 16 * r ^ 2 * (r ^ 2 + 2))]
    have h8 : -den r p ≤ (r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2 := by rw [den]; nlinarith [sq_nonneg (r ^ 2 - 1 - p ^ 2)]
    nlinarith

/-- The bracket at an approximate level is at most `-a / L`, `a > 0`. -/
theorem bracket_le {q : ℕ × ℕ} (hq : IsRecord dn q) : ∃ a > 0, ∀ᶠ L in atTop, ∀ p ∈ Ioo (0 : ℝ) 1, IsApprox m dn lam L q (q.1 * p) →
    (1 / (((q.1 : ℂ) / 2 + p * Complex.I) ^ 2 - 1)).im - q.1 / (L + phaseDeriv (triple m dn lam) (q.1 / 2) p) *
      (((q.1 : ℂ) / 2 + p * Complex.I) / (((q.1 : ℂ) / 2 + p * Complex.I) ^ 2 - 1) ^ 2).im ≤ -(a / L) := by
  obtain ⟨M, hM0, hM, hM'⟩ := deriv_bound (triple m dn lam) (q.1 / 2)
  obtain ⟨K, hK0, hK⟩ := corr_bound hq.1
  have hR : (0 : ℝ) < q.1 := by exact_mod_cast hq.1
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  set T := target m dn lam q
  set r : ℝ := q.1 / 2 with hr
  have hr0 : 0 < r := by positivity
  set B := (r ^ 2 + 2) ^ 2 + (2 * r) ^ 2
  refine ⟨q.1 * T / (4 * B), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 * K + M + 1)] with L hL p hp hy
  obtain ⟨p', hp', e, h1⟩ := hy
  obtain rfl : p = p' := mul_left_cancel₀ hR.ne' e
  have h2 := abs_le.1 (hM p hp)
  have h3 := (abs_le.1 (hM' p ⟨hp.1.le, hp.2.le⟩)).2
  have hLp : 0 < L + phaseDeriv (triple m dn lam) r p := by linarith
  have h1 : p * L + phase (triple m dn lam) r p = T := h1
  have h4 : T / (2 * L) ≤ p := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left (by linarith : M ≤ L) hp.1.le]
  have h5 : -(1 / 2) ≤ ((r ^ 2 - 1 - p ^ 2) ^ 2 - (2 * r * p) ^ 2 - 4 * r ^ 2 * (r ^ 2 - 1 - p ^ 2)) / den r p / (L + phaseDeriv (triple m dn lam) r p) := by
    rw [le_div_iff₀ hLp]
    have := hK p hp
    linarith
  have hd := den_pos hr0 hp.1
  have h6 : den r p ≤ B := by
    have h7 : p ^ 2 ≤ 1 := by nlinarith [hp.1, hp.2]
    have h8 : (r ^ 2 - 1 - p ^ 2) ^ 2 ≤ (r ^ 2 + 2) ^ 2 := by
      apply sq_le_sq' <;> nlinarith [sq_nonneg p, sq_nonneg r]
    have h9 : (2 * r * p) ^ 2 ≤ (2 * r) ^ 2 := by nlinarith [sq_nonneg (2 * r)]
    rw [den]; exact add_le_add h8 h9
  rw [bracket_eq hq.1 hp.1 hLp.ne']
  have h7 : q.1 * T / (4 * B) / L ≤ q.1 * p / den r p * (1 / 2) := by
    calc q.1 * T / (4 * B) / L = q.1 * (T / (2 * L)) / B * (1 / 2) := by field_simp; ring
      _ ≤ _ := by have := hp.1; gcongr
  have h8 : 0 ≤ q.1 * p / den r p := by have := hp.1; positivity
  nlinarith [mul_le_mul_of_nonneg_left h5 h8]

end HearingSpins.MainBracket
