/-
The right end, part 2: an explicit test function whose image is close to a bump `η(s - S)` that does not depend on the angle (`boundary.tex`, Section 7, with rational
functions in place of cut-offs). Pointwise calculations.
-/
import PrescribedMean.RightBasic

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- `λ + u cos t`. -/
noncomputable def bb (lam : ℤ) (s t : ℝ) : ℝ := lam + Real.exp (-s) / 2 * Real.cos t

/-- `sin t / (sin² t + ε²)`. -/
noncomputable def aa (ε t : ℝ) : ℝ := Real.sin t / (Real.sin t ^ 2 + ε ^ 2)

/-- The source. -/
noncomputable def src (lam : ℤ) (ε : ℝ) (h : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -(2 / √Real.pi) * (h p.1 * (2 * Real.exp p.1) * aa ε p.2 * (bb lam p.1 p.2 / (bb lam p.1 p.2 ^ 2 + 1)))

theorem contDiff_src (lam : ℤ) {ε : ℝ} (hε : 0 < ε) {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h) : ContDiff ℝ ∞ (src lam ε h) := by
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => bb lam p.1 p.2 := by unfold bb; fun_prop
  have h2 : ContDiff ℝ ∞ fun p : ℝ × ℝ => aa ε p.2 := by
    unfold aa
    exact ContDiff.div (by fun_prop) (by fun_prop) fun p => by positivity
  have h3 : ContDiff ℝ ∞ fun p : ℝ × ℝ => bb lam p.1 p.2 / (bb lam p.1 p.2 ^ 2 + 1) := h1.div ((h1.pow 2).add contDiff_const) fun p => by positivity
  unfold src
  exact contDiff_const.mul ((((hh.comp contDiff_fst).mul (by fun_prop)).mul h2).mul h3)

theorem hasDerivAt_aa {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    HasDerivAt (aa ε) (Real.cos t * (ε ^ 2 - Real.sin t ^ 2) / (Real.sin t ^ 2 + ε ^ 2) ^ 2) t := by
  have h1 := (Real.hasDerivAt_sin t).div (((Real.hasDerivAt_sin t).pow 2).add_const (ε ^ 2)) (by simp only [Pi.pow_apply]; positivity)
  refine h1.congr_deriv ?_
  congr 1; simp; ring

theorem hasDerivAt_rat (b : ℝ) : HasDerivAt (fun b : ℝ => b / (b ^ 2 + 1)) ((1 - b ^ 2) / (b ^ 2 + 1) ^ 2) b := by
  have h1 := (hasDerivAt_id b).div (((hasDerivAt_id b).pow 2).add_const 1) (by simp only [Pi.pow_apply, id]; positivity)
  refine h1.congr_deriv ?_
  simp; ring

theorem hasDerivAt_rat' (b : ℝ) : HasDerivAt (fun b : ℝ => (1 - b ^ 2) / (b ^ 2 + 1) ^ 2) ((2 * b ^ 3 - 6 * b) / (b ^ 2 + 1) ^ 3) b := by
  have h1 := (((hasDerivAt_id b).pow 2).const_sub 1).div ((((hasDerivAt_id b).pow 2).add_const 1).pow 2) (by simp only [Pi.pow_apply, id]; positivity)
  refine h1.congr_deriv ?_
  have : b ^ 2 + 1 ≠ 0 := by positivity
  simp; field_simp; ring

theorem hasDerivAt_bb_t (lam : ℤ) (s t : ℝ) : HasDerivAt (fun t => bb lam s t) (-(Real.exp (-s) / 2 * Real.sin t)) t := by
  refine (((Real.hasDerivAt_cos t).const_mul (Real.exp (-s) / 2)).const_add (lam : ℝ)).congr_deriv (by ring)

theorem hasDerivAt_bb_s (lam : ℤ) (s t : ℝ) : HasDerivAt (fun s => bb lam s t) (-(bb lam s t - lam)) s := by
  have h1 := (((hasDerivAt_neg s).exp.div_const 2).mul_const (Real.cos t)).const_add (lam : ℝ)
  refine h1.congr_deriv ?_
  unfold bb; ring

theorem exp_mul (s : ℝ) : 2 * Real.exp s * (Real.exp (-s) / 2) = 1 := by
  rw [Real.exp_neg]; field_simp

theorem src_t (lam : ℤ) {ε : ℝ} (hε : 0 < ε) (h : ℝ → ℝ) (s t : ℝ) : deriv (fun t => src lam ε h (s, t)) t =
    -(2 / √Real.pi) * (h s * (2 * Real.exp s * (Real.cos t * (ε ^ 2 - Real.sin t ^ 2) / (Real.sin t ^ 2 + ε ^ 2) ^ 2) * (bb lam s t / (bb lam s t ^ 2 + 1)) -
      aa ε t * Real.sin t * ((1 - bb lam s t ^ 2) / (bb lam s t ^ 2 + 1) ^ 2))) := by
  have h1 := ((((hasDerivAt_aa hε t).const_mul (h s * (2 * Real.exp s))).mul ((hasDerivAt_rat (bb lam s t)).comp t (hasDerivAt_bb_t lam s t))).const_mul
    (-(2 / √Real.pi)))
  refine (h1.congr_deriv ?_).deriv
  simp only [Function.comp]
  linear_combination (2 / √Real.pi) * h s * aa ε t * ((1 - bb lam s t ^ 2) / (bb lam s t ^ 2 + 1) ^ 2) * Real.sin t * exp_mul s

theorem src_st (lam : ℤ) {ε : ℝ} (hε : 0 < ε) {h h' : ℝ → ℝ} (hh : ∀ s, HasDerivAt h (h' s) s) (s t : ℝ) :
    deriv (fun s => deriv (fun t => src lam ε h (s, t)) t) s =
    -(2 / √Real.pi) * (h' s * (2 * Real.exp s * (Real.cos t * (ε ^ 2 - Real.sin t ^ 2) / (Real.sin t ^ 2 + ε ^ 2) ^ 2) * (bb lam s t / (bb lam s t ^ 2 + 1)) -
        aa ε t * Real.sin t * ((1 - bb lam s t ^ 2) / (bb lam s t ^ 2 + 1) ^ 2)) +
      h s * (2 * Real.exp s * (Real.cos t * (ε ^ 2 - Real.sin t ^ 2) / (Real.sin t ^ 2 + ε ^ 2) ^ 2) *
          (bb lam s t / (bb lam s t ^ 2 + 1) - (1 - bb lam s t ^ 2) / (bb lam s t ^ 2 + 1) ^ 2 * (bb lam s t - lam)) +
        aa ε t * Real.sin t * ((2 * bb lam s t ^ 3 - 6 * bb lam s t) / (bb lam s t ^ 2 + 1) ^ 3 * (bb lam s t - lam)))) := by
  simp only [src_t lam hε]
  have e1 := ((Real.hasDerivAt_exp s).const_mul 2).mul_const (Real.cos t * (ε ^ 2 - Real.sin t ^ 2) / (Real.sin t ^ 2 + ε ^ 2) ^ 2)
  have b1 := (hasDerivAt_rat (bb lam s t)).comp s (hasDerivAt_bb_s lam s t)
  have b2 := ((hasDerivAt_rat' (bb lam s t)).comp s (hasDerivAt_bb_s lam s t)).const_mul (aa ε t * Real.sin t)
  have h1 := ((hh s).mul ((e1.mul b1).sub b2)).const_mul (-(2 / √Real.pi))
  refine (h1.congr_deriv ?_).deriv
  simp only [Function.comp, Pi.mul_apply, Pi.sub_apply]
  ring

/-- The product `V F`. -/
theorem V_src (lam : ℤ) (ε : ℝ) (h : ℝ → ℝ) (s t : ℝ) : rightV lam (s, t) * src lam ε h (s, t) =
    h s / √Real.pi * (aa ε t * Real.sin t * (bb lam s t ^ 2 / (bb lam s t ^ 2 + 1))) := by
  have : rightV lam (s, t) = -(1 / 2) * (Real.exp (-s) / 2) * Real.sin t * bb lam s t := rfl
  rw [this, src]
  linear_combination (h s / √Real.pi * (aa ε t * Real.sin t * (bb lam s t ^ 2 / (bb lam s t ^ 2 + 1)))) * exp_mul s

/-- The bounds of the factors, with `q = 1 / (sin² t + ε²)` and `r = 1 / (b² + 1)`. -/
theorem factor_bounds {ε S0 c b L u : ℝ} (hε : 0 < ε) (hsc : S0 ^ 2 + c ^ 2 = 1) (hu : 0 < u) (hL : 0 ≤ L) (hb : |b - u * c| ≤ L) :
    |c * (ε ^ 2 - S0 ^ 2) / (S0 ^ 2 + ε ^ 2) ^ 2| ≤ 1 / (S0 ^ 2 + ε ^ 2) ∧ |(1 - b ^ 2) / (b ^ 2 + 1) ^ 2| ≤ 1 / (b ^ 2 + 1) ∧
    |b / (b ^ 2 + 1)| ≤ (1 + |b|) / (b ^ 2 + 1) ∧ |(1 - b ^ 2) / (b ^ 2 + 1) ^ 2 * (u * c)| ≤ (1 + L) * ((1 + |b|) / (b ^ 2 + 1)) ∧
    |(2 * b ^ 3 - 6 * b) / (b ^ 2 + 1) ^ 3 * (u * c)| ≤ 12 * (1 + L) * (1 / (b ^ 2 + 1)) ∧
    (1 + |b|) / (b ^ 2 + 1) ≤ 2 * (1 + L) * (1 / u + S0 ^ 2) := by
  have hc : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith [sq_nonneg S0])
  have hq : 0 < S0 ^ 2 + ε ^ 2 := by positivity
  have hr : 0 < b ^ 2 + 1 := by positivity
  have hab := abs_nonneg b
  have hb2 : |b| ^ 2 = b ^ 2 := sq_abs b
  have huc : |u * c| ≤ |b| + L := by
    have := abs_sub_abs_le_abs_sub (u * c) b
    rw [abs_sub_comm] at this; linarith
  have h2 : |(1 - b ^ 2) / (b ^ 2 + 1) ^ 2| ≤ 1 / (b ^ 2 + 1) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < (b ^ 2 + 1) ^ 2), div_le_div_iff₀ (by positivity) hr]
    have : |1 - b ^ 2| ≤ b ^ 2 + 1 := abs_le.2 ⟨by linarith, by nlinarith [sq_nonneg b]⟩
    nlinarith
  refine ⟨?_, h2, ?_, ?_, ?_, ?_⟩
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (S0 ^ 2 + ε ^ 2) ^ 2), div_le_div_iff₀ (by positivity) hq]
    have : |ε ^ 2 - S0 ^ 2| ≤ S0 ^ 2 + ε ^ 2 := abs_le.2 ⟨by nlinarith [sq_nonneg ε], by nlinarith [sq_nonneg S0]⟩
    have h3 : |c| * |ε ^ 2 - S0 ^ 2| ≤ 1 * (S0 ^ 2 + ε ^ 2) := mul_le_mul hc this (abs_nonneg _) zero_le_one
    nlinarith
  · rw [abs_div, abs_of_pos hr]; gcongr; linarith
  · rw [abs_mul]
    calc _ ≤ 1 / (b ^ 2 + 1) * (|b| + L) := mul_le_mul h2 huc (abs_nonneg _) (by positivity)
      _ = (|b| + L) / (b ^ 2 + 1) := by ring
      _ ≤ ((1 + L) * (1 + |b|)) / (b ^ 2 + 1) := by gcongr; nlinarith
      _ = _ := by ring
  · rw [abs_mul, abs_div, abs_of_pos (by positivity : 0 < (b ^ 2 + 1) ^ 3)]
    have h3 : |2 * b ^ 3 - 6 * b| ≤ 6 * |b| * (b ^ 2 + 1) := by
      rw [show 2 * b ^ 3 - 6 * b = b * (2 * b ^ 2 - 6) by ring, abs_mul]
      have : |2 * b ^ 2 - 6| ≤ 6 * (b ^ 2 + 1) := abs_le.2 ⟨by nlinarith [sq_nonneg b], by nlinarith [sq_nonneg b]⟩
      nlinarith
    have h4 : |b| * (|b| + L) ≤ 2 * (1 + L) * (b ^ 2 + 1) := by nlinarith [sq_nonneg (|b| - 1), mul_nonneg hL (sq_nonneg (|b| - 1)), mul_nonneg hL (sq_nonneg |b|)]
    calc _ ≤ 6 * |b| * (b ^ 2 + 1) / (b ^ 2 + 1) ^ 3 * (|b| + L) := by gcongr
      _ = 6 * (|b| * (|b| + L)) * (b ^ 2 + 1) / (b ^ 2 + 1) ^ 3 := by ring
      _ ≤ 6 * (2 * (1 + L) * (b ^ 2 + 1)) * (b ^ 2 + 1) / (b ^ 2 + 1) ^ 3 := by gcongr
      _ = _ := by field_simp; ring
  · have e : (1 + |b|) / (b ^ 2 + 1) = c ^ 2 * ((1 + |b|) / (b ^ 2 + 1)) + S0 ^ 2 * ((1 + |b|) / (b ^ 2 + 1)) := by rw [← add_mul, add_comm (c ^ 2), hsc, one_mul]
    have h5 : (1 + |b|) / (b ^ 2 + 1) ≤ 2 := by rw [div_le_iff₀ hr]; nlinarith [sq_nonneg (|b| - 1)]
    have h6 : c ^ 2 * ((1 + |b|) / (b ^ 2 + 1)) ≤ 2 * (1 + L) * (1 / u) := by
      have h7 : c ^ 2 * u ≤ |b| + L := by
        calc c ^ 2 * u = |c| * |u * c| := by rw [abs_mul, abs_of_pos hu, ← sq_abs c]; ring
          _ ≤ 1 * |u * c| := by gcongr
          _ ≤ _ := by linarith
      have h8 : (|b| + L) * (1 + |b|) ≤ 2 * (1 + L) * (b ^ 2 + 1) := by nlinarith [sq_nonneg (|b| - 1), mul_nonneg hL (sq_nonneg (|b| - 1)), mul_nonneg hL (sq_nonneg |b|)]
      rw [mul_one_div, le_div_iff₀ hu, ← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ hr]
      calc c ^ 2 * (1 + |b|) * u = (c ^ 2 * u) * (1 + |b|) := by ring
        _ ≤ (|b| + L) * (1 + |b|) := by gcongr
        _ ≤ _ := h8
    have h9 : S0 ^ 2 * ((1 + |b|) / (b ^ 2 + 1)) ≤ 2 * (1 + L) * S0 ^ 2 := by nlinarith [mul_nonneg hL (sq_nonneg S0), mul_le_mul_of_nonneg_left h5 (sq_nonneg S0)]
    rw [e]; linarith

end PrescribedMean.Right
