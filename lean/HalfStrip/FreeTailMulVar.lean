/-
The variation of the logarithmic mean at a point is at most a constant over `L² r`, where `r` is the distance to the critical frequencies.
-/
import HalfStrip.FreeTailMulDiff
import HalfStrip.FreeTailMulDouble

namespace HalfStrip.FreeTail.Mul

open MeasureTheory Set Filter
open scoped ENNReal

/-! ### Pointwise bounds -/

theorem norm_zeta_dist {b : ℝ} (hb : 0 ≤ b) (x : ℝ) : ‖zeta (4 * Real.pi * b) x‖ ^ 2 = 16 * Real.pi ^ 2 * (|(|x| - b)| * (|x| + b)) := by
  rw [norm_zeta_sq (by positivity)]
  have : (4 * Real.pi * x) ^ 2 - (4 * Real.pi * b) ^ 2 = 16 * Real.pi ^ 2 * ((|x| - b) * (|x| + b)) := by rw [mul_pow, ← sq_abs x]; ring
  rw [this, abs_mul (16 * Real.pi ^ 2), abs_mul (|x| - b), abs_of_pos (by positivity : 0 < 16 * Real.pi ^ 2), abs_of_nonneg (by positivity : 0 ≤ |x| + b)]

theorem dist_diff (b x y : ℝ) : |(|x| - b)| ≤ |(|y| - b)| + |x - y| := by
  have h1 := abs_add_le (|y| - b) (|x| - |y|)
  have h2 := abs_abs_sub_abs_le x y
  rw [show |y| - b + (|x| - |y|) = |x| - b by ring] at h1
  linarith

theorem dist_le (b x : ℝ) (hb : 0 ≤ b) : |(|x| - b)| ≤ |x| + b := by
  rw [abs_le]; constructor <;> linarith [abs_nonneg x]

theorem ratio_one {b x y : ℝ} (hb : 0 ≤ b) (hy : 0 < |(|y| - b)|) (ht : |(|y| - b)| ≤ 2 * |x - y|) :
    ‖zeta (4 * Real.pi * b) x‖ / ‖zeta (4 * Real.pi * b) y‖ ≤ 3 * |x - y| / |(|y| - b)| := by
  have e1 := norm_zeta_dist hb x
  have e2 := norm_zeta_dist hb y
  have hsum := hy.trans_le (dist_le b y hb)
  have hpos : 0 < ‖zeta (4 * Real.pi * b) y‖ := by
    refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
    rw [← h] at e2
    have : 0 < 16 * Real.pi ^ 2 * (|(|y| - b)| * (|y| + b)) := by positivity
    linarith
  have d := dist_diff b x y
  have d2 : |x| ≤ |y| + |x - y| := by linarith [abs_sub_abs_le_abs_sub x y]
  have d3 := dist_le b y hb
  rw [div_le_div_iff₀ hpos hy]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, e1, e2]
  set r := |(|y| - b)|
  set r' := |(|x| - b)|
  set t := |x - y|
  have t0 : 0 ≤ t := abs_nonneg _
  have r0 : 0 ≤ r' := abs_nonneg _
  have f1 : (|x| + b) * r ≤ (|y| + b) * (3 * t) := by nlinarith
  have f2 : r' * ((|x| + b) * r) ≤ 3 * t * ((|y| + b) * (3 * t)) := by gcongr; linarith
  have := mul_le_mul_of_nonneg_left f2 (by positivity : 0 ≤ 16 * Real.pi ^ 2 * r)
  linarith

theorem zeta_pos {b x : ℝ} (hb : 0 ≤ b) (hx : 0 < |(|x| - b)|) : 0 < ‖zeta (4 * Real.pi * b) x‖ := by
  have hsum := hx.trans_le (dist_le b x hb)
  refine lt_of_le_of_ne (norm_nonneg _) fun h => ?_
  have e2 := norm_zeta_dist hb x
  rw [← h] at e2
  have : 0 < 16 * Real.pi ^ 2 * (|(|x| - b)| * (|x| + b)) := by positivity
  linarith

theorem ratio_two {b x y : ℝ} (hb : 0 ≤ b) (hx : 0 < |(|x| - b)|) :
    ‖zeta (4 * Real.pi * b) y‖ / ‖zeta (4 * Real.pi * b) x‖ ≤ 1 + |(|y| - b)| / |(|x| - b)| := by
  have e1 := norm_zeta_dist hb x
  have e2 := norm_zeta_dist hb y
  have hpos := zeta_pos hb hx
  have d3 := dist_le b x hb
  have d4 : |y| + b ≤ |x| + b + |(|y| - b)| + |(|x| - b)| := by
    linarith [le_abs_self (|y| - b), neg_le_abs (|x| - b)]
  rw [one_add_div hx.ne', div_le_div_iff₀ hpos hx]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, mul_pow, e1, e2]
  set r := |(|y| - b)|
  set r' := |(|x| - b)|
  have r0 : 0 ≤ r := abs_nonneg _
  have f0 : r * r' * (|y| + b) ≤ r * r' * (|x| + b + r + r') := by gcongr
  have f1 : r * r' * (|y| + b) ≤ (r' + r) ^ 2 * (|x| + b) := by
    nlinarith [mul_le_mul_of_nonneg_left d3 (by positivity : 0 ≤ r * (r + r')), mul_nonneg r0 r0, mul_nonneg (mul_nonneg r0 hx.le) (hx.le.trans d3), mul_nonneg (mul_nonneg hx.le hx.le) (hx.le.trans d3)]
  have := mul_le_mul_of_nonneg_left f1 (by positivity : 0 ≤ 16 * Real.pi ^ 2 * r')
  linarith

/-- Close points. -/
theorem near_bound {L b x y : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (ht : 2 * |x - y| < |(|y| - b)|) :
    L * ‖meanSym L (4 * Real.pi * b) x - meanSym L (4 * Real.pi * b) y‖ ≤ 36 * |x - y| / |(|y| - b)| := by
  have hpi := Real.pi_pos
  have t0 : 0 ≤ |x - y| := abs_nonneg _
  have hy : 0 < |(|y| - b)| := by linarith
  have hYp := zeta_pos hb hy
  have hsum := hy.trans_le (dist_le b y hb)
  have d := dist_diff b y x
  rw [abs_sub_comm y x] at d
  have d2 : |x| ≤ |y| + |x - y| := by linarith [abs_sub_abs_le_abs_sub x y]
  have d2' : |y| ≤ |x| + |x - y| := by linarith [abs_sub_abs_le_abs_sub y x, abs_sub_comm x y]
  have d3 := dist_le b y hb
  have hp : Piece (4 * Real.pi * b) x y := by
    have q := abs_le.1 (le_refl |x - y|)
    have h4 : 0 < 4 * Real.pi := by positivity
    rcases le_total |y| b with h | h
    · rw [abs_of_nonpos (by linarith : |y| - b ≤ 0)] at ht
      left
      rw [abs_mul (4 * Real.pi) x, abs_mul (4 * Real.pi) y, abs_of_pos h4]
      constructor <;> gcongr
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ |y| - b)] at ht
      right
      rcases le_total 0 y with h0 | h0
      · left
        rw [abs_of_nonneg h0] at h ht
        constructor <;> gcongr
        linarith
      · right
        rw [abs_of_nonpos h0] at h ht
        rw [← mul_neg]
        constructor <;> gcongr <;> linarith
  have e1 := norm_zeta_dist hb x
  have e2 := norm_zeta_dist hb y
  have hs := zeta_sub (by positivity) hp
  have hm : ‖zeta (4 * Real.pi * b) y‖ / 2 ≤ ‖zeta (4 * Real.pi * b) x‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [div_pow, e1, e2]
    have : |(|y| - b)| / 2 * ((|y| + b) / 2) ≤ |(|x| - b)| * (|x| + b) := by gcongr <;> linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 16 * Real.pi ^ 2)
    linarith
  refine (mean_near hL (half_pos hYp) hm (by linarith)).trans ?_
  set D := ‖zeta (4 * Real.pi * b) x - zeta (4 * Real.pi * b) y‖
  set a := ‖zeta (4 * Real.pi * b) y‖
  set r := |(|y| - b)|
  set t := |x - y|
  have hD : D * a ≤ 16 * Real.pi ^ 2 * (t * (3 * (|y| + b))) := by
    refine le_trans (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (zeta (4 * Real.pi * b) x)]) (norm_nonneg _)) (hs.trans ?_)
    gcongr; linarith
  rw [div_le_div_iff₀ (half_pos hYp) hy]
  refine le_of_mul_le_mul_right ?_ hYp
  have := mul_le_mul_of_nonneg_right hD hy.le
  nlinarith

/-- Distant points. -/
theorem far_bound {L b x y : ℝ} (hL : 0 < L) (hb : 0 ≤ b) (hy : 0 < |(|y| - b)|) (hx : 0 < |(|x| - b)|) (ht : |(|y| - b)| ≤ 2 * |x - y|) :
    (L * ‖meanSym L (4 * Real.pi * b) x - meanSym L (4 * Real.pi * b) y‖) ^ 2 ≤
      96 ^ 2 * (4 * √(|x - y| / |(|y| - b)|) + 2 * √(|(|y| - b)| / |(|x| - b)|)) := by
  have hX := zeta_pos hb hx
  have hY := zeta_pos hb hy
  have h := mean_far hL hX hY
  have r1 := ratio_one hb hy ht
  have r2 := ratio_two (y := y) hb hx
  set r := |(|y| - b)|
  set r' := |(|x| - b)|
  set t := |x - y|
  have h2 : 1 ≤ 2 * (t / r) := by rw [mul_div_assoc', le_div_iff₀ hy]; linarith
  refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
  rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have h3 : 0 ≤ t / r := by positivity
  have h4 : 0 ≤ r / r' := by positivity
  rw [mul_div_assoc] at r1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have s1 := Real.sq_sqrt h3
  have s2 := Real.sq_sqrt h4
  nlinarith [mul_nonneg (Real.sqrt_nonneg (t / r)) (Real.sqrt_nonneg (r / r'))]

/-- The dependence on the distance of `x` splits into the two critical frequencies. -/
theorem split_root {b x y : ℝ} (hx : 0 < |(|x| - b)|) (ht : |(|y| - b)| ≤ 2 * |x - y|) (hy : 0 < |(|y| - b)|) :
    √(|(|y| - b)| / |(|x| - b)|) ≤ 2 * √(|x - y| / |(|y| - b)|)
      + ((if |x - b| ≤ |(|y| - b)| then √(|(|y| - b)| / |x - b|) else 0) + (if |x + b| ≤ |(|y| - b)| then √(|(|y| - b)| / |x + b|) else 0)) := by
  have key : ∀ s : ℝ, 0 < s → √(|(|y| - b)| / s) ≤ 2 * √(|x - y| / |(|y| - b)|) + (if s ≤ |(|y| - b)| then √(|(|y| - b)| / s) else 0) := by
    intro s hs
    split_ifs with h
    · linarith [Real.sqrt_nonneg (|x - y| / |(|y| - b)|)]
    · push Not at h
      rw [add_zero]
      have h1 : √(|(|y| - b)| / s) ≤ 1 := Real.sqrt_le_one.2 (div_le_one_of_le₀ h.le hs.le)
      have h2 : 1 / 2 ≤ √(|x - y| / |(|y| - b)|) := by
        refine Real.le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ hy]; linarith
      linarith
  have n1 : ∀ s : ℝ, 0 ≤ (if s ≤ |(|y| - b)| then √(|(|y| - b)| / s) else 0) := fun s => by split_ifs <;> positivity
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h] at hx ⊢
    linarith [key _ hx, n1 |x + b|]
  · have e : |(|x| - b)| = |x + b| := by rw [abs_of_nonpos h, ← abs_neg]; congr 1; ring
    rw [e] at hx ⊢
    linarith [key _ hx, n1 |x - b|]

end HalfStrip.FreeTail.Mul
