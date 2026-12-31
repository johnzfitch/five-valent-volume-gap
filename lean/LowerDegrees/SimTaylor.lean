/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4.2: the finite differences of the profile
`n^{-1/2} φ(l/n)` for a polynomial `φ`, with uniform remainders.
-/
import Mathlib

namespace LowerDegrees

open Finset Polynomial

/-- `f(t) = 1 + a t + b t² + O(t³)` on `|t| ≤ 1/2`. -/
def SimExp (f : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, |t| ≤ 1 / 2 → |f t - (1 + a * t + b * t ^ 2)| ≤ C * |t| ^ 3

theorem SimExp.mul {f g : ℝ → ℝ} {a b c d : ℝ} (hf : SimExp f a b) (hg : SimExp g c d) :
    SimExp (fun t => f t * g t) (a + c) (b + a * c + d) := by
  obtain ⟨C, hC, hf⟩ := hf
  obtain ⟨D, hD, hg⟩ := hg
  refine ⟨C * (1 + |c| + |d| + D) + (1 + |a| + |b|) * D + (|a * d + b * c| + |b * d|),
    by positivity, fun t ht => ?_⟩
  have t0 := abs_nonneg t
  have t1 : |t| ≤ 1 := by linarith
  have t2 : |t| ^ 2 ≤ 1 := pow_le_one₀ t0 t1
  have t3 : |t| ^ 3 ≤ 1 := pow_le_one₀ t0 t1
  have b1 : ∀ p q : ℝ, |1 + p * t + q * t ^ 2| ≤ 1 + |p| + |q| := by
    intro p q
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (by simp) ?_)) ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) t1
    · rw [abs_mul, abs_pow]; exact mul_le_of_le_one_right (abs_nonneg _) t2
  have bg : |g t| ≤ 1 + |c| + |d| + D := by
    have := abs_add_le (g t - (1 + c * t + d * t ^ 2)) (1 + c * t + d * t ^ 2)
    rw [sub_add_cancel] at this
    have h2 := (hg t ht).trans (mul_le_of_le_one_right hD t3)
    linarith [b1 c d]
  have e : f t * g t - (1 + (a + c) * t + (b + a * c + d) * t ^ 2) =
      (f t - (1 + a * t + b * t ^ 2)) * g t + (1 + a * t + b * t ^ 2) * (g t - (1 + c * t + d * t ^ 2)) +
        (a * d + b * c + b * d * t) * t ^ 3 := by ring
  rw [e]
  have h1 : |(f t - (1 + a * t + b * t ^ 2)) * g t| ≤ C * |t| ^ 3 * (1 + |c| + |d| + D) := by
    rw [abs_mul]; exact mul_le_mul (hf t ht) bg (abs_nonneg _) (by positivity)
  have h2 : |(1 + a * t + b * t ^ 2) * (g t - (1 + c * t + d * t ^ 2))| ≤
      (1 + |a| + |b|) * (D * |t| ^ 3) := by
    rw [abs_mul]; exact mul_le_mul (b1 a b) (hg t ht) (abs_nonneg _) (by positivity)
  have h3 : |(a * d + b * c + b * d * t) * t ^ 3| ≤ (|a * d + b * c| + |b * d|) * |t| ^ 3 := by
    rw [abs_mul, abs_pow]
    refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (add_le_add le_rfl ?_)) (by positivity)
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) t1
  have := abs_add_le ((f t - (1 + a * t + b * t ^ 2)) * g t +
    (1 + a * t + b * t ^ 2) * (g t - (1 + c * t + d * t ^ 2))) ((a * d + b * c + b * d * t) * t ^ 3)
  have := abs_add_le ((f t - (1 + a * t + b * t ^ 2)) * g t)
    ((1 + a * t + b * t ^ 2) * (g t - (1 + c * t + d * t ^ 2)))
  nlinarith

theorem simExp_inv : SimExp (fun t => 1 / (1 + t)) (-1) 1 := by
  refine ⟨2, by norm_num, fun t ht => ?_⟩
  have := abs_le.1 ht
  have h : 0 < 1 + t := by linarith
  have e : 1 / (1 + t) - (1 + -1 * t + 1 * t ^ 2) = -t ^ 3 / (1 + t) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_pow, abs_of_pos h, div_le_iff₀ h]
  nlinarith [pow_nonneg (abs_nonneg t) 3]

theorem simExp_sqrt : SimExp (fun t => 1 / √(1 + t)) (-1 / 2) (3 / 8) := by
  refine ⟨4, by norm_num, fun t ht => ?_⟩
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  have h : 0 < 1 + t := by linarith
  set s := √(1 + t)
  have s0 : 0 < s := Real.sqrt_pos.2 h
  have ss : s ^ 2 = 1 + t := Real.sq_sqrt h.le
  set q := 1 + -1 / 2 * t + 3 / 8 * t ^ 2 with hq
  have q0 : 0 < q := by rw [hq]; nlinarith [sq_nonneg t]
  have s1 : 1 / 2 ≤ s := by nlinarith
  have e : 1 / s - q = (1 - q ^ 2 * (1 + t)) / (s * (1 + q * s)) := by
    rw [← ss]; field_simp; ring
  have e2 : 1 - q ^ 2 * (1 + t) = -(t ^ 3 * (5 / 8 - 15 / 64 * t + 9 / 64 * t ^ 2)) := by rw [hq]; ring
  have t22 : t ^ 2 ≤ 1 / 4 := by nlinarith
  rw [e, e2, abs_div, abs_neg, abs_mul, abs_pow, abs_of_pos (by positivity : 0 < s * (1 + q * s)),
    div_le_iff₀ (by positivity)]
  have h1 : |5 / 8 - 15 / 64 * t + 9 / 64 * t ^ 2| ≤ 1 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
  have h2 : 1 / 2 ≤ s * (1 + q * s) := by nlinarith [mul_pos q0 (mul_pos s0 s0)]
  have h3 := pow_nonneg (abs_nonneg t) 3
  calc |t| ^ 3 * _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left h1 h3
    _ ≤ 4 * |t| ^ 3 * (1 / 2) := by linarith
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- `α = -1/2 - k`. -/
theorem simExp_pow (k : ℕ) : SimExp (fun t => 1 / √(1 + t) * (1 / (1 + t)) ^ k) (-(k + 1 / 2))
    ((k + 1 / 2) * (k + 3 / 2) / 2) := by
  induction k with
  | zero =>
    convert simExp_sqrt using 1
    · ext t; simp
    · norm_num
    · norm_num
  | succ k ih =>
    convert ih.mul simExp_inv using 1
    · ext t; rw [pow_succ]; ring
    · push_cast; ring
    · push_cast; ring

theorem simPow_taylor (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |x| ≤ 1 → |h| ≤ 1 →
    |(x + h) ^ k - x ^ k - k * h * x ^ (k - 1)| ≤ C * h ^ 2 := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ k ih =>
    obtain ⟨C, hC, ih⟩ := ih
    refine ⟨2 * C + k, by positivity, fun x h hx hh => ?_⟩
    have e : (x + h) ^ (k + 1) - x ^ (k + 1) - (k + 1 : ℕ) * h * x ^ (k + 1 - 1) =
        (x + h) * ((x + h) ^ k - x ^ k - k * h * x ^ (k - 1)) + k * h ^ 2 * x ^ (k - 1) := by
      rcases k with _ | k
      · simp
      · simp only [Nat.add_sub_cancel]; push_cast; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have h1 : |x + h| ≤ 2 := (abs_add_le _ _).trans (by linarith)
    have h2 : |(k : ℝ) * h ^ 2 * x ^ (k - 1)| ≤ k * h ^ 2 := by
      rw [abs_mul, abs_pow x, abs_of_nonneg (by positivity : 0 ≤ (k : ℝ) * h ^ 2)]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) hx)
    have h3 : |(x + h) * ((x + h) ^ k - x ^ k - k * h * x ^ (k - 1))| ≤ 2 * (C * h ^ 2) := by
      rw [abs_mul]; exact mul_le_mul h1 (ih x h hx hh) (abs_nonneg _) (by norm_num)
    linarith

/-- First-order Taylor formula for a polynomial, uniformly on `|x| ≤ 1`, `|h| ≤ 1`. -/
theorem simPoly_taylor (P : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |x| ≤ 1 → |h| ≤ 1 →
    |P.eval (x + h) - P.eval x - h * P.derivative.eval x| ≤ C * h ^ 2 := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC, hp⟩ := hp
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨C + D, by positivity, fun x h hx hh => ?_⟩
    simp only [eval_add, derivative_add]
    have := abs_add_le (p.eval (x + h) - p.eval x - h * p.derivative.eval x)
      (q.eval (x + h) - q.eval x - h * q.derivative.eval x)
    refine le_trans (le_of_eq (congrArg _ (by ring))) (this.trans ?_)
    linarith [hp x h hx hh, hq x h hx hh]
  | monomial k c =>
    obtain ⟨C, hC, h1⟩ := simPow_taylor k
    refine ⟨|c| * C, by positivity, fun x h hx hh => ?_⟩
    simp only [eval_monomial, derivative_monomial]
    have := mul_le_mul_of_nonneg_left (h1 x h hx hh) (abs_nonneg c)
    rw [← abs_mul] at this
    refine le_trans (le_of_eq (congrArg _ (by ring))) (this.trans (le_of_eq (by ring)))

theorem simPoly_bound (P : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x| ≤ 4 → |P.eval x| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-4 : ℝ)) (b := 4)).exists_bound_of_continuousOn
    P.continuous.continuousOn
  exact ⟨|C|, abs_nonneg _, fun x hx => (hC x (abs_le.1 hx)).trans (le_abs_self _)⟩

theorem simPoly_lip (P : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x h : ℝ, |x| ≤ 1 → |h| ≤ 1 →
    |P.eval (x + h) - P.eval x| ≤ C * |h| := by
  obtain ⟨C, hC, h1⟩ := simPoly_taylor P
  obtain ⟨D, hD, h2⟩ := simPoly_bound P.derivative
  refine ⟨C + D, by positivity, fun x h hx hh => ?_⟩
  have := abs_add_le (P.eval (x + h) - P.eval x - h * P.derivative.eval x) (h * P.derivative.eval x)
  rw [sub_add_cancel, abs_mul h] at this
  have h3 := mul_le_mul_of_nonneg_left (h2 x (by linarith)) (abs_nonneg h)
  have h4 := h1 x h hx hh
  have h5 : h ^ 2 ≤ |h| := by rw [← sq_abs]; nlinarith [abs_nonneg h]
  nlinarith

/-- `(y² + y) φ'' + (3y + 3/2) φ' + (3/4) φ`: the second difference of the profile at frozen links. -/
noncomputable def simG (φ : ℝ[X]) : ℝ[X] :=
  (X ^ 2 + X) * φ.derivative.derivative + (3 * X + C (3 / 2)) * φ.derivative + C (3 / 4) * φ

/-- The second difference of the profile `n^{-1/2} φ(l/n)`, `v = 1/n`, `y = l/n`. -/
theorem simPoly_second (φ : ℝ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v y : ℝ, 0 ≤ v → v ≤ 1 / 2 → 0 ≤ y → y ≤ 1 →
    |1 / √(1 - v) * φ.eval (y / (1 - v)) - φ.eval y + 1 / √(1 + v) * φ.eval ((y - v) / (1 + v)) -
      φ.eval (y - v) - v ^ 2 * (simG φ).eval y| ≤ K * v ^ 3 := by
  induction φ using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨C, hC, hp⟩ := hp
    obtain ⟨D, hD, hq⟩ := hq
    refine ⟨C + D, by positivity, fun v y h1 h2 h3 h4 => ?_⟩
    have a1 := hp v y h1 h2 h3 h4
    have a2 := hq v y h1 h2 h3 h4
    have := (abs_add_le _ _).trans (add_le_add a1 a2)
    refine le_trans (le_of_eq (congrArg _ ?_)) (this.trans (le_of_eq (by ring)))
    simp only [simG, eval_add, derivative_add, eval_mul]; ring
  | monomial k c =>
    obtain ⟨C, hC, h1⟩ := simPow_taylor k
    obtain ⟨D, hD, h2⟩ := simExp_pow k
    set α : ℝ := -(k + 1 / 2) with hα
    set β : ℝ := (k + 1 / 2) * (k + 3 / 2) / 2 with hβ
    refine ⟨|c| * (2 * D + (|α| + |β|) * C + |β| * k), by positivity, fun v y v0 v1 y0 y1 => ?_⟩
    have em := h2 (-v) (by rw [abs_neg, abs_of_nonneg v0]; exact v1)
    have ep := h2 v (by rw [abs_of_nonneg v0]; exact v1)
    have ey := h1 y (-v) (by rw [abs_of_nonneg y0]; exact y1) (by rw [abs_neg, abs_of_nonneg v0]; linarith)
    simp only at em ep
    rw [abs_neg, abs_of_nonneg v0, ← sub_eq_add_neg] at em
    rw [abs_of_nonneg v0] at ep
    rw [← sub_eq_add_neg, neg_sq] at ey
    set Em := 1 / √(1 - v) * (1 / (1 - v)) ^ k - (1 + α * -v + β * (-v) ^ 2) with hEm
    set Ep := 1 / √(1 + v) * (1 / (1 + v)) ^ k - (1 + α * v + β * v ^ 2) with hEp
    set ρ := (y - v) ^ k - y ^ k - k * -v * y ^ (k - 1) with hρ
    have eG : (simG (monomial k c)).eval y = c * (2 * β * y ^ k - k * α * y ^ (k - 1)) := by
      simp only [simG, eval_add, eval_mul, eval_monomial, derivative_monomial, eval_pow, eval_X, eval_C,
        eval_ofNat]
      rcases k with _ | _ | k
      · simp [hβ]; ring
      · simp [hβ, hα]; ring
      · simp only [Nat.add_sub_cancel, hβ, hα]; push_cast; ring
    have e : 1 / √(1 - v) * (monomial k c).eval (y / (1 - v)) - (monomial k c).eval y +
        1 / √(1 + v) * (monomial k c).eval ((y - v) / (1 + v)) - (monomial k c).eval (y - v) -
        v ^ 2 * (simG (monomial k c)).eval y =
        c * (y ^ k * Em + (y - v) ^ k * Ep + (α * v + β * v ^ 2) * ρ - β * k * y ^ (k - 1) * v ^ 3) := by
      rw [eG]
      simp only [eval_monomial, div_eq_mul_one_div y, div_eq_mul_one_div (y - v), mul_pow]
      have q1 : 1 / √(1 - v) * (1 / (1 - v)) ^ k = Em + (1 + α * -v + β * (-v) ^ 2) := by rw [hEm]; ring
      have q2 : 1 / √(1 + v) * (1 / (1 + v)) ^ k = Ep + (1 + α * v + β * v ^ 2) := by rw [hEp]; ring
      have q3 : 1 / √(1 - v) * (c * (y ^ k * (1 / (1 - v)) ^ k)) =
        c * y ^ k * (1 / √(1 - v) * (1 / (1 - v)) ^ k) := by ring
      have q4 : 1 / √(1 + v) * (c * ((y - v) ^ k * (1 / (1 + v)) ^ k)) =
        c * (y - v) ^ k * (1 / √(1 + v) * (1 / (1 + v)) ^ k) := by ring
      have q5 : (y - v) ^ k = ρ + y ^ k + k * -v * y ^ (k - 1) := by rw [hρ]; ring
      rw [q3, q4, q1, q2, q5]; ring
    rw [e, abs_mul, mul_assoc |c|]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg c)
    have v3 : 0 ≤ v ^ 3 := by positivity
    have b1 : |y ^ k * Em| ≤ D * v ^ 3 := by
      rw [abs_mul, abs_pow, abs_of_nonneg y0]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ y0 y1)).trans em
    have b2 : |(y - v) ^ k * Ep| ≤ D * v ^ 3 := by
      rw [abs_mul, abs_pow]
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _)
        (abs_le.2 ⟨by linarith, by linarith⟩))).trans ep
    have b3 : |(α * v + β * v ^ 2) * ρ| ≤ (|α| + |β|) * v * (C * v ^ 2) := by
      rw [abs_mul]
      refine mul_le_mul ?_ ey (abs_nonneg _) (by positivity)
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg v0, abs_of_nonneg (sq_nonneg v)]
      have : v ^ 2 ≤ v := by nlinarith
      nlinarith [abs_nonneg β, mul_le_mul_of_nonneg_left this (abs_nonneg β)]
    have b4 : |β * k * y ^ (k - 1) * v ^ 3| ≤ |β| * k * v ^ 3 := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg v3, abs_pow, abs_of_nonneg y0, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_right
        (mul_le_of_le_one_right (by positivity) (pow_le_one₀ y0 y1)) v3
    have c1 := abs_sub (y ^ k * Em + (y - v) ^ k * Ep + (α * v + β * v ^ 2) * ρ)
      (β * k * y ^ (k - 1) * v ^ 3)
    have c2 := abs_add_le (y ^ k * Em + (y - v) ^ k * Ep) ((α * v + β * v ^ 2) * ρ)
    have c3 := abs_add_le (y ^ k * Em) ((y - v) ^ k * Ep)
    calc _ ≤ D * v ^ 3 + D * v ^ 3 + (|α| + |β|) * v * (C * v ^ 2) + |β| * k * v ^ 3 := by linarith
      _ = _ := by ring

/-- First-order bound: a small move of the scale and of the argument. -/
theorem simPoly_first (φ : ℝ[X]) : ∃ K : ℝ, 0 ≤ K ∧ ∀ v t c y : ℝ, 0 ≤ v → v ≤ 1 / 2 → |t| ≤ v → |c| ≤ v →
    0 ≤ y → y ≤ 1 → |1 / √(1 + t) * φ.eval ((y + c) / (1 + t)) - φ.eval y| ≤ K * v := by
  obtain ⟨L, hL, h1⟩ := simPoly_lip φ
  obtain ⟨B, hB, h2⟩ := simPoly_bound φ
  obtain ⟨D, hD, h3⟩ := simExp_sqrt
  refine ⟨(D + 1) * B + 4 * L + 12 * B, by positivity, fun v t c y v0 v1 ht hc y0 y1 => ?_⟩
  obtain ⟨t1, t2⟩ := abs_le.1 (ht.trans v1)
  have h : 0 < 1 + t := by linarith
  have e : (y + c) / (1 + t) = y + (c - y * t) / (1 + t) := by field_simp; ring
  have hh : |(c - y * t) / (1 + t)| ≤ 4 * v := by
    rw [abs_div, abs_of_pos h, div_le_iff₀ h]
    have := abs_sub c (y * t)
    rw [abs_mul, abs_of_nonneg y0] at this
    nlinarith [abs_nonneg t]
  have hz : |(y + c) / (1 + t)| ≤ 4 := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg y0]; linarith
  have hb := h2 _ hz
  have hs : |1 / √(1 + t) - 1| ≤ (D + 1) * v := by
    have a := h3 t (ht.trans v1)
    have a2 := abs_add_le (1 / √(1 + t) - (1 + -1 / 2 * t + 3 / 8 * t ^ 2)) (-1 / 2 * t + 3 / 8 * t ^ 2)
    have e2 : 1 / √(1 + t) - (1 + -1 / 2 * t + 3 / 8 * t ^ 2) + (-1 / 2 * t + 3 / 8 * t ^ 2) =
      1 / √(1 + t) - 1 := by ring
    rw [e2] at a2
    have a3 : |-1 / 2 * t + 3 / 8 * t ^ 2| ≤ |t| := by
      have : -1 / 2 * t + 3 / 8 * t ^ 2 = t * (-1 / 2 + 3 / 8 * t) := by ring
      rw [this, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
    have a4 : |t| ^ 3 ≤ |t| := by
      have : |t| ≤ 1 := by linarith
      have h0 := abs_nonneg t
      calc |t| ^ 3 = |t| * |t| ^ 2 := by ring
        _ ≤ |t| * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ h0 this) h0
        _ = |t| := mul_one _
    nlinarith
  have hl : |φ.eval ((y + c) / (1 + t)) - φ.eval y| ≤ (4 * L + 8 * B) * v := by
    rcases le_total v (1 / 4) with hv | hv
    · have := h1 y ((c - y * t) / (1 + t)) (by rw [abs_of_nonneg y0]; exact y1) (by linarith)
      rw [← e] at this
      nlinarith [mul_le_mul_of_nonneg_left hh hL, mul_nonneg hB v0]
    · have := abs_sub (φ.eval ((y + c) / (1 + t))) (φ.eval y)
      have := h2 y (by rw [abs_of_nonneg y0]; linarith)
      nlinarith [mul_nonneg hL v0]
  have e3 : 1 / √(1 + t) * φ.eval ((y + c) / (1 + t)) - φ.eval y =
    (1 / √(1 + t) - 1) * φ.eval ((y + c) / (1 + t)) + (φ.eval ((y + c) / (1 + t)) - φ.eval y) := by ring
  rw [e3]
  refine (abs_add_le _ _).trans ?_
  have : |(1 / √(1 + t) - 1) * φ.eval ((y + c) / (1 + t))| ≤ (D + 1) * v * B := by
    rw [abs_mul]; exact mul_le_mul hs hb (abs_nonneg _) (by positivity)
  nlinarith [mul_nonneg hB v0]

end LowerDegrees
