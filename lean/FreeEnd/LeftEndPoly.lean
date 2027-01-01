/-
The left end, part 10: the raising operators on polynomials. A function `ω(x) p(tanh x)` with `ω'/ω = a(tanh x)` has the derivative
`ω D p`, `D p = (1 - X²) p' + a p`; it is an eigenfunction of `-d²/dx² - (d² - 1/4) sech² x` for the value `-κ²` if
`D D p = (κ² - (d² - 1/4) (1 - X²)) p`. The step `R p = -D p + (d + 1/2) X p` goes from `d` to `d + 1`.
-/
import Mathlib

namespace FreeEnd.LeftEnd

open Polynomial

/-- The derivative on the polynomial factor. -/
noncomputable def dd (a p : ℝ[X]) : ℝ[X] := (1 - X ^ 2) * derivative p + a * p

/-- The eigenvalue equation for the parameter `d`. -/
def Eig (a : ℝ[X]) (κ d : ℝ) (p : ℝ[X]) : Prop := dd a (dd a p) = (C (κ ^ 2) - C (d ^ 2 - 1 / 4) * (1 - X ^ 2)) * p

/-- The raising step from `d` to `d + 1`. -/
noncomputable def rr (a : ℝ[X]) (d : ℝ) (p : ℝ[X]) : ℝ[X] := -dd a p + C (d + 1 / 2) * X * p

theorem dd_add (a p q : ℝ[X]) : dd a (p + q) = dd a p + dd a q := by simp only [dd, derivative_add]; ring

theorem dd_mul (a u p : ℝ[X]) : dd a (u * p) = (1 - X ^ 2) * derivative u * p + u * dd a p := by simp only [dd, derivative_mul]; ring

theorem dd_neg (a p : ℝ[X]) : dd a (-p) = -dd a p := by simp only [dd, derivative_neg]; ring

theorem dd_rr {a p : ℝ[X]} {κ d : ℝ} (h : Eig a κ d p) : dd a (rr a d p) =
    -((C (κ ^ 2) - C (d ^ 2 - 1 / 4) * (1 - X ^ 2)) * p) + ((1 - X ^ 2) * C (d + 1 / 2) * p + C (d + 1 / 2) * X * dd a p) := by
  rw [rr, dd_add, dd_neg, h, dd_mul]
  simp only [derivative_mul, derivative_C, derivative_X]; ring

theorem Eig.rr {a p : ℝ[X]} {κ d : ℝ} (h : Eig a κ d p) : Eig a κ (d + 1) (rr a d p) := by
  have h' := h
  unfold Eig at h' ⊢
  rw [dd_rr h, dd_add, dd_neg, dd_add, dd_mul, dd_mul, dd_mul (u := C (d + 1 / 2) * X), h', LeftEnd.rr]
  have e1 : ((d + 1) ^ 2 - 1 / 4 : ℝ) = (d ^ 2 - 1 / 4) + ((d + 1 / 2) + (d + 1 / 2)) := by ring
  have e2 : (d ^ 2 - 1 / 4 : ℝ) = (d + 1 / 2) * (d + 1 / 2) - (d + 1 / 2) := by ring
  rw [e1, e2]
  generalize d + 1 / 2 = μ
  generalize κ ^ 2 = k
  generalize dd a p = q
  simp only [derivative_mul, derivative_C, derivative_X, derivative_one, derivative_X_pow, map_add, map_sub, map_mul, map_natCast]
  norm_num
  ring

/-- Lowering after raising multiplies by a number. -/
theorem lower_rr {a p : ℝ[X]} {κ d : ℝ} (h : Eig a κ d p) :
    dd a (LeftEnd.rr a d p) + C (d + 1 / 2) * X * LeftEnd.rr a d p = C ((d + 1 / 2) ^ 2 - κ ^ 2) * p := by
  rw [dd_rr h, LeftEnd.rr]
  have e2 : (d ^ 2 - 1 / 4 : ℝ) = (d + 1 / 2) * (d + 1 / 2) - (d + 1 / 2) := by ring
  rw [e2]
  generalize d + 1 / 2 = μ
  simp only [map_sub, map_mul, map_pow]
  ring

theorem eval_rr_one {a p : ℝ[X]} {d : ℝ} : (LeftEnd.rr a d p).eval 1 = (d + 1 / 2 - a.eval 1) * p.eval 1 := by
  simp [LeftEnd.rr, dd]; ring

/-- The functions on the axis `x`: `sech^κ x · p(tanh x)`, `κ = j + 1/2`, from the parameter `j + 1` to `j + 1 + k`. -/
noncomputable def xp (j : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => LeftEnd.rr (-(C ((j : ℝ) + 1 / 2) * X)) (j + 1 + k) (xp j k)

theorem xp_eig (j k : ℕ) : Eig (-(C ((j : ℝ) + 1 / 2) * X)) (j + 1 / 2) (j + 1 + k) (xp j k) := by
  induction k with
  | zero =>
    have e : (((j : ℝ) + 1 + (0 : ℕ)) ^ 2 - 1 / 4) = (j + 1 / 2) * (j + 1 / 2) + (j + 1 / 2) := by push_cast; ring
    rw [Eig, e, xp]
    generalize (j : ℝ) + 1 / 2 = κ
    simp only [dd, derivative_one, derivative_mul, derivative_neg, derivative_C, derivative_X, map_pow, map_add, map_mul, derivative_zero, mul_zero]
    ring
  | succ k ih =>
    have := ih.rr
    rw [xp]
    convert this using 1
    push_cast; ring

theorem xp_one (j k : ℕ) : (xp j k).eval 1 ≠ 0 := by
  induction k with
  | zero => simp [xp]
  | succ k ih =>
    rw [xp, eval_rr_one]
    refine mul_ne_zero ?_ ih
    have h : (j : ℝ) + 1 + k + 1 / 2 - (-(C ((j : ℝ) + 1 / 2) * X)).eval 1 = 2 * j + k + 2 := by simp; ring
    rw [h]; positivity

/-- For a free wall: `e^{-κ y} · q(tanh y)`, from the parameter `1/2` to `1/2 + k`. -/
noncomputable def yp (j : ℕ) : ℕ → ℝ[X]
  | 0 => 1
  | k + 1 => LeftEnd.rr (-C ((j : ℝ) + 1 / 2)) (1 / 2 + k) (yp j k)

theorem yp_eig (j k : ℕ) : Eig (-C ((j : ℝ) + 1 / 2)) (j + 1 / 2) (1 / 2 + k) (yp j k) := by
  induction k with
  | zero =>
    have e : ((1 / 2 + ((0 : ℕ) : ℝ)) ^ 2 - 1 / 4) = 0 := by push_cast; ring
    rw [Eig, e, yp]
    generalize (j : ℝ) + 1 / 2 = κ
    simp [dd]; ring
  | succ k ih =>
    have := ih.rr
    rw [yp]
    convert this using 1
    push_cast; ring

theorem yp_one (j k : ℕ) : (yp j k).eval 1 ≠ 0 := by
  induction k with
  | zero => simp [yp]
  | succ k ih =>
    rw [yp, eval_rr_one]
    refine mul_ne_zero ?_ ih
    have h : (1 / 2 : ℝ) + k + 1 / 2 - (-C ((j : ℝ) + 1 / 2)).eval 1 = k + j + 3 / 2 := by simp; ring
    rw [h]; positivity

end FreeEnd.LeftEnd
