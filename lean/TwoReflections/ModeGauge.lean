/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the left: the gauge factor between the rational gauge of `LeftGrid.lean` and the grid, its steps
from row to row, and its size.
-/
import TwoReflections.ModeLink

namespace TwoReflections.Mode

open Finset Real

/-- `x (x + 1) ⋯ (x + r - 1)`. -/
def asc (r : ℕ) (x : ℝ) : ℝ := ∏ j ∈ range r, (x + j)

lemma asc_pos {r : ℕ} {x : ℝ} (h : 0 < x) : 0 < asc r x := prod_pos fun j _ => by positivity

lemma asc_step (r : ℕ) (x : ℝ) : asc r (x + 1) * x = asc r x * (x + r) := by
  have h1 : asc (r + 1) x = asc r x * (x + r) := prod_range_succ _ _
  have h2 : asc (r + 1) x = asc r (x + 1) * x := by
    unfold asc
    rw [prod_range_succ', Nat.cast_zero, add_zero]
    congr 1
    exact prod_congr rfl fun j _ => by push_cast; ring
  rw [← h1, h2]

/-- The square of the gauge factor at the site `(l, t)`. -/
noncomputable def gsq (S a dn : ℕ) (l t : ℝ) : ℝ :=
  (l + t + 1) / 2 * ((2 * l + 1) * (2 * t + 1)) * (asc dn (t - dn / 2 + 1) * asc (S + 1) (l + t - S / 2 + 1)) / asc (2 * a) (l - a + 1)

/-- The square of the step of the gauge factor. -/
noncomputable def rho (c L U J : ℝ) : ℝ := (L + c) / (L - c) * ((2 * L + 1) / (2 * L - 1)) * ((U + J + 1) / (U - J)) * ((U + 1) / U)

section

variable {S a dn : ℕ} {l t : ℝ}

lemma gsq_pos (hl : (a : ℝ) ≤ l) (ht : (dn : ℝ) / 2 ≤ t) (hu : (S : ℝ) / 2 ≤ l + t) : 0 < gsq S a dn l t := by
  have h1 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have h3 := asc_pos (r := dn) (show 0 < t - dn / 2 + 1 by linarith)
  have h4 := asc_pos (r := S + 1) (show 0 < l + t - S / 2 + 1 by linarith)
  have h5 := asc_pos (r := 2 * a) (show 0 < l - a + 1 by linarith)
  have h6 : 0 < l + t + 1 := by linarith
  have h7 : 0 < 2 * l + 1 := by linarith
  have h8 : 0 < 2 * t + 1 := by linarith
  unfold gsq
  positivity

lemma gsq_left (hl : (a : ℝ) ≤ l) (ht : (dn : ℝ) / 2 ≤ t) (hu : (S : ℝ) / 2 ≤ l + t) :
    gsq S a dn (l + 1) t = rho (-a) (l + 1) (l + t + 1) (S / 2) * gsq S a dn l t := by
  have h1 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have h4 := asc_step (S + 1) (l + t - S / 2 + 1)
  have h5 := asc_step (2 * a) (l - a + 1)
  have p5 := asc_pos (r := 2 * a) (show 0 < l - a + 1 by linarith)
  have p6 := asc_pos (r := 2 * a) (show 0 < l - a + 1 + 1 by linarith)
  have q1 : 0 < l - a + 1 := by linarith
  have q2 : 0 < l + t - S / 2 + 1 := by linarith
  have q3 : 0 < l + a + 1 := by linarith
  have e4 : asc (S + 1) (l + t - S / 2 + 1 + 1) = asc (S + 1) (l + t - S / 2 + 1) * (l + t + S / 2 + 2) / (l + t - S / 2 + 1) := by
    rw [eq_div_iff q2.ne', h4]; push_cast; ring
  have e5 : asc (2 * a) (l - a + 1 + 1) = asc (2 * a) (l - a + 1) * (l + a + 1) / (l - a + 1) := by
    rw [eq_div_iff q1.ne', h5]; push_cast; ring
  unfold gsq rho
  rw [show l + 1 + t - S / 2 + 1 = l + t - S / 2 + 1 + 1 by ring, show l + 1 - a + 1 = l - a + 1 + 1 by ring, e4, e5,
    show l + 1 - -(a : ℝ) = l + a + 1 by ring, show l + 1 + -(a : ℝ) = l - a + 1 by ring, show 2 * (l + 1) - 1 = 2 * l + 1 by ring,
    show l + t + 1 - (S : ℝ) / 2 = l + t - S / 2 + 1 by ring]
  have q4 : l * 2 + 1 ≠ 0 := by linarith
  have q5 : l + t + 1 ≠ 0 := by linarith
  generalize asc (2 * a) (l - a + 1) = A at *
  generalize asc (S + 1) (l + t - S / 2 + 1) = B at *
  generalize asc dn (t - dn / 2 + 1) = E at *
  have q6 := q1.ne'
  have q7 := q2.ne'
  generalize e : l + t - S / 2 + 1 = Q at *
  generalize e' : l - a + 1 = Q' at *
  have q8 := p5.ne'
  have q9 := q3.ne'
  field_simp
  ring

lemma gsq_right (hl : (a : ℝ) ≤ l) (ht : (dn : ℝ) / 2 ≤ t) (hu : (S : ℝ) / 2 ≤ l + t) :
    gsq S a dn l (t + 1) = rho (dn / 2) (t + 1) (l + t + 1) (S / 2) * gsq S a dn l t := by
  have h1 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ dn := Nat.cast_nonneg _
  have h4 := asc_step (S + 1) (l + t - S / 2 + 1)
  have h5 := asc_step dn (t - dn / 2 + 1)
  have p5 := asc_pos (r := 2 * a) (show 0 < l - a + 1 by linarith)
  have q1 : 0 < t - dn / 2 + 1 := by linarith
  have q2 : 0 < l + t - S / 2 + 1 := by linarith
  have e4 : asc (S + 1) (l + t - S / 2 + 1 + 1) = asc (S + 1) (l + t - S / 2 + 1) * (l + t + S / 2 + 2) / (l + t - S / 2 + 1) := by
    rw [eq_div_iff q2.ne', h4]; push_cast; ring
  have e5 : asc dn (t - dn / 2 + 1 + 1) = asc dn (t - dn / 2 + 1) * (t + dn / 2 + 1) / (t - dn / 2 + 1) := by
    rw [eq_div_iff q1.ne', h5]; ring
  unfold gsq rho
  rw [show l + (t + 1) - S / 2 + 1 = l + t - S / 2 + 1 + 1 by ring, show t + 1 - dn / 2 + 1 = t - dn / 2 + 1 + 1 by ring, e4, e5,
    show t + 1 - (dn : ℝ) / 2 = t - dn / 2 + 1 by ring, show 2 * (t + 1) - 1 = 2 * t + 1 by ring,
    show l + t + 1 - (S : ℝ) / 2 = l + t - S / 2 + 1 by ring]
  have q4 : t * 2 + 1 ≠ 0 := by linarith
  have q5 : l + t + 1 ≠ 0 := by linarith
  generalize asc (2 * a) (l - a + 1) = A at *
  generalize asc (S + 1) (l + t - S / 2 + 1) = B at *
  generalize asc dn (t - dn / 2 + 1) = E at *
  have q6 := q1.ne'
  have q7 := q2.ne'
  generalize e : l + t - S / 2 + 1 = Q at *
  generalize e' : t - dn / 2 + 1 = Q' at *
  have q8 := p5.ne'
  field_simp
  ring

end

/-- The two steps of the gauge along one link, against the coefficients of `opM`. -/
theorem gauge_link {c L U J G G' : ℝ} (hL : 1 ≤ L) (h1 : 0 < L - c) (h2 : 0 < L + c) (hJ : 0 ≤ J) (hU : J + 1 ≤ U) (hG : 0 ≤ G) (hG' : 0 ≤ G')
    (h : G' ^ 2 = rho c L U J * G ^ 2) : U / 2 * om c L J U * G' = (L + c) * (U + J + 1) / (2 * L - 1) * G ∧
      (U + 1) / 2 * om c L J U * G = (L - c) * (U - J) / (2 * L + 1) * G' := by
  have a1 : 0 < U := by linarith
  have a2 : 0 < U - J := by linarith
  have a3 : 0 < 2 * L - 1 := by linarith
  have a4 : 0 < 2 * L + 1 := by linarith
  have a5 : 0 < U + J + 1 := by linarith
  have hr : 0 < rho c L U J := by unfold rho; positivity
  have ho : om c L J U ^ 2 = 4 * ((L + c) * (L - c) / ((2 * L - 1) * (2 * L + 1))) * ((U + J + 1) * (U - J) / (U * (U + 1))) := by
    rw [om, show L ^ 2 - c ^ 2 = (L + c) * (L - c) by ring, show 4 * L ^ 2 - 1 = (2 * L - 1) * (2 * L + 1) by ring, sq_sqrt (by positivity)]
  have ho0 : 0 ≤ om c L J U := sqrt_nonneg _
  constructor
  · refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, h, ho, mul_pow]
    unfold rho
    generalize L + c = X at *
    generalize L - c = X' at *
    generalize U - J = V at *
    generalize U + J + 1 = V' at *
    generalize 2 * L - 1 = Y at *
    generalize 2 * L + 1 = Y' at *
    field_simp
    try ring
  · refine (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 ?_
    rw [mul_pow, mul_pow, mul_pow, h, ho]
    unfold rho
    generalize L + c = X at *
    generalize L - c = X' at *
    generalize U - J = V at *
    generalize U + J + 1 = V' at *
    generalize 2 * L - 1 = Y at *
    generalize 2 * L + 1 = Y' at *
    field_simp
    try ring

end TwoReflections.Mode
