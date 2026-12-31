/-
The exact solution of the limiting model of the transfer:
`b_i^{(K+1)} = (K+1) √(u_i/((i+2K+2)(2i+2K+3)))`, `z_i = √(2 u_i)`,
`u_i = (i+K)!²/(i!(i+2K+1)!)`.
-/
import Mathlib

namespace SharpSlope

open Nat (factorial)
open scoped Nat

noncomputable def uu (K i : ℕ) : ℝ := ((i + K)! : ℝ) ^ 2 / (i ! * (i + 2 * K + 1)!)

theorem uu_pos (K i : ℕ) : 0 < uu K i := by unfold uu; positivity

theorem uu_succ (K i : ℕ) :
    uu K (i + 1) = uu K i * (i + K + 1) ^ 2 / ((i + 1) * (i + 2 * K + 2)) := by
  unfold uu
  rw [show i + 1 + K = i + K + 1 by ring, show i + 1 + 2 * K + 1 = i + 2 * K + 1 + 1 by ring,
    Nat.factorial_succ (i + K), Nat.factorial_succ (i + 2 * K + 1), Nat.factorial_succ i]
  push_cast; field_simp; ring

theorem uu_succ_K (K i : ℕ) :
    uu (K + 1) i = uu K i * (i + K + 1) ^ 2 / ((i + 2 * K + 2) * (i + 2 * K + 3)) := by
  unfold uu
  rw [show i + (K + 1) = i + K + 1 by ring, show i + 2 * (K + 1) + 1 = i + 2 * K + 1 + 1 + 1 by ring,
    Nat.factorial_succ (i + K), Nat.factorial_succ (i + 2 * K + 1 + 1),
    Nat.factorial_succ (i + 2 * K + 1)]
  push_cast; field_simp; ring

/-- The model of the auxiliary variables. -/
noncomputable def zM (K i : ℕ) : ℝ := √(2 * uu K i)
/-- The model coefficients after `K + 1` transfers. -/
noncomputable def bM (K i : ℕ) : ℝ := (K + 1) * √(uu K i / ((i + 2 * K + 2) * (2 * i + 2 * K + 3)))
noncomputable def dM (K i : ℕ) : ℝ := √((i + 2 * K + 1) / (2 * (2 * i + 2 * K + 1)))
noncomputable def eM (K i : ℕ) : ℝ := √(i / (2 * (2 * i + 2 * K + 1)))

theorem zM_pos (K i : ℕ) : 0 < zM K i := Real.sqrt_pos.2 (mul_pos two_pos (uu_pos K i))
theorem bM_pos (K i : ℕ) : 0 < bM K i :=
  mul_pos (by positivity) (Real.sqrt_pos.2 (div_pos (uu_pos K i) (by positivity)))
theorem dM_pos (K i : ℕ) : 0 < dM K i := Real.sqrt_pos.2 (by positivity)

theorem zM_sq (K i : ℕ) : zM K i ^ 2 = 2 * uu K i := Real.sq_sqrt (by have := uu_pos K i; positivity)
theorem bM_sq (K i : ℕ) :
    bM K i ^ 2 = (K + 1) ^ 2 * (uu K i / ((i + 2 * K + 2) * (2 * i + 2 * K + 3))) := by
  unfold bM; rw [mul_pow, Real.sq_sqrt (by have := uu_pos K i; positivity)]
theorem dM_sq (K i : ℕ) : dM K i ^ 2 = (i + 2 * K + 1) / (2 * (2 * i + 2 * K + 1)) :=
  Real.sq_sqrt (by positivity)
theorem eM_sq (K i : ℕ) : eM K i ^ 2 = i / (2 * (2 * i + 2 * K + 1)) := Real.sq_sqrt (by positivity)
theorem eM_nonneg (K i : ℕ) : 0 ≤ eM K i := Real.sqrt_nonneg _

theorem zM_zero : zM 0 0 * dM 0 0 = 1 := by
  refine (sq_eq_sq₀ (mul_pos (zM_pos _ _) (dM_pos _ _)).le zero_le_one).1 ?_
  rw [mul_pow, zM_sq, dM_sq]; norm_num [uu]

/-- The four relations between the model quantities. -/
theorem model_old (K i : ℕ) :
    bM K i * (i + K + 1) = (K + 1) * (dM (K + 1) i * zM (K + 1) i) := by
  have := bM_pos K i; have := zM_pos (K + 1) i; have := dM_pos (K + 1) i
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, mul_pow, bM_sq, zM_sq, dM_sq, uu_succ_K]
  push_cast
  have := (uu_pos K i).ne'
  field_simp; ring

theorem model_ez (K i : ℕ) :
    eM K (i + 1) * zM K i * (i + 1 + K) = (i + 1) * (dM K (i + 1) * zM K (i + 1)) := by
  have := eM_nonneg K (i + 1); have := zM_pos K i; have := dM_pos K (i + 1)
  have := zM_pos K (i + 1)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, eM_sq, zM_sq, zM_sq, dM_sq, uu_succ]
  push_cast
  field_simp; ring

theorem model_new (K i : ℕ) :
    bM K i * (i + 2 * K + 2) = (K + 1) * (dM K (i + 1) * zM K i) := by
  have := bM_pos K i; have := zM_pos K i; have := dM_pos K (i + 1)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, mul_pow, bM_sq, zM_sq, dM_sq]
  push_cast
  field_simp; ring

theorem model_new' (K i : ℕ) :
    eM K (i + 1) * zM K (i + 1) * (i + 2 * K + 2) = (i + K + 1) * (dM K (i + 1) * zM K i) := by
  have := eM_nonneg K (i + 1); have := zM_pos K i; have := dM_pos K (i + 1)
  have := zM_pos K (i + 1)
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [mul_pow, mul_pow, mul_pow, mul_pow, eM_sq, zM_sq, zM_sq, dM_sq, uu_succ]
  push_cast
  field_simp; ring

/-! ### The size of the model coefficients -/

/-- `g(i, p, l) = (i+p)! (i+l)!/(i! (i+p+l)!)` is `1 + O(1/i)`. -/
theorem fact_ratio (p l i : ℕ) :
    1 - (p : ℝ) * l / (i + 1) ≤ ((i + p)! : ℝ) * (i + l)! / (i ! * (i + p + l)!) ∧
      ((i + p)! : ℝ) * (i + l)! / (i ! * (i + p + l)!) ≤ 1 := by
  induction l with
  | zero => simp only [add_zero, Nat.cast_zero, mul_zero, zero_div, sub_zero]
            rw [mul_comm ((i + p)! : ℝ), div_self (by positivity)]; exact ⟨le_rfl, le_rfl⟩
  | succ l ih =>
    obtain ⟨h1, h2⟩ := ih
    have e : ((i + p)! : ℝ) * (i + (l + 1))! / (i ! * (i + p + (l + 1))!) =
        ((i + p)! : ℝ) * (i + l)! / (i ! * (i + p + l)!) * ((i + l + 1) / (i + p + l + 1)) := by
      rw [← add_assoc, ← add_assoc, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; field_simp
    have g0 : (0 : ℝ) ≤ ((i + p)! : ℝ) * (i + l)! / (i ! * (i + p + l)!) := by positivity
    rw [e]
    set g := ((i + p)! : ℝ) * (i + l)! / (i ! * (i + p + l)!)
    have q1 : ((i : ℝ) + l + 1) / (i + p + l + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p)]
    have q2 : 1 - (p : ℝ) / (i + 1) ≤ ((i : ℝ) + l + 1) / (i + p + l + 1) := by
      rw [show ((i : ℝ) + l + 1) / (i + p + l + 1) = 1 - p / (i + p + l + 1) by field_simp; ring]
      have : (p : ℝ) / (i + p + l + 1) ≤ p / (i + 1) :=
        div_le_div_of_nonneg_left (Nat.cast_nonneg p) (by positivity) (by
          linarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg l : (0 : ℝ) ≤ l)])
      linarith
    have hp : (0 : ℝ) ≤ p / (i + 1) := by positivity
    constructor
    · have : (p : ℝ) * (l + 1 : ℕ) / (i + 1) = p * l / (i + 1) + p / (i + 1) := by push_cast; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left q2 g0, mul_le_mul_of_nonneg_right h2 hp]
    · exact (mul_le_of_le_one_right g0 q1).trans h2

/-- The weighted squares of the model are `(m²/2)/(i+1) + O(1/(i+1)²)`, `m = K + 1`. -/
theorem model_cost (K i : ℕ) :
    ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * bM K i ^ 2 ≤ ((K : ℝ) + 1) ^ 2 / 2 / (i + 1) * (K + 2) ∧
    |((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * bM K i ^ 2 - ((K : ℝ) + 1) ^ 2 / 2 / (i + 1)| ≤
      ((K : ℝ) + 1) ^ 2 * (K + 2) ^ 2 / (i + 1) ^ 2 := by
  obtain ⟨h1, h2⟩ := fact_ratio (K + 1) (K + 1) i
  have e : ((K + 1 : ℕ) + i : ℝ) * ((K + 1 : ℕ) + i + 1) * bM K i ^ 2 =
      (K + 1) ^ 2 * (((i + (K + 1))! : ℝ) * (i + (K + 1))! / (i ! * (i + (K + 1) + (K + 1))!)) *
        ((i + K + 2) / ((i + K + 1) * (2 * i + 2 * K + 3))) := by
    rw [bM_sq, uu, show i + (K + 1) = i + K + 1 by ring,
      show i + K + 1 + (K + 1) = i + 2 * K + 1 + 1 by ring, Nat.factorial_succ (i + K),
      Nat.factorial_succ (i + 2 * K + 1)]
    push_cast; field_simp; ring
  rw [e]
  set g := ((i + (K + 1))! : ℝ) * (i + (K + 1))! / (i ! * (i + (K + 1) + (K + 1))!)
  have g0 : 0 ≤ g := by positivity
  set q : ℝ := (i + K + 2) / ((i + K + 1) * (2 * i + 2 * K + 3)) with hq
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have q0 : 0 ≤ q := by positivity
  have x0 : (0 : ℝ) < i + 1 := by positivity
  have q1 : q ≤ 1 / 2 / (i + 1) + 1 / 2 / (i + 1) ^ 2 := by
    rw [hq, show (1 : ℝ) / 2 / (i + 1) + 1 / 2 / (i + 1) ^ 2 = (i + 2) / (2 * (i + 1) ^ 2) by
      field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hi hK, mul_nonneg (mul_nonneg hi hi) hK, mul_nonneg (mul_nonneg hi hK) hK,
      mul_nonneg hK hK, mul_nonneg hi hi]
  have q3 : 1 / 2 / (i + 1) + 1 / 2 / (i + 1) ^ 2 ≤ 1 / ((i : ℝ) + 1) := by
    rw [show (1 : ℝ) / 2 / (i + 1) + 1 / 2 / (i + 1) ^ 2 = (i + 2) / (2 * (i + 1) ^ 2) by
      field_simp; ring, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have q2 : 1 / 2 / (i + 1) - (K + 1) / (i + 1) ^ 2 ≤ q := by
    rw [hq, show (1 : ℝ) / 2 / (i + 1) - (K + 1) / (i + 1) ^ 2 =
      (i + 1 - 2 * (K + 1)) / (2 * (i + 1) ^ 2) by field_simp,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hi hK, mul_nonneg (mul_nonneg hi hi) hK, mul_nonneg (mul_nonneg hi hK) hK,
      mul_nonneg (mul_nonneg hK hK) hK, mul_nonneg hK hK, mul_nonneg hi hi]
  have gq1 : g * q ≤ 1 / 2 / (i + 1) + 1 / 2 / (i + 1) ^ 2 := (mul_le_of_le_one_left q0 h2).trans q1
  have gq2 : 1 / 2 / (i + 1) - (K + 2) ^ 2 / (i + 1) ^ 2 ≤ g * q := by
    have a : (1 - g) * q ≤ ((K + 1) * (K + 1) / (i + 1)) * (1 / (i + 1)) := by
      push_cast at h1
      exact mul_le_mul (by linarith) (q1.trans q3) q0 (by positivity)
    have b : ((K + 1) * (K + 1) / (i + 1)) * (1 / (i + 1)) + (K + 1) / (i + 1) ^ 2 ≤
        ((K : ℝ) + 2) ^ 2 / (i + 1) ^ 2 := by
      rw [show ((K : ℝ) + 1) * (K + 1) / (i + 1) * (1 / (i + 1)) + (K + 1) / (i + 1) ^ 2 =
        ((K + 1) * (K + 1) + (K + 1)) / (i + 1) ^ 2 by field_simp]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    linarith
  have m0 : (0 : ℝ) ≤ (K + 1) ^ 2 := by positivity
  have b1 := mul_le_mul_of_nonneg_left gq1 m0
  have b2 := mul_le_mul_of_nonneg_left gq2 m0
  have s1 : ((K : ℝ) + 1) ^ 2 * (1 / 2 / (i + 1)) = (K + 1) ^ 2 / 2 / (i + 1) := by ring
  have s2 : ((K : ℝ) + 1) ^ 2 * ((K + 2) ^ 2 / (i + 1) ^ 2) =
      (K + 1) ^ 2 * (K + 2) ^ 2 / (i + 1) ^ 2 := by ring
  have s3 := mul_le_mul_of_nonneg_left (gq1.trans q3) m0
  constructor
  · rw [show ((K : ℝ) + 1) ^ 2 / 2 / (i + 1) * (K + 2) =
      (K + 1) ^ 2 * (1 / (i + 1)) * ((K + 2) / 2) by ring]
    have : 0 ≤ ((K : ℝ) + 1) ^ 2 * (1 / (i + 1)) := by positivity
    have := mul_le_mul_of_nonneg_left (by linarith : (1 : ℝ) ≤ (K + 2) / 2) this
    linarith
  · have s4 : (1 : ℝ) / 2 / (i + 1) ^ 2 ≤ (K + 2) ^ 2 / (i + 1) ^ 2 :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have s5 := mul_le_mul_of_nonneg_left s4 m0
    rw [abs_le, ← s2, ← s1]
    constructor <;> linarith

end SharpSlope
