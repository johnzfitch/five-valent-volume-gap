/-
"Square-root growth for four outer spins of bounded diameter", Section 6: sums of powers for the cut row.
-/
import SquareRootGrowth.DiamCell

namespace SquareRootGrowth.Diam

open Finset

/-- Concavity of a power, at `y - 1` and `y`. -/
lemma pow_conc {s y : ℝ} (hs : 0 ≤ s) (hs1 : s ≤ 1) (hy : 1 ≤ y) : (y - 1) ^ s ≤ y ^ s * (1 - s / y) := by
  have hy0 : 0 < y := by linarith
  have h1 : -1 ≤ -(1 / y) := by have : 1 / y ≤ 1 := by rw [div_le_one hy0]; exact hy
                                linarith
  have h2 := rpow_one_add_le_one_add_mul_self h1 hs hs1
  have e : y - 1 = y * (1 + -(1 / y)) := by field_simp; ring
  rw [e, Real.mul_rpow hy0.le (by linarith)]
  refine mul_le_mul_of_nonneg_left (h2.trans (le_of_eq (by ring))) (by positivity)

lemma sum_quarter (n : ℕ) : ∑ x ∈ range n, ((x : ℝ) + 1) ^ (-(3 / 4) : ℝ) ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hy : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have h := pow_conc (s := 1 / 4) (by norm_num) (by norm_num) hy
    rw [add_sub_cancel_right] at h
    have e : ((n : ℝ) + 1) ^ (-(3 / 4) : ℝ) = ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / (n + 1) := by
      rw [show (-(3 / 4) : ℝ) = 1 / 4 - 1 by norm_num, Real.rpow_sub (by linarith), Real.rpow_one]
    push_cast
    rw [e]
    have e2 : ((n : ℝ) + 1) ^ (1 / 4 : ℝ) * (1 - 1 / 4 / (n + 1)) =
        ((n : ℝ) + 1) ^ (1 / 4 : ℝ) - ((n : ℝ) + 1) ^ (1 / 4 : ℝ) / (n + 1) / 4 := by ring
    linarith

/-- The tail of a convergent sum of powers. -/
lemma pow_tail {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (v n : ℕ) :
    ∑ j ∈ range n, (((j + v : ℕ) : ℝ) + 1) ^ (-s) / (((j + v : ℕ) : ℝ) + 1) ≤ 2 * (1 + 1 / s) * ((v : ℝ) + 1) ^ (-s) := by
  have key : ∀ x : ℝ, 1 ≤ x → x ^ (-s) / x ≤ 2 * (1 + 1 / s) * (x ^ (-s) - (x + 1) ^ (-s)) := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hy : 1 ≤ x + 1 := by linarith
    have h := pow_conc hs.le hs1 hy
    rw [add_sub_cancel_right] at h
    have p1 : 0 < x ^ s := by positivity
    have p2 : 0 < (x + 1) ^ s := by positivity
    rw [Real.rpow_neg hx0.le, Real.rpow_neg (by linarith)]
    have h2 : ((x + 1) ^ s)⁻¹ ≤ (x ^ s)⁻¹ * (1 - s / (x + 1)) := by
      rw [inv_eq_one_div, div_le_iff₀ p2]
      calc (1 : ℝ) = (x ^ s)⁻¹ * x ^ s := by field_simp
        _ ≤ (x ^ s)⁻¹ * ((x + 1) ^ s * (1 - s / (x + 1))) := by gcongr
        _ = _ := by ring
    have h3 : 1 / x ≤ 2 * (1 + 1 / s) * (s / (x + 1)) := by
      have : 2 * (1 + 1 / s) * (s / (x + 1)) = 2 * (s + 1) / (x + 1) := by field_simp
      rw [this, div_le_div_iff₀ hx0 (by linarith)]
      nlinarith
    have p3 : 0 < 2 * (1 + 1 / s) := by positivity
    calc (x ^ s)⁻¹ / x = (x ^ s)⁻¹ * (1 / x) := by ring
      _ ≤ (x ^ s)⁻¹ * (2 * (1 + 1 / s) * (s / (x + 1))) := by gcongr
      _ = 2 * (1 + 1 / s) * ((x ^ s)⁻¹ - (x ^ s)⁻¹ * (1 - s / (x + 1))) := by ring
      _ ≤ _ := by gcongr
  have h : ∀ n : ℕ, ∑ j ∈ range n, (((j + v : ℕ) : ℝ) + 1) ^ (-s) / (((j + v : ℕ) : ℝ) + 1) ≤
      2 * (1 + 1 / s) * (((v : ℝ) + 1) ^ (-s) - (((n + v : ℕ) : ℝ) + 1) ^ (-s)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      have h1 := key (((n + v : ℕ) : ℝ) + 1) (by linarith [(Nat.cast_nonneg (n + v) : (0 : ℝ) ≤ (n + v : ℕ))])
      have e : (((n + 1 + v : ℕ) : ℝ) + 1) = ((n + v : ℕ) : ℝ) + 1 + 1 := by push_cast; ring
      rw [e]
      linarith
  refine (h n).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : 0 ≤ (((n + v : ℕ) : ℝ) + 1) ^ (-s) := by positivity
  linarith

/-- The profile of the edges at one wall. -/
noncomputable def pf (K : ℕ) (p : ℝ) (x : ℕ) : ℝ := (K : ℝ) ^ (-p) * ((x : ℝ) + 1) ^ (p - 1)

lemma pf_nonneg (K : ℕ) (p : ℝ) (x : ℕ) : 0 ≤ pf K p x := by unfold pf; positivity

/-- One column of the inverse squares against a power. -/
lemma pf_col {K : ℕ} (hK : 1 ≤ K) {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (v n : ℕ) :
    ∑ j ∈ range n, ((((j + v : ℕ) : ℝ) + 1) / K) ^ p * zz (j + v) ≤ 6 * pf K p v := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h := pow_tail (s := 1 - p) (by linarith) (by linarith) v n
  have h1 : 2 * (1 + 1 / (1 - p)) ≤ 6 := by
    have : 1 / (1 - p) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith
  have h2 : ∀ j ∈ range n, ((((j + v : ℕ) : ℝ) + 1) / K) ^ p * zz (j + v) =
      (K : ℝ) ^ (-p) * ((((j + v : ℕ) : ℝ) + 1) ^ (-(1 - p)) / (((j + v : ℕ) : ℝ) + 1)) := by
    intro j _
    have hx : (0 : ℝ) < ((j + v : ℕ) : ℝ) + 1 := by positivity
    rw [Real.div_rpow hx.le hKr.le, show -(1 - p) = p - 1 by ring, Real.rpow_sub hx, Real.rpow_one, Real.rpow_neg hKr.le]
    unfold zz; rw [add_comm (1 : ℝ)]
    field_simp
  rw [sum_congr rfl h2, ← mul_sum]
  unfold pf
  rw [show p - 1 = -(1 - p) by ring]
  have h3 : 0 ≤ ((v : ℝ) + 1) ^ (-(1 - p)) := by positivity
  calc _ ≤ (K : ℝ) ^ (-p) * (2 * (1 + 1 / (1 - p)) * ((v : ℝ) + 1) ^ (-(1 - p))) := by gcongr
    _ ≤ (K : ℝ) ^ (-p) * (6 * ((v : ℝ) + 1) ^ (-(1 - p))) := by gcongr
    _ = _ := by ring

/-- The corner: the weight is `√(K (x + 1))`, and the exponent `3/8` is above `1/4`. -/
lemma corner_row {K n : ℕ} (hK : 1 ≤ K) (hn : n ≤ K) :
    ∑ x ∈ range n, √(K : ℝ) * √((x : ℝ) + 1) * pf K (3 / 8) x ^ 2 ≤ 4 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ x ∈ range n, √(K : ℝ) * √((x : ℝ) + 1) * pf K (3 / 8) x ^ 2 =
      (K : ℝ) ^ (-(1 / 4) : ℝ) * ((x : ℝ) + 1) ^ (-(3 / 4) : ℝ) := by
    intro x _
    have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    unfold pf
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hKr.le,
      ← Real.rpow_mul hx.le, mul_mul_mul_comm, ← Real.rpow_add hKr, ← Real.rpow_add hx]
    norm_num
  rw [sum_congr rfl h1, ← mul_sum]
  have h2 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  calc _ ≤ (K : ℝ) ^ (-(1 / 4) : ℝ) * (4 * (K : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((sum_quarter n).trans (by linarith)) (by positivity)
    _ = 4 := by rw [mul_left_comm, ← Real.rpow_add hKr]; norm_num

/-- The other wall: the weight is the distance itself, and the exponent `1/8` is enough. -/
lemma wall_row {K n : ℕ} (hK : 1 ≤ K) (hn : n ≤ K) : ∑ x ∈ range n, ((x : ℝ) + 1) * pf K (1 / 8) x ^ 2 ≤ 4 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have h1 : ∀ x ∈ range n, ((x : ℝ) + 1) * pf K (1 / 8) x ^ 2 =
      (K : ℝ) ^ (-(1 / 4) : ℝ) * ((x : ℝ) + 1) ^ (-(3 / 4) : ℝ) := by
    intro x _
    have hx : (0 : ℝ) < (x : ℝ) + 1 := by positivity
    unfold pf
    rw [mul_pow, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hKr.le, ← Real.rpow_mul hx.le, mul_left_comm]
    have e : ∀ r : ℝ, ((x : ℝ) + 1) * ((x : ℝ) + 1) ^ r = ((x : ℝ) + 1) ^ (1 + r) := fun r => by
      rw [Real.rpow_add hx, Real.rpow_one]
    rw [e]
    norm_num
  rw [sum_congr rfl h1, ← mul_sum]
  have h2 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (K : ℝ) ^ (1 / 4 : ℝ) :=
    Real.rpow_le_rpow (Nat.cast_nonneg n) (by exact_mod_cast hn) (by norm_num)
  calc _ ≤ (K : ℝ) ^ (-(1 / 4) : ℝ) * (4 * (K : ℝ) ^ (1 / 4 : ℝ)) :=
        mul_le_mul_of_nonneg_left ((sum_quarter n).trans (by linarith)) (by positivity)
    _ = 4 := by rw [mul_left_comm, ← Real.rpow_add hKr]; norm_num

end SquareRootGrowth.Diam
