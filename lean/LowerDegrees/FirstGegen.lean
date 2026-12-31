/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 3.2: the frozen model of the test, by exact
sums. The paper integrates against `t^{m-1} dt` and uses Stirling's formula. With `(1 - s²)^{m-1} ds`,
`s = e^{-t}`, the integral of `H_i°` is a ratio of factorials.
-/
import LowerDegrees.FirstCompare

namespace LowerDegrees

open Finset

/-- `d_j = (m + 1/2)_j / j!`. -/
noncomputable def fstd : ℕ → ℕ → ℝ
  | 0 => fun j => ∏ k ∈ range j, (((k : ℝ) + 1 / 2) / (k + 1))
  | m + 1 => fun j => fstd m j * ((2 * j + 2 * m + 1) / (2 * m + 1))

theorem fstd_pos (m j : ℕ) : 0 < fstd m j := by
  induction m with
  | zero => exact prod_pos fun k _ => by positivity
  | succ m ih => simp only [fstd]; positivity

theorem fstd_zero (m : ℕ) : fstd m 0 = 1 := by
  induction m with
  | zero => simp [fstd]
  | succ m ih =>
    simp only [fstd, ih, Nat.cast_zero, mul_zero, zero_add, one_mul]
    exact div_self (by positivity)

theorem fstd_succ (m j : ℕ) : fstd m (j + 1) * (j + 1) = fstd m j * (j + m + 1 / 2) := by
  induction m with
  | zero =>
    simp only [fstd]; rw [prod_range_succ, Nat.cast_zero, add_zero]; field_simp
    exact prod_congr rfl fun k _ => by ring
  | succ m ih =>
    simp only [fstd]
    rw [show fstd m (j + 1) * ((2 * ((j + 1 : ℕ) : ℝ) + 2 * m + 1) / (2 * m + 1)) * ((j : ℝ) + 1) =
      fstd m (j + 1) * (j + 1) * ((2 * ((j + 1 : ℕ) : ℝ) + 2 * m + 1) / (2 * m + 1)) by ring, ih]
    push_cast; field_simp; ring

theorem fstd_mono {m : ℕ} (hm : 1 ≤ m) : Monotone (fstd m) := by
  refine monotone_nat_of_le_succ fun j => ?_
  have h := fstd_succ m j
  have p := fstd_pos m j
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

theorem fstd_half (j : ℕ) : fstd 0 j ≤ firstP j := by
  have h : fstd 0 j ^ 2 * (j + 1) ≤ 1 := by
    induction j with
    | zero => simp [fstd]
    | succ j ih =>
      have e := fstd_succ 0 j
      have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      have e1 : fstd 0 (j + 1) = fstd 0 j * ((j + 1 / 2) / (j + 1)) := by
        rw [Nat.cast_zero, add_zero] at e; field_simp; linarith
      rw [e1, mul_pow, mul_assoc]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) ih
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      push_cast; nlinarith [mul_nonneg hj hj]
  have p := fstd_pos 0 j
  unfold firstP
  rw [le_div_iff₀ (by positivity)]
  have s := Real.sq_sqrt (by positivity : 0 ≤ (j : ℝ) + 1)
  have s0 := Real.sqrt_nonneg ((j : ℝ) + 1)
  nlinarith [mul_nonneg p.le s0]

theorem fstd_le (m j : ℕ) : fstd m j ≤ (2 * ((j : ℝ) + 1)) ^ m * fstd 0 j := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have p0 := fstd_pos 0 j
    have : (2 * (j : ℝ) + 2 * m + 1) / (2 * m + 1) ≤ 2 * (j + 1) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg hj hm]
    calc fstd (m + 1) j = fstd m j * ((2 * j + 2 * m + 1) / (2 * m + 1)) := rfl
      _ ≤ (2 * ((j : ℝ) + 1)) ^ m * fstd 0 j * (2 * (j + 1)) := mul_le_mul ih this (by positivity) (by positivity)
      _ = _ := by ring

/-! ### The convolution -/

theorem first_conv {f g : ℕ → ℝ} {x y : ℝ} (hf : ∀ j : ℕ, f (j + 1) * (j + 1) = f j * (j + x))
    (hg : ∀ j : ℕ, g (j + 1) * (j + 1) = g j * (j + y)) (i : ℕ) :
    ((i : ℝ) + 1) * ∑ j ∈ range (i + 2), f j * g (i + 1 - j) =
      (i + (x + y)) * ∑ j ∈ range (i + 1), f j * g (i - j) := by
  have e1 : ((i : ℝ) + 1) * ∑ j ∈ range (i + 2), f j * g (i + 1 - j) =
      ∑ j ∈ range (i + 2), (j : ℝ) * f j * g (i + 1 - j) +
        ∑ j ∈ range (i + 2), f j * (((i + 1 - j : ℕ) : ℝ) * g (i + 1 - j)) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [Nat.cast_sub (by have := mem_range.1 hj; omega)]; push_cast; ring
  rw [e1, sum_range_succ', sum_range_succ (fun j => f j * (((i + 1 - j : ℕ) : ℝ) * g (i + 1 - j)))]
  simp only [Nat.cast_zero, zero_mul, add_zero, Nat.sub_self, mul_zero]
  rw [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have h1 := hf j
  have h2 := hg (i - j)
  rw [show i + 1 - (j + 1) = i - j by omega, show i + 1 - j = i - j + 1 by omega]
  have c : ((i - j : ℕ) : ℝ) = i - j := Nat.cast_sub (by omega)
  rw [c] at h2
  push_cast
  rw [c]
  linear_combination g (i - j) * h1 + f j * h2

/-- `S_i = ∑ e_j d_{i-j} = (m+1)_i / i!`. -/
noncomputable def fstS (m i : ℕ) : ℝ := ∑ j ∈ range (i + 1), fstd 0 j * fstd m (i - j)

theorem fstS_zero (m : ℕ) : fstS m 0 = 1 := by simp [fstS, fstd_zero]

theorem fstS_succ (m i : ℕ) : ((i : ℝ) + 1) * fstS m (i + 1) = (i + m + 1) * fstS m i := by
  have := first_conv (f := fstd 0) (g := fstd m) (x := 1 / 2) (y := m + 1 / 2)
    (fun j => by have := fstd_succ 0 j; rw [Nat.cast_zero, add_zero] at this; exact this)
    (fun j => by rw [fstd_succ]; ring) i
  unfold fstS
  rw [this]; ring

theorem fstS_pos (m i : ℕ) : 0 < fstS m i :=
  sum_pos (fun j _ => mul_pos (fstd_pos 0 j) (fstd_pos m _)) ⟨0, by simp⟩

/-! ### The polynomials of the frozen model -/

/-- `G_i(s) = ∑ d_j d_{i-j} s^{2j}`. -/
noncomputable def fstG (m : ℕ) (s : ℝ) (i : ℕ) : ℝ := ∑ j ∈ range (i + 1), fstd m j * fstd m (i - j) * s ^ (2 * j)

theorem fstG_rec (m : ℕ) (s : ℝ) (i : ℕ) : ((i : ℝ) + 2) * fstG m s (i + 2) =
    (i + 1 + m + 1 / 2) * (1 + s ^ 2) * fstG m s (i + 1) - (i + 1 + 2 * m) * s ^ 2 * fstG m s i := by
  -- the shifted sums
  have a1 : s ^ 2 * fstG m s (i + 1) = ∑ j ∈ range (i + 2),
      fstd m j * fstd m (i + 1 - j) * s ^ (2 * (j + 1)) := by
    unfold fstG; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have a2 : s ^ 2 * fstG m s i = ∑ j ∈ range (i + 1), fstd m j * fstd m (i - j) * s ^ (2 * (j + 1)) := by
    unfold fstG; rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
  have b0 : fstG m s (i + 2) = ∑ j ∈ range (i + 1), fstd m (j + 1) * fstd m (i + 1 - j) * s ^ (2 * (j + 1)) +
      fstd m (i + 2) * s ^ (2 * (i + 2)) + fstd m (i + 2) := by
    unfold fstG
    rw [sum_range_succ', sum_range_succ]
    simp only [Nat.sub_zero, fstd_zero, Nat.add_sub_add_right]
    simp only [Nat.sub_self, fstd_zero, mul_zero, pow_zero, mul_one, one_mul]
    congr 2
    exact sum_congr rfl fun j _ => by rw [show i + 2 - (j + 1) = i + 1 - j by omega]
  have b1 : fstG m s (i + 1) = ∑ j ∈ range (i + 1), fstd m (j + 1) * fstd m (i - j) * s ^ (2 * (j + 1)) +
      fstd m (i + 1) := by
    unfold fstG
    rw [sum_range_succ']
    simp only [Nat.sub_zero, fstd_zero, mul_zero, pow_zero, mul_one, one_mul, Nat.add_sub_add_right]
  have b2 : s ^ 2 * fstG m s (i + 1) = ∑ j ∈ range (i + 1), fstd m j * fstd m (i + 1 - j) * s ^ (2 * (j + 1)) +
      fstd m (i + 1) * s ^ (2 * (i + 2)) := by
    rw [a1, sum_range_succ, Nat.sub_self, fstd_zero]; ring
  have top := fstd_succ m (i + 1)
  push_cast at top
  have key : ∑ j ∈ range (i + 1), (((i : ℝ) + 2) * (fstd m (j + 1) * fstd m (i + 1 - j) * s ^ (2 * (j + 1))) -
      (i + 1 + m + 1 / 2) * (fstd m (j + 1) * fstd m (i - j) * s ^ (2 * (j + 1))) -
      (i + 1 + m + 1 / 2) * (fstd m j * fstd m (i + 1 - j) * s ^ (2 * (j + 1))) +
      (i + 1 + 2 * m) * (fstd m j * fstd m (i - j) * s ^ (2 * (j + 1)))) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    have hj := mem_range.1 hj
    have h1 := fstd_succ m j
    have h2 := fstd_succ m (i - j)
    have c : ((i - j : ℕ) : ℝ) = i - j := Nat.cast_sub (by omega)
    have hc : (j : ℝ) ≤ i := by exact_mod_cast (by omega : j ≤ i)
    rw [c] at h2
    rw [show i + 1 - j = i - j + 1 by omega]
    have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    obtain ⟨x, hx⟩ : ∃ x, x = fstd m (j + 1) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = fstd m (i - j + 1) := ⟨_, rfl⟩
    have ex : x = fstd m j * (j + m + 1 / 2) / (j + 1) := by rw [hx, eq_div_iff (by positivity)]; exact h1
    have ey : y = fstd m (i - j) * (i - j + m + 1 / 2) / (i - j + 1) := by
      rw [hy, eq_div_iff (by linarith)]; exact h2
    rw [← hx, ← hy, ex, ey]
    have q1 : (j : ℝ) + 1 ≠ 0 := by positivity
    have q2 : (i : ℝ) - j + 1 ≠ 0 := by linarith
    field_simp
    ring
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at key
  rw [show (i + 1 + m + 1 / 2) * (1 + s ^ 2) * fstG m s (i + 1) = (i + 1 + m + 1 / 2) * fstG m s (i + 1) +
    (i + 1 + m + 1 / 2) * (s ^ 2 * fstG m s (i + 1)) by ring, mul_assoc ((i : ℝ) + 1 + 2 * m), b2, a2, b0]
  rw [b1]
  linear_combination key + (1 + s ^ (2 * (i + 2))) * top

/-- `ζ_i = ∏ h_k^{-1/2}`. -/
noncomputable def fstζ (m i : ℕ) : ℝ := ∏ k ∈ range i, (1 / √(fsth m (k + 1)))

theorem fstHo_eq {m : ℕ} (hm : 1 ≤ m) {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) (i : ℕ) :
    fstHo m s i = fstζ m i / fstd m i * fstG m s i := by
  have M : ∀ i, fstd m i * ∏ k ∈ range i, (fstXo m s k * s) = fstG m s i ∧
      fstd m (i + 1) * ∏ k ∈ range (i + 1), (fstXo m s k * s) = fstG m s (i + 1) := by
    intro i
    induction i with
    | zero =>
      have X0 : fstXo m s 0 * s = s ^ 2 + 1 := by unfold fstXo fstR; field_simp
      constructor
      · simp [fstG, fstd_zero]
      · rw [zero_add, prod_range_one, X0]
        unfold fstG
        rw [sum_range_succ, sum_range_one, Nat.sub_self, fstd_zero]; simp; ring
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have r := fstG_rec m s i
      rw [← ih.1, ← ih.2, prod_range_succ] at r
      rw [prod_range_succ, prod_range_succ]
      obtain ⟨p, hp⟩ : ∃ p, p = ∏ k ∈ range i, (fstXo m s k * s) := ⟨_, rfl⟩
      rw [← hp] at r ⊢
      have X0 : 0 < fstXo m s i := lt_of_lt_of_le (by positivity) (fstXo_low hm h0 h1 i)
      have eX : fstXo m s (i + 1) = s + 1 / s - fsth m (i + 1) / fstXo m s i := rfl
      have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      have i0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
      have d1 := fstd_succ m i
      have d2 := fstd_succ m (i + 1)
      push_cast at d2
      have n2 : (i : ℝ) + 2 ≠ 0 := by positivity
      refine mul_left_cancel₀ n2 ?_
      rw [r, eX]
      have hh : fsth m (i + 1) * ((i : ℝ) + 1 + m + 1 / 2) * (i + m + 1 / 2) = (i + 1) * (i + 1 + 2 * m) := by
        have e : ((i : ℝ) + 1 + m) ^ 2 - 1 / 4 = (i + 1 + m + 1 / 2) * (i + m + 1 / 2) := by ring
        have a : (i : ℝ) + m + 1 / 2 ≠ 0 := by positivity
        have a' : (i : ℝ) + 1 + m + 1 / 2 ≠ 0 := by positivity
        unfold fsth; push_cast; rw [e, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero a' a)]
      have a : 0 < (i : ℝ) + m + 1 / 2 := by positivity
      -- express `d_{i+2}` and `d_i` by `d_{i+1}`
      have d2' : ((i : ℝ) + 2) * fstd m (i + 1 + 1) = fstd m (i + 1) * (i + 1 + m + 1 / 2) := by linarith
      have hd : fstd m (i + 1) * (i + 1 + m + 1 / 2) * fsth m (i + 1) = (i + 1 + 2 * m) * fstd m i := by
        have : (fstd m (i + 1) * (i + 1 + m + 1 / 2) * fsth m (i + 1)) * (i + m + 1 / 2) =
            ((i + 1 + 2 * m) * fstd m i) * (i + m + 1 / 2) := by
          linear_combination fstd m (i + 1) * hh + (i + 1 + 2 * m) * d1
        exact mul_right_cancel₀ a.ne' this
      have e : p * (fstXo m s i * s) * ((s + 1 / s - fsth m (i + 1) / fstXo m s i) * s) =
          p * (fstXo m s i * s) * (1 + s ^ 2) - p * s ^ 2 * fsth m (i + 1) := by
        field_simp; ring
      rw [e]
      linear_combination (p * (fstXo m s i * s) * (1 + s ^ 2) - p * s ^ 2 * fsth m (i + 1)) * d2' - p * s ^ 2 * hd
  unfold fstHo fstζ
  have e := (M i).1
  rw [← e, show ∏ k ∈ range i, fstXo m s k * s / √(fsth m (k + 1)) =
    ∏ k ∈ range i, (1 / √(fsth m (k + 1)) * (fstXo m s k * s)) from prod_congr rfl fun k _ => by ring,
    prod_mul_distrib]
  have := (fstd_pos m i).ne'
  field_simp
  congr 1
  exact prod_congr rfl fun k _ => by ring

end LowerDegrees
