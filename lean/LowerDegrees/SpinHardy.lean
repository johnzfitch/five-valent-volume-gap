/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the quadratic
form of the Casimir operator `Q = ℓ(ℓ + 1)` in the node basis, on functions `g` of `0, …, b`,
`E(g) = ∑ (√(α_k + Δ) g_k - √α_k g_{k+1})²`, `α_k = (b - k)(k + 1)`.

* `spinE_sup`: `Δ g_k² ≤ E(g)`;
* `spinE_hardy`: `∑ g_k² / d_k ≤ 6 E(g) / Δ`, `d_k` the distance to the ends;
* `spinE_diff`: the differences of `g` on the interior.
-/
import Mathlib

namespace LowerDegrees

open Finset

/-- `α_k = (b - k)(k + 1)`. -/
def spinA (b : ℕ) (k : ℕ) : ℝ := ((b : ℝ) - k) * (k + 1)
/-- `α_{k - 1}`. -/
def spinA' (b : ℕ) (k : ℕ) : ℝ := (k : ℝ) * (b + 1 - k)

theorem spinA_succ (b k : ℕ) : spinA' b (k + 1) = spinA b k := by unfold spinA' spinA; push_cast; ring
theorem spinA_nonneg {b k : ℕ} (h : k ≤ b) : 0 ≤ spinA b k := by
  have : (k : ℝ) ≤ b := by exact_mod_cast h
  exact mul_nonneg (by linarith) (by positivity)
theorem spinA'_nonneg {b k : ℕ} (h : k ≤ b) : 0 ≤ spinA' b k := by
  have : (k : ℝ) ≤ b := by exact_mod_cast h
  exact mul_nonneg (by positivity) (by linarith)

/-- The form. -/
noncomputable def spinE (b : ℕ) (Δ : ℝ) (g : ℕ → ℝ) : ℝ :=
  ∑ k ∈ range (b + 1), (spinA b k + Δ + spinA' b k) * g k ^ 2 -
    2 * ∑ k ∈ range b, √(spinA b k * (spinA b k + Δ)) * (g k * g (k + 1))

variable {b : ℕ} {Δ : ℝ} {g h : ℕ → ℝ}

theorem spin_square {α Δ : ℝ} (hα : 0 ≤ α) (hΔ : 0 ≤ Δ) (x y : ℝ) : (√(α + Δ) * x - √α * y) ^ 2 =
    (α + Δ) * x ^ 2 + α * y ^ 2 - 2 * (√(α * (α + Δ)) * (x * y)) := by
  rw [Real.sqrt_mul hα]
  linear_combination x ^ 2 * Real.sq_sqrt (by linarith : 0 ≤ α + Δ) + y ^ 2 * Real.sq_sqrt hα

theorem spinE_right (hΔ : 0 ≤ Δ) :
    spinE b Δ g = ∑ k ∈ range (b + 1), (√(spinA b k + Δ) * g k - √(spinA b k) * g (k + 1)) ^ 2 := by
  have e : ∀ k ∈ range (b + 1), (√(spinA b k + Δ) * g k - √(spinA b k) * g (k + 1)) ^ 2 =
      (spinA b k + Δ) * g k ^ 2 + spinA b k * g (k + 1) ^ 2 -
        2 * (√(spinA b k * (spinA b k + Δ)) * (g k * g (k + 1))) := fun k hk =>
    spin_square (spinA_nonneg (Nat.lt_succ_iff.1 (mem_range.1 hk))) hΔ _ _
  have hb : spinA b b = 0 := by unfold spinA; ring
  have h0 : spinA' b 0 = 0 := by unfold spinA'; simp
  have s : ∑ k ∈ range (b + 1), spinA' b k * g k ^ 2 = ∑ k ∈ range (b + 1), spinA b k * g (k + 1) ^ 2 := by
    rw [sum_range_succ', sum_range_succ, h0, hb]
    simp only [spinA_succ]; ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← s, ← mul_sum,
    sum_range_succ (fun k => √(spinA b k * (spinA b k + Δ)) * (g k * g (k + 1))), hb, zero_mul, Real.sqrt_zero]
  unfold spinE
  simp only [add_mul, sum_add_distrib]; ring

theorem spinE_left (hΔ : 0 ≤ Δ) :
    spinE b Δ g = ∑ k ∈ range (b + 1), (√(spinA' b k + Δ) * g k - √(spinA' b k) * g (k - 1)) ^ 2 := by
  have e : ∀ k ∈ range (b + 1), (√(spinA' b k + Δ) * g k - √(spinA' b k) * g (k - 1)) ^ 2 =
      (spinA' b k + Δ) * g k ^ 2 + spinA' b k * g (k - 1) ^ 2 -
        2 * (√(spinA' b k * (spinA' b k + Δ)) * (g k * g (k - 1))) := fun k hk =>
    spin_square (spinA'_nonneg (Nat.lt_succ_iff.1 (mem_range.1 hk))) hΔ _ _
  have hb : spinA b b = 0 := by unfold spinA; ring
  have h0 : spinA' b 0 = 0 := by unfold spinA'; simp
  have s : ∑ k ∈ range (b + 1), spinA b k * g k ^ 2 = ∑ k ∈ range (b + 1), spinA' b k * g (k - 1) ^ 2 := by
    rw [sum_range_succ, sum_range_succ', h0, hb]
    simp only [spinA_succ, Nat.add_sub_cancel]; ring
  have s' : ∑ k ∈ range (b + 1), √(spinA' b k * (spinA' b k + Δ)) * (g k * g (k - 1)) =
      ∑ k ∈ range b, √(spinA b k * (spinA b k + Δ)) * (g k * g (k + 1)) := by
    rw [sum_range_succ', h0, zero_mul, Real.sqrt_zero, zero_mul, add_zero]
    refine sum_congr rfl fun k _ => ?_
    rw [spinA_succ, Nat.add_sub_cancel]; ring
  rw [sum_congr rfl e, sum_sub_distrib, sum_add_distrib, ← s, ← mul_sum, s']
  unfold spinE
  simp only [add_mul, sum_add_distrib]; ring

theorem spinE_nonneg (hΔ : 0 ≤ Δ) : 0 ≤ spinE b Δ g := by rw [spinE_right hΔ]; positivity

/-- `Δ g_k² ≤ E(g)`. -/
theorem spinE_sup (hΔ : 0 < Δ) {k : ℕ} (hk : k ≤ b) : Δ * g k ^ 2 ≤ spinE b Δ g := by
  set r : ℕ → ℝ := fun k => √(spinA' b k + Δ) * g k - √(spinA' b k) * g (k - 1) with hr
  have key : ∀ k ≤ b, Δ * g k ^ 2 ≤ ∑ i ∈ range (k + 1), r i ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : spinA' b 0 = 0 := by unfold spinA'; simp
      rw [sum_range_one, hr]
      dsimp only
      rw [h0, zero_add, Real.sqrt_zero, zero_mul, sub_zero, mul_pow, Real.sq_sqrt hΔ.le]
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hα := spinA'_nonneg hk
      rw [sum_range_succ]
      have h2 : r (k + 1) ^ 2 = (spinA' b (k + 1) + Δ) * g (k + 1) ^ 2 + spinA' b (k + 1) * g k ^ 2 -
        2 * (√(spinA' b (k + 1) * (spinA' b (k + 1) + Δ)) * (g (k + 1) * g k)) :=
        spin_square hα hΔ.le _ _
      have h3 : 2 * (√(spinA' b (k + 1) * (spinA' b (k + 1) + Δ)) * (g (k + 1) * g k)) ≤
          spinA' b (k + 1) * g (k + 1) ^ 2 + (spinA' b (k + 1) + Δ) * g k ^ 2 := by
        rw [Real.sqrt_mul hα]
        have := sq_nonneg (√(spinA' b (k + 1)) * g (k + 1) - √(spinA' b (k + 1) + Δ) * g k)
        have q1 := Real.sq_sqrt hα
        have q2 := Real.sq_sqrt (by linarith : 0 ≤ spinA' b (k + 1) + Δ)
        rw [sub_sq, mul_pow, mul_pow, q1, q2] at this
        linarith
      linarith
  rw [spinE_left hΔ.le]
  refine (key k hk).trans (sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun _ _ _ => sq_nonneg _)
  have := mem_range.1 hi; exact mem_range.2 (by omega)

theorem spin_hardy_step {α Δ : ℝ} (hα : 0 ≤ α) (hΔ : 0 < Δ) (x y : ℝ) :
    (Δ / 2 + Δ ^ 2 / (2 * (Δ + 2 * α))) * x ^ 2 ≤ (√(α + Δ) * x - √α * y) ^ 2 + Δ / 2 * y ^ 2 := by
  have h1 : 0 < Δ + 2 * α := by linarith
  have q1 := Real.sq_sqrt hα
  have q2 := Real.sq_sqrt (by linarith : 0 ≤ α + Δ)
  rw [← sub_nonneg]
  have : (√(α + Δ) * x - √α * y) ^ 2 + Δ / 2 * y ^ 2 - (Δ / 2 + Δ ^ 2 / (2 * (Δ + 2 * α))) * x ^ 2 =
      (2 * √α * √(α + Δ) * x - (Δ + 2 * α) * y) ^ 2 / (2 * (Δ + 2 * α)) := by
    rw [eq_div_iff (by positivity)]
    have e : (Δ / 2 + Δ ^ 2 / (2 * (Δ + 2 * α))) * (2 * (Δ + 2 * α)) = 2 * Δ * (Δ + α) := by
      field_simp; ring
    calc _ = ((√(α + Δ) * x - √α * y) ^ 2 + Δ / 2 * y ^ 2) * (2 * (Δ + 2 * α)) -
          ((Δ / 2 + Δ ^ 2 / (2 * (Δ + 2 * α))) * (2 * (Δ + 2 * α))) * x ^ 2 := by ring
      _ = _ := by
          rw [e, sub_sq, sub_sq, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, q1, q2]; ring
  rw [this]; positivity

/-- The distance to the ends. -/
def spinD (b k : ℕ) : ℕ := min (k + 1) (b + 1 - k)

theorem spinD_pos {k : ℕ} (hk : k ≤ b) : (0 : ℝ) < spinD b k := by
  have : 0 < spinD b k := by unfold spinD; omega
  exact_mod_cast this

/-- `∑ g_k² / d_k ≤ 6 E(g) / Δ`. -/
theorem spinE_hardy (hΔ : (b : ℝ) + 1 ≤ Δ) :
    ∑ k ∈ range (b + 1), g k ^ 2 / spinD b k ≤ 6 / Δ * spinE b Δ g := by
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have hΔ0 : 0 < Δ := by linarith
  set r : ℕ → ℝ := fun k => √(spinA' b k + Δ) * g k - √(spinA' b k) * g (k - 1) with hr
  have key : ∀ k ≤ b, ∑ i ∈ range (k + 1), Δ ^ 2 / (2 * (Δ + 2 * spinA' b i)) * g i ^ 2 + Δ / 2 * g k ^ 2 ≤
      ∑ i ∈ range (k + 1), r i ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _
      have h0 : spinA' b 0 = 0 := by unfold spinA'; simp
      rw [sum_range_one, sum_range_one, hr]
      dsimp only
      rw [h0, zero_add, Real.sqrt_zero, zero_mul, sub_zero, mul_pow, Real.sq_sqrt hΔ0.le]
      refine le_of_eq ?_
      field_simp; ring
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 := spin_hardy_step (spinA'_nonneg hk) hΔ0 (g (k + 1)) (g k)
      rw [sum_range_succ, sum_range_succ _ (k + 1)]
      have h3 : r (k + 1) ^ 2 = (√(spinA' b (k + 1) + Δ) * g (k + 1) - √(spinA' b (k + 1)) * g k) ^ 2 := rfl
      rw [h3]; linarith
  have h1 := key b le_rfl
  rw [← spinE_left hΔ0.le] at h1
  have h2 : ∑ k ∈ range (b + 1), g k ^ 2 / spinD b k ≤
      6 / Δ * ∑ i ∈ range (b + 1), Δ ^ 2 / (2 * (Δ + 2 * spinA' b i)) * g i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun k hk => ?_
    have hk' := Nat.lt_succ_iff.1 (mem_range.1 hk)
    have hkr : (k : ℝ) ≤ b := by exact_mod_cast hk'
    have hd := spinD_pos hk'
    have hα := spinA'_nonneg hk'
    have hd1 : (1 : ℝ) ≤ spinD b k := by exact_mod_cast (Nat.succ_le_of_lt (by exact_mod_cast hd))
    have h3 : spinA' b k ≤ (b + 1) * spinD b k := by
      unfold spinA'
      have c : spinD b k = k + 1 ∨ spinD b k = b + 1 - k := by unfold spinD; omega
      rcases c with c | c
      · rw [c]; push_cast; nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Nat.cast_nonneg (α := ℝ) k)]
      · rw [c, Nat.cast_sub (by omega)]; push_cast; nlinarith
    have h4 : Δ + 2 * spinA' b k ≤ 3 * Δ * spinD b k := by nlinarith
    calc g k ^ 2 / spinD b k = 3 * Δ * (g k ^ 2 / (3 * Δ * spinD b k)) := by field_simp
      _ ≤ 3 * Δ * (g k ^ 2 / (Δ + 2 * spinA' b k)) := by gcongr
      _ = _ := by field_simp; ring
  refine h2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  nlinarith [mul_nonneg hΔ0.le (sq_nonneg (g b))]

/-- One difference, with the right factors `r`. -/
theorem spin_diff_step {α lam Δ G x y : ℝ} (hl : 0 < lam) (hα : lam ≤ α) (hΔ : 0 < Δ) (hG : 0 ≤ G)
    (hx : Δ * x ^ 2 ≤ G ^ 2) : |y - x| ≤ |√(α + Δ) * x - √α * y| / √lam + √Δ * G / (2 * lam) := by
  have hα0 : 0 < α := hl.trans_le hα
  have a1 := Real.sqrt_pos.2 hl
  have a2 := Real.sqrt_pos.2 hα0
  have a3 := Real.sqrt_le_sqrt hα
  have q1 := Real.sq_sqrt hα0.le
  have q2 := Real.sq_sqrt (by linarith : 0 ≤ α + Δ)
  have q3 := Real.sq_sqrt hΔ.le
  have b1 := Real.sqrt_pos.2 hΔ
  have a4 := Real.sqrt_le_sqrt (by linarith : α ≤ α + Δ)
  have hxG : √Δ * |x| ≤ G := by
    refine (sq_le_sq₀ (by positivity) hG).1 ?_
    rw [mul_pow, sq_abs, q3]; exact hx
  -- the difference of the roots
  have h1 : (√(α + Δ) - √α) * √α ≤ Δ / 2 := by nlinarith [sq_nonneg (√(α + Δ) - √α)]
  have h2 : √α * |y - x| ≤ |√(α + Δ) * x - √α * y| + (√(α + Δ) - √α) * |x| := by
    rw [← abs_of_pos a2, ← abs_mul, abs_of_pos a2]
    calc |√α * (y - x)| = |-(√(α + Δ) * x - √α * y) + (√(α + Δ) - √α) * x| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (by rw [abs_neg, abs_mul, abs_of_nonneg (by linarith : 0 ≤ √(α + Δ) - √α)])
  have h3 : |y - x| ≤ |√(α + Δ) * x - √α * y| / √α + (√(α + Δ) - √α) * |x| / √α := by
    rw [← add_div, le_div_iff₀ a2]; linarith
  refine h3.trans (add_le_add (by gcongr) ?_)
  have h4 : (√(α + Δ) - √α) * |x| / √α ≤ Δ / 2 * |x| / α := by
    rw [div_le_div_iff₀ a2 hα0]
    calc (√(α + Δ) - √α) * |x| * α = ((√(α + Δ) - √α) * √α) * |x| * √α := by
          nth_rw 3 [← q1]; ring
      _ ≤ _ := by gcongr
  refine h4.trans ?_
  calc Δ / 2 * |x| / α ≤ Δ / 2 * |x| / lam := by gcongr
    _ = √Δ * (√Δ * |x|) / (2 * lam) := by nth_rw 1 [← q3]; field_simp
    _ ≤ _ := by gcongr

/-- **The differences of `g`** where the links are at least `√λ`. -/
theorem spinE_diff (hΔ : 0 < Δ) {lam : ℝ} (hl : 0 < lam) {k n : ℕ} (hn : k + n ≤ b)
    (hα : ∀ i, k ≤ i → i < k + n → lam ≤ spinA b i) :
    |g (k + n) - g k| ≤ √(spinE b Δ g) * (√n / √lam + n * √Δ / (2 * lam)) := by
  set G := √(spinE b Δ g) with hG
  have hE := spinE_nonneg (b := b) (g := g) hΔ.le
  have hG0 : 0 ≤ G := Real.sqrt_nonneg _
  have hG2 : G ^ 2 = spinE b Δ g := Real.sq_sqrt hE
  set r : ℕ → ℝ := fun k => √(spinA b k + Δ) * g k - √(spinA b k) * g (k + 1) with hr
  have h1 : ∀ i ∈ range n, |g (k + i + 1) - g (k + i)| ≤ |r (k + i)| / √lam + √Δ * G / (2 * lam) :=
    fun i hi => by
    have hi' := mem_range.1 hi
    refine spin_diff_step hl (hα _ (by omega) (by omega)) hΔ hG0 ?_
    rw [hG2]; exact spinE_sup hΔ (by omega)
  have h2 : g (k + n) - g k = ∑ i ∈ range n, (g (k + i + 1) - g (k + i)) :=
    (sum_range_sub (fun i => g (k + i)) n).symm
  have h3 : ∑ i ∈ range n, |r (k + i)| ≤ √n * G := by
    have cs := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) fun i => |r (k + i)|
    simp only [one_mul, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one, sq_abs] at cs
    have h4 : ∑ i ∈ range n, r (k + i) ^ 2 ≤ G ^ 2 := by
      rw [hG2, spinE_right hΔ.le]
      calc _ = ∑ i ∈ Ico k (k + n), r i ^ 2 := by
            rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (fun i hi => by
            have := mem_Ico.1 hi; exact mem_range.2 (by omega)) fun _ _ _ => sq_nonneg _
    refine (sq_le_sq₀ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)).1 ?_
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    exact cs.trans (by gcongr)
  rw [h2]
  calc _ ≤ ∑ i ∈ range n, |g (k + i + 1) - g (k + i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range n, (|r (k + i)| / √lam + √Δ * G / (2 * lam)) := sum_le_sum h1
    _ = (∑ i ∈ range n, |r (k + i)|) / √lam + n * (√Δ * G / (2 * lam)) := by
        rw [sum_add_distrib, sum_div, sum_const, card_range, nsmul_eq_mul]
    _ ≤ √n * G / √lam + n * (√Δ * G / (2 * lam)) := by gcongr
    _ = _ := by ring

end LowerDegrees
