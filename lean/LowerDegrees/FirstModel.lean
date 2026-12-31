/-
"The Cost of Lower Degrees in the Five-Spin Problem", Lemma 2.1: the frozen model of the transfer, with
`Z = 0` and `B = ∞`. `firstG k n = (n)_k / √((n)_{2k+1})`.
-/
import Mathlib

namespace LowerDegrees

noncomputable def firstG : ℕ → ℝ → ℝ
  | 0 => fun n => 1 / √n
  | k + 1 => fun n => firstG k n * ((n + k) / √((n + 2 * k + 1) * (n + 2 * k + 2)))

/-- The output of the frozen model after `k` steps, at the index `i = n - 1`. -/
noncomputable def firstO : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i => firstG k ((i : ℝ) + 1) *
      ((k + 1) / √((2 * ((i : ℝ) + 1) + 2 * k + 1) * ((i : ℝ) + 1 + 2 * k + 1)))

theorem firstG_shift (k : ℕ) {n : ℝ} (hn : 0 < n) :
    firstG k (n + 1) = firstG k n * ((n + k) / √(n * (n + 2 * k + 1))) := by
  induction k with
  | zero =>
    simp only [firstG, Nat.cast_zero, add_zero, mul_zero]
    rw [Real.sqrt_mul hn.le]
    have h1 := Real.sqrt_pos.2 hn
    have h2 := Real.sqrt_pos.2 (by linarith : 0 < n + 1)
    have h3 := Real.sq_sqrt hn.le
    field_simp; rw [h3]
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [firstG]
    rw [ih]
    push_cast
    rw [show n + 1 + 2 * (k : ℝ) + 1 = n + 2 * k + 2 by ring, show n + 1 + 2 * (k : ℝ) + 2 = n + 2 * k + 3 by ring,
      show n + 2 * ((k : ℝ) + 1) + 1 = n + 2 * k + 3 by ring, Real.sqrt_mul hn.le, Real.sqrt_mul hn.le,
      Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have h1 := Real.sqrt_pos.2 hn
    have h2 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 1)
    have h3 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 2)
    have h4 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 3)
    field_simp; ring

theorem firstG_bounds (k : ℕ) {n : ℝ} (hn : 1 ≤ n) :
    0 < firstG k n ∧ firstG k n ≤ 1 / √n := by
  have h1 := Real.sqrt_pos.2 (by linarith : 0 < n)
  induction k with
  | zero => simp only [firstG]; exact ⟨by positivity, le_rfl⟩
  | succ k ih =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h2 := Real.sqrt_pos.2 (by positivity : 0 < (n + 2 * (k : ℝ) + 1) * (n + 2 * k + 2))
    simp only [firstG]
    refine ⟨mul_pos ih.1 (by positivity), ?_⟩
    have : (n + k) / √((n + 2 * k + 1) * (n + 2 * k + 2)) ≤ 1 := by
      rw [div_le_one h2]
      exact Real.le_sqrt_of_sq_le (by nlinarith)
    exact (mul_le_of_le_one_right ih.1.le this).trans ih.2

theorem firstG_lower (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℝ, 1 ≤ n → 1 - C / n ≤ √n * firstG k n := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun n hn => ?_⟩
    have h1 := Real.sqrt_pos.2 (by linarith : 0 < n)
    simp only [firstG]
    rw [mul_one_div_cancel h1.ne']; simp
  | succ k ih =>
    obtain ⟨C, hC, h⟩ := ih
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    refine ⟨C + (k + 2), by positivity, fun n hn => ?_⟩
    have h1 := Real.sqrt_pos.2 (by linarith : 0 < n)
    have n0 : 0 < n := by linarith
    obtain ⟨g0, g1⟩ := firstG_bounds k hn
    have u1 : √n * firstG k n ≤ 1 := by
      have := mul_le_mul_of_nonneg_left g1 h1.le
      rwa [mul_one_div_cancel h1.ne'] at this
    have u0 : 0 < √n * firstG k n := by positivity
    have v : 1 - (k + 2) / n ≤ (n + k) / √((n + 2 * k + 1) * (n + 2 * k + 2)) := by
      have s : √((n + 2 * k + 1) * (n + 2 * k + 2)) ≤ n + 2 * k + 2 :=
        Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
      refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.2 (by positivity)) s)
      rw [one_sub_div n0.ne', div_le_div_iff₀ n0 (by positivity)]
      nlinarith
    simp only [firstG]
    rw [← mul_assoc]
    have hh := h n hn
    have w : 0 ≤ ((k : ℝ) + 2) / n := by positivity
    rw [add_div]
    obtain ⟨v', hv'⟩ : ∃ v', v' = (n + k) / √((n + 2 * k + 1) * (n + 2 * k + 2)) := ⟨_, rfl⟩
    rw [← hv'] at v ⊢
    nlinarith only [mul_le_mul_of_nonneg_left v u0.le, mul_le_mul_of_nonneg_right u1 w, hh]

theorem firstO_nonneg (k i : ℕ) : 0 ≤ firstO k i := by
  cases k with
  | zero => simp only [firstO]; split_ifs <;> norm_num
  | succ k => exact mul_nonneg (firstG_bounds k (by simp)).1.le (by positivity)

theorem firstO_le (k i : ℕ) : firstO k i ≤ (k + 1) * (1 / √((i : ℝ) + 1) * (1 / ((i : ℝ) + 1))) := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  cases k with
  | zero =>
    simp only [firstO]
    split_ifs with h
    · subst h; simp
    · positivity
  | succ k =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [firstO]
    obtain ⟨g0, g1⟩ := firstG_bounds k (n := (i : ℝ) + 1) (by linarith)
    have s : (i : ℝ) + 1 ≤ √((2 * ((i : ℝ) + 1) + 2 * k + 1) * ((i : ℝ) + 1 + 2 * k + 1)) :=
      Real.le_sqrt_of_sq_le (by nlinarith [mul_nonneg hi hk])
    calc _ ≤ 1 / √((i : ℝ) + 1) * ((k + 1) / ((i : ℝ) + 1)) :=
          mul_le_mul g1 (div_le_div_of_nonneg_left (by positivity) (by positivity) s) (by positivity)
            (by positivity)
      _ ≤ _ := by
          rw [show ((k + 1 : ℕ) + 1 : ℝ) * (1 / √((i : ℝ) + 1) * (1 / ((i : ℝ) + 1))) =
            1 / √((i : ℝ) + 1) * (((k + 1 : ℕ) + 1) / ((i : ℝ) + 1)) by ring]
          push_cast; gcongr; linarith

/-- `b°_i = (k/√2) n^{-3/2} (1 + O(1/n))`. -/
theorem firstO_asymp (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ i : ℕ,
    |firstO (k + 1) i - ((k + 1 : ℕ) : ℝ) / √2 * (1 / √((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)))| ≤
      C * (1 / √((i : ℝ) + 1) * (1 / ((i : ℝ) + 1)) * (1 / ((i : ℝ) + 1))) := by
  obtain ⟨C, hC, h⟩ := firstG_lower k
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  refine ⟨(k + 1) * (C + (2 * k + 1)), by positivity, fun i => ?_⟩
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  simp only [firstO]
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = i + 1 := ⟨_, rfl⟩
  rw [← hn]
  have n1 : 1 ≤ n := by linarith
  have n0 : 0 < n := by linarith
  have h1 := Real.sqrt_pos.2 n0
  have h2 : 0 < √(2 : ℝ) := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h21 : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  obtain ⟨g0, g1⟩ := firstG_bounds k n1
  have hh := h n n1
  obtain ⟨u, hu⟩ : ∃ u, u = √n * firstG k n := ⟨_, rfl⟩
  have hg : firstG k n = u / √n := by rw [hu]; field_simp
  have u0 : 0 < u := by rw [hu]; positivity
  have u1 : u ≤ 1 := by
    have := mul_le_mul_of_nonneg_left g1 h1.le
    rwa [mul_one_div_cancel h1.ne', ← hu] at this
  rw [← hu] at hh
  obtain ⟨q, hq⟩ : ∃ q, q = √((2 * n + 2 * k + 1) * (n + 2 * k + 1)) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have qq : q ^ 2 = (2 * n + 2 * k + 1) * (n + 2 * k + 1) := by rw [hq]; exact Real.sq_sqrt (by positivity)
  have q1 : √2 * n ≤ q := by
    rw [hq]; exact Real.le_sqrt_of_sq_le (by rw [mul_pow, h22]; nlinarith)
  have q2 : q ≤ √2 * (n + 2 * k + 1) := by
    rw [hq]; exact Real.sqrt_le_iff.2 ⟨by positivity, by rw [mul_pow, h22]; nlinarith⟩
  obtain ⟨v, hv⟩ : ∃ v, v = n / q * √2 := ⟨_, rfl⟩
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv, div_mul_eq_mul_div, div_le_one q0]; linarith
  have v2 : 1 - (2 * k + 1) / n ≤ v := by
    rw [hv, one_sub_div n0.ne', div_mul_eq_mul_div, div_le_div_iff₀ n0 q0]
    rcases le_or_gt (n - (2 * k + 1)) 0 with hs | hs
    · exact (mul_nonpos_of_nonpos_of_nonneg hs q0.le).trans (by positivity)
    · refine (mul_le_mul_of_nonneg_left q2 hs.le).trans ?_
      nlinarith [mul_pos h2 n0, mul_nonneg h2.le (sq_nonneg (2 * (k : ℝ) + 1))]
  rw [← hq, hg]
  have e : u / √n * ((k + 1) / q) - ((k + 1 : ℕ) : ℝ) / √2 * (1 / √n * (1 / n)) =
      (k + 1) / √2 * (1 / √n * (1 / n)) * (u * v - 1) := by
    rw [hv]; push_cast; field_simp
  rw [e, abs_mul, abs_of_nonneg (by positivity)]
  have w0 : 0 ≤ C / n := by positivity
  have w1 : 0 ≤ (2 * (k : ℝ) + 1) / n := by positivity
  have b1 : |u * v - 1| ≤ (C + (2 * k + 1)) / n := by
    rw [abs_le, add_div]
    constructor <;> nlinarith [mul_pos u0 v0, mul_nonneg (sub_nonneg.2 u1) (sub_nonneg.2 v1)]
  have b2 : ((k : ℝ) + 1) / √2 ≤ k + 1 := div_le_self (by positivity) h21
  calc _ ≤ (k + 1) * (1 / √n * (1 / n)) * ((C + (2 * k + 1)) / n) := by gcongr
    _ = _ := by ring

/-- `D°_i = √((i+h)/(2i+h)/2)`, `h = 2k + 1`. -/
noncomputable def firstD (k i : ℕ) : ℝ := √((i + (2 * k + 1)) / (2 * i + (2 * k + 1)) * (1 / 2))
noncomputable def firstE (k i : ℕ) : ℝ := √(i / (2 * i + (2 * k + 1)) * (1 / 2))

theorem first_in_zero (k : ℕ) : firstD k 0 * (√2 * firstG k 1) = firstO k 0 := by
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have e : firstD k 0 = 1 / √2 := by
    unfold firstD
    rw [Nat.cast_zero, zero_add, mul_zero, zero_add, div_self (by positivity), one_mul, Real.sqrt_div zero_le_one,
      Real.sqrt_one]
  rw [e]
  cases k with
  | zero => simp [firstG, firstO, h2.ne']
  | succ k =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [firstG, firstO, Nat.cast_zero, zero_add]
    rw [show (2 * 1 + 2 * (k : ℝ) + 1) * (1 + 2 * k + 1) = (1 + 2 * k + 1) * (1 + 2 * k + 2) by ring,
      add_comm (1 : ℝ) k]
    field_simp

theorem first_in (k i : ℕ) : firstD k (i + 1) * (√2 * firstG k ((i : ℝ) + 2)) =
    firstO k (i + 1) + firstE k (i + 1) * (√2 * firstG k ((i : ℝ) + 1)) := by
  have h2 : 0 < √(2 : ℝ) := by positivity
  have h22 : √(2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = i + 1 := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have h1 := Real.sqrt_pos.2 n0
  have s1 := Real.sq_sqrt n0.le
  have h3 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 1)
  have s3 := Real.sq_sqrt (by positivity : 0 ≤ n + 2 * (k : ℝ) + 1)
  have h4 := Real.sqrt_pos.2 (by positivity : 0 < 2 * n + 2 * (k : ℝ) + 1)
  have eD : firstD k (i + 1) * √2 = √(n + 2 * k + 1) / √(2 * n + 2 * k + 1) := by
    unfold firstD
    rw [Real.sqrt_mul (by positivity), mul_assoc, ← Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity)]
    push_cast; rw [← hn, ← add_assoc, ← add_assoc]; norm_num
  have eE : firstE k (i + 1) * √2 = √n / √(2 * n + 2 * k + 1) := by
    unfold firstE
    rw [Real.sqrt_mul (by positivity), mul_assoc, ← Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity)]
    push_cast; rw [← hn, ← add_assoc]; norm_num
  rw [← mul_assoc, ← mul_assoc, eD, eE, show (i : ℝ) + 2 = n + 1 by rw [hn]; ring, ← hn, firstG_shift k n0]
  cases k with
  | zero =>
    simp only [firstO, firstG, Nat.succ_ne_zero, ite_false, Nat.cast_zero, mul_zero, add_zero, zero_add] at *
    rw [Real.sqrt_mul n0.le]
    field_simp
    exact s1.symm
  | succ k =>
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    simp only [firstO, firstG]
    push_cast at *
    rw [show (i : ℝ) + 1 + 1 = n + 1 by rw [hn], firstG_shift k n0]
    rw [show 2 * (n + 1) + 2 * (k : ℝ) + 1 = 2 * n + 2 * (k + 1) + 1 by ring,
      show n + 1 + 2 * (k : ℝ) + 1 = n + 2 * k + 2 by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_mul n0.le, Real.sqrt_mul n0.le, Real.sqrt_mul (by positivity)]
    have h5 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 1)
    have h6 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 2)
    have s1' : √n * √n = n := Real.mul_self_sqrt n0.le
    field_simp
    rw [s1]
    ring

theorem first_out (k i : ℕ) : firstD k (i + 1) * (√2 * firstG k ((i : ℝ) + 1)) -
    firstE k (i + 1) * (√2 * firstG k ((i : ℝ) + 2)) = firstO (k + 1) i := by
  have h2 : 0 < √(2 : ℝ) := by positivity
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = i + 1 := ⟨_, rfl⟩
  have n0 : 0 < n := by linarith
  have h1 := Real.sqrt_pos.2 n0
  have h3 := Real.sqrt_pos.2 (by positivity : 0 < n + 2 * (k : ℝ) + 1)
  have s3 := Real.sq_sqrt (by positivity : 0 ≤ n + 2 * (k : ℝ) + 1)
  have h4 := Real.sqrt_pos.2 (by positivity : 0 < 2 * n + 2 * (k : ℝ) + 1)
  have eD : firstD k (i + 1) * √2 = √(n + 2 * k + 1) / √(2 * n + 2 * k + 1) := by
    unfold firstD
    rw [Real.sqrt_mul (by positivity), mul_assoc, ← Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity)]
    push_cast; rw [← hn, ← add_assoc, ← add_assoc]; norm_num
  have eE : firstE k (i + 1) * √2 = √n / √(2 * n + 2 * k + 1) := by
    unfold firstE
    rw [Real.sqrt_mul (by positivity), mul_assoc, ← Real.sqrt_mul (by norm_num), Real.sqrt_div (by positivity)]
    push_cast; rw [← hn, ← add_assoc]; norm_num
  rw [← mul_assoc, ← mul_assoc, eD, eE, show (i : ℝ) + 2 = n + 1 by rw [hn]; ring, ← hn, firstG_shift k n0]
  simp only [firstO]
  rw [← hn, Real.sqrt_mul (show 0 ≤ 2 * n + 2 * (k : ℝ) + 1 by positivity), Real.sqrt_mul n0.le]
  field_simp
  rw [s3]; ring

end LowerDegrees
