/-
"Square-root growth for four outer spins of bounded diameter", Section 5, Lemma (wave): the polynomials of the chain
with the exact angular links, normalized to the value `1` at `x = 1`. The exact identity `e_n - e_{n-1} = -2 s_n (Q_{n+1} - Q_{n-1})²`
for `e_n = Q_{n+1}² + Q_n² - 2 x Q_n Q_{n+1}` gives `|Q_n| ≤ 1`.
The bottom label is `M / 2`, the label of the site `n` is `n + M / 2`.
-/
import Mathlib

namespace SquareRootGrowth.Diam.Wave

/-- The forward coefficient. -/
noncomputable def fp (M n : ℕ) : ℝ := ((n : ℝ) + M + 1) / (2 * n + M + 1)
/-- The backward coefficient. -/
noncomputable def fq (M n : ℕ) : ℝ := (n : ℝ) / (2 * n + M + 1)

/-- The polynomials. -/
noncomputable def Q (M : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 => (x * Q M x (n + 1) - fq M (n + 1) * Q M x n) / fp M (n + 1)

variable {M : ℕ}

lemma den_pos (M n : ℕ) : (0 : ℝ) < 2 * n + M + 1 := by positivity
lemma fp_pos (M n : ℕ) : 0 < fp M n := by unfold fp; positivity
lemma fq_nonneg (M n : ℕ) : 0 ≤ fq M n := by unfold fq; positivity
lemma fq_pos (M n : ℕ) : 0 < fq M (n + 1) := by unfold fq; positivity
lemma fpq (M n : ℕ) : fp M n + fq M n = 1 := by
  have := den_pos M n
  unfold fp fq; field_simp; ring

lemma Q_zero (x : ℝ) : Q M x 0 = 1 := by rw [Q]
lemma Q_one (x : ℝ) : Q M x 1 = x := by rw [Q]
lemma Q_rec (x : ℝ) (n : ℕ) : fp M (n + 1) * Q M x (n + 2) + fq M (n + 1) * Q M x n = x * Q M x (n + 1) := by
  rw [Q]; have := fp_pos M (n + 1); field_simp; ring

/-- The quadratic form of two neighbours. -/
noncomputable def ee (M : ℕ) (x : ℝ) (n : ℕ) : ℝ := Q M x (n + 1) ^ 2 + Q M x n ^ 2 - 2 * x * Q M x n * Q M x (n + 1)

lemma ee_step (x : ℝ) (n : ℕ) : ee M x (n + 1) ≤ ee M x n := by
  have h1 := Q_rec (M := M) x n
  have h2 := fpq M (n + 1)
  have h3 : fq M (n + 1) ≤ fp M (n + 1) := by unfold fp fq; gcongr; push_cast; linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
  have : ee M x (n + 1) - ee M x n = -(fp M (n + 1) - fq M (n + 1)) * (Q M x (n + 2) - Q M x n) ^ 2 := by
    unfold ee
    linear_combination (2 * Q M x (n + 2) - 2 * Q M x n) * h1 - (Q M x (n + 2) ^ 2 - Q M x n ^ 2) * h2
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (Q M x (n + 2) - Q M x n))]

lemma ee_le (x : ℝ) (n : ℕ) : ee M x n ≤ 1 - x ^ 2 := by
  induction n with
  | zero => unfold ee; rw [zero_add, Q_zero, Q_one]; linarith
  | succ n ih => exact (ee_step x n).trans ih

lemma Q_sq_le {x : ℝ} (hx : x ^ 2 < 1) (n : ℕ) : Q M x n ^ 2 ≤ 1 := by
  have h := ee_le (M := M) x n
  have e : ee M x n = (Q M x (n + 1) - x * Q M x n) ^ 2 + (1 - x ^ 2) * Q M x n ^ 2 := by unfold ee; ring
  have h2 : (1 - x ^ 2) * Q M x n ^ 2 ≤ (1 - x ^ 2) * 1 := by
    have := sq_nonneg (Q M x (n + 1) - x * Q M x n); linarith
  exact le_of_mul_le_mul_left h2 (by linarith)

/-- The step of `Q` is at most `s + (1 - x)`. -/
lemma Q_step {x s : ℝ} (hs : 0 < s) (hx : x ^ 2 + s ^ 2 = 1) (hx1 : 0 ≤ x) (n : ℕ) :
    |Q M x (n + 1) - Q M x n| ≤ s + (1 - x) := by
  have h := ee_le (M := M) x n
  have hx2 : x ≤ 1 := by nlinarith
  have hQ := abs_le_one_iff_mul_self_le_one.2 (by have := Q_sq_le (M := M) (x := x) (by nlinarith) n; nlinarith : Q M x n * Q M x n ≤ 1)
  have e : ee M x n = (Q M x (n + 1) - x * Q M x n) ^ 2 + (1 - x ^ 2) * Q M x n ^ 2 := by unfold ee; ring
  have h2 : (Q M x (n + 1) - x * Q M x n) ^ 2 ≤ s ^ 2 := by
    have : 0 ≤ (1 - x ^ 2) * Q M x n ^ 2 := mul_nonneg (by nlinarith) (sq_nonneg _)
    nlinarith
  have h3 := abs_le.1 (abs_le_of_sq_le_sq h2 hs.le)
  have h4 := abs_le.1 hQ
  rw [abs_le]; constructor <;> nlinarith [h3.1, h3.2, h4.1, h4.2]

/-! ### The weights -/

/-- `d_n²`. -/
noncomputable def wd (M : ℕ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => wd M n * (fp M n / fq M (n + 1))

lemma wd_zero : wd M 0 = 1 := by rw [wd]
lemma wd_succ (n : ℕ) : wd M (n + 1) = wd M n * (fp M n / fq M (n + 1)) := by rw [wd]
lemma wd_pos (n : ℕ) : 0 < wd M n := by
  induction n with
  | zero => rw [wd_zero]; norm_num
  | succ n ih => rw [wd_succ]; exact mul_pos ih (div_pos (fp_pos _ _) (fq_pos _ _))

lemma wd_ratio (n : ℕ) : fp M n / fq M (n + 1) = ((2 * n + M + 3) / (2 * n + M + 1)) * (((n : ℝ) + M + 1) / (n + 1)) := by
  unfold fp fq; push_cast; field_simp; ring

lemma wd_bound (n : ℕ) : wd M n ≤ (2 * n + M + 1) / (M + 1) * ((n : ℝ) + 1) ^ M := by
  induction n with
  | zero => rw [wd_zero]; simp; rw [div_self (by positivity)]
  | succ n ih =>
    rw [wd_succ, wd_ratio]
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hB : ((n : ℝ) + M + 1) / (n + 1) ≤ (((n : ℝ) + 2) / (n + 1)) ^ M := by
      have h1 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      have := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((n : ℝ) + 1) by linarith) M
      calc ((n : ℝ) + M + 1) / (n + 1) = 1 + M * (1 / ((n : ℝ) + 1)) := by field_simp; ring
        _ ≤ _ := this
        _ = _ := by congr 1; field_simp; ring
    calc _ ≤ (2 * n + M + 1) / (M + 1) * ((n : ℝ) + 1) ^ M * ((2 * n + M + 3) / (2 * n + M + 1) * (((n : ℝ) + 2) / (n + 1)) ^ M) := by
          gcongr
      _ = _ := by rw [div_pow]; push_cast; field_simp; ring_nf

lemma wd_le (n : ℕ) : wd M n ≤ 2 * ((n : ℝ) + 1) ^ (M + 1) := by
  refine (wd_bound n).trans ?_
  have : (2 * n + M + 1 : ℝ) / (M + 1) ≤ 2 * (n + 1) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [mul_nonneg h1 h2]
  calc _ ≤ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ M := by gcongr
    _ = _ := by ring

/-- `d_{n+1} - d_n ≤ (M + 2) d_n / (n + 1)` and `d_n ≤ d_{n+1}`. -/
lemma rt_step (n : ℕ) : √(wd M n) ≤ √(wd M (n + 1)) ∧
    √(wd M (n + 1)) - √(wd M n) ≤ (M + 2) / (n + 1) * √(wd M n) := by
  have h0 := wd_pos (M := M) n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have r1 : 1 ≤ fp M n / fq M (n + 1) := by
    rw [wd_ratio]
    refine one_le_mul_of_one_le_of_one_le ?_ ?_ <;> rw [one_le_div (by positivity)] <;> linarith
  have r2 : fp M n / fq M (n + 1) ≤ 1 + (M + 2) / (n + 1) := by
    rw [wd_ratio, div_mul_div_comm, div_le_iff₀ (by positivity)]
    have : (1 + ((M : ℝ) + 2) / (n + 1)) * ((2 * n + M + 1) * (n + 1)) = (n + 1 + (M + 2)) * (2 * n + M + 1) := by
      field_simp
    rw [this]; nlinarith [mul_nonneg hn hM]
  constructor
  · rw [wd_succ]; exact Real.sqrt_le_sqrt (le_mul_of_one_le_right h0.le r1)
  · have hδ : (0 : ℝ) ≤ (M + 2) / (n + 1) := by positivity
    have : √(wd M (n + 1)) ≤ (1 + (M + 2) / (n + 1)) * √(wd M n) := by
      rw [wd_succ, mul_comm, Real.sqrt_mul (by linarith)]
      gcongr
      refine Real.sqrt_le_iff.2 ⟨by linarith, r2.trans ?_⟩
      nlinarith
    linarith

/-! ### The links -/

/-- The link between the sites `n` and `n + 1`. -/
noncomputable def lkk (M n : ℕ) : ℝ := √(fp M n * fq M (n + 1))

lemma lkk_pos (n : ℕ) : 0 < lkk M n := Real.sqrt_pos.2 (mul_pos (fp_pos _ _) (fq_pos _ _))
lemma lkk_sq (n : ℕ) : lkk M n ^ 2 = fp M n * fq M (n + 1) := Real.sq_sqrt (mul_pos (fp_pos _ _) (fq_pos _ _)).le

lemma lkk_up (n : ℕ) : lkk M n * √(wd M (n + 1)) = fp M n * √(wd M n) := by
  have h1 := fp_pos M n; have h2 := fq_pos M n; have h3 := wd_pos (M := M) n
  unfold lkk
  rw [← Real.sqrt_mul (by positivity), wd_succ,
    show fp M n * fq M (n + 1) * (wd M n * (fp M n / fq M (n + 1))) = fp M n ^ 2 * wd M n by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq h1.le]

lemma lkk_dn (n : ℕ) : lkk M n * √(wd M n) = fq M (n + 1) * √(wd M (n + 1)) := by
  have h1 := fp_pos M n; have h2 := fq_pos M n; have h3 := wd_pos (M := M) n
  unfold lkk
  rw [← Real.sqrt_mul (by positivity), wd_succ,
    show fp M n * fq M (n + 1) * wd M n = fq M (n + 1) ^ 2 * (wd M n * (fp M n / fq M (n + 1))) by field_simp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq h2.le]

lemma lkk_sq' (n : ℕ) : lkk M n ^ 2 = ((n : ℝ) + 1) * (n + M + 1) / ((2 * n + M + 1) * (2 * n + M + 3)) := by
  rw [lkk_sq]; unfold fp fq; push_cast; field_simp; ring

lemma lkk_dev (n : ℕ) : |2 * lkk M n - 1| ≤ ((M : ℝ) ^ 2 + 1) / (n + 1) ^ 2 := by
  have h0 := lkk_pos (M := M) n
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have e : 4 * lkk M n ^ 2 - 1 = (1 - (M : ℝ) ^ 2) / ((2 * n + M + 1) * (2 * n + M + 3)) := by
    rw [lkk_sq']; field_simp; ring
  have h1 : |2 * lkk M n - 1| ≤ |4 * lkk M n ^ 2 - 1| := by
    rw [show 4 * lkk M n ^ 2 - 1 = (2 * lkk M n - 1) * (2 * lkk M n + 1) by ring, abs_mul]
    refine le_mul_of_one_le_right (abs_nonneg _) ?_
    rw [abs_of_pos (by linarith)]; linarith
  refine h1.trans ?_
  rw [e, abs_div, abs_of_pos (show (0 : ℝ) < (2 * n + M + 1) * (2 * n + M + 3) by positivity)]
  have h2 : |1 - (M : ℝ) ^ 2| ≤ (M : ℝ) ^ 2 + 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg (M : ℝ)]
  have h3 : ((n : ℝ) + 1) ^ 2 ≤ (2 * n + M + 1) * (2 * n + M + 3) := by nlinarith [mul_nonneg hn hM, mul_nonneg hn hn]
  gcongr

lemma lkk_low (n : ℕ) : 1 / ((M : ℝ) + 3) ≤ lkk M n := by
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  refine Real.le_sqrt_of_sq_le ?_
  rw [← lkk_sq, lkk_sq', div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : (2 * n + M + 1 : ℝ) ≤ 2 * (n + M + 1) := by linarith
  have h2 : (2 * n + M + 3 : ℝ) ≤ (M + 3) * (n + 1) := by nlinarith [mul_nonneg hn hM]
  have h3 : (2 * n + M + 1 : ℝ) * (2 * n + M + 3) ≤ 2 * (n + M + 1) * ((M + 3) * (n + 1)) := by gcongr
  have h4 : 0 ≤ ((n : ℝ) + 1) * (n + M + 1) * (M + 3) := by positivity
  nlinarith

/-- The recurrence with the symmetric links. -/
lemma u_rec (x : ℝ) (n : ℕ) : lkk M (n + 1) * (√(wd M (n + 2)) * Q M x (n + 2)) + lkk M n * (√(wd M n) * Q M x n) =
    x * (√(wd M (n + 1)) * Q M x (n + 1)) := by
  have h1 := lkk_up (M := M) (n + 1)
  have h2 := lkk_dn (M := M) n
  have h3 := Q_rec (M := M) x n
  linear_combination Q M x (n + 2) * h1 + Q M x n * h2 + √(wd M (n + 1)) * h3

lemma u_rec0 (x : ℝ) : lkk M 0 * (√(wd M 1) * Q M x 1) = x * (√(wd M 0) * Q M x 0) := by
  have h1 := lkk_up (M := M) 0
  have h2 : fp M 0 = 1 := by unfold fp; push_cast; rw [div_eq_one_iff_eq (by positivity)]; ring
  rw [Q_one, Q_zero]
  rw [h2] at h1
  linear_combination x * h1

end SquareRootGrowth.Diam.Wave
