/-
Appendix H: the moduli of the step matrices, the ratios `ε₁`, `ε₂`, and Lemma H.3 (determinant).
-/
import VolumeGap.AppHDefs

namespace VolumeGap.AppH

open Matrix Finset

variable {n : ℕ} {s : Signs}

/-! ### The moduli -/

lemma alpha_nonneg (ρ : Bool) (i : ℕ) : 0 ≤ alpha n ρ i := by unfold alpha; split_ifs <;> positivity
lemma beta_nonneg (ρ : Bool) (i : ℕ) : 0 ≤ beta n ρ i := by unfold beta; split_ifs <;> positivity
lemma yh_nonneg (h : ℕ) : 0 ≤ yh n h := by unfold yh; positivity

lemma alpha_true_sq {i : ℕ} (hi : i ≤ n + 1) : alpha n true i ^ 2 = ((n : ℝ) + 1 - i) / (2 * n + 4) := by
  have h : (i : ℝ) ≤ n + 1 := by exact_mod_cast hi
  simp only [alpha, ite_true]
  exact Real.sq_sqrt (div_nonneg (by linarith) (by positivity))

lemma alpha_false_sq (i : ℕ) : alpha n false i ^ 2 = ((n : ℝ) + 2 + i) * i / (n * (2 * i + 2)) := by
  simp only [alpha, Bool.false_eq_true, ite_false]
  exact Real.sq_sqrt (by positivity)

lemma beta_true_sq (i : ℕ) : beta n true i ^ 2 = ((n : ℝ) + 3 + i) / (2 * n + 4) := by
  simp only [beta, ite_true]
  exact Real.sq_sqrt (by positivity)

lemma beta_false_sq {i : ℕ} (hi : i ≤ n) :
    beta n false i ^ 2 = ((n : ℝ) - i) * (i + 2) / (n * (2 * i + 2)) := by
  have h : (i : ℝ) ≤ n := by exact_mod_cast hi
  simp only [beta, Bool.false_eq_true, ite_false]
  exact Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))

lemma yh_sq {h : ℕ} (hh : h ≤ n + 1) :
    yh n h ^ 2 = ((n : ℝ) + 1 - h) * (n + 2 + h) * h * (h + 1) / 16 := by
  have h' : (h : ℝ) ≤ n + 1 := by exact_mod_cast hh
  have : 0 ≤ (n : ℝ) + 1 - h := by linarith
  rw [yh, mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma xh_sq : xh n ^ 2 = (n : ℝ) * (n + 2) / 16 := by
  rw [xh, mul_pow, Real.sq_sqrt (by positivity)]; ring

lemma xh_eq : xh n = sixX n := by rw [xh, sixX]; ring

lemma xh_pos (hn : 1 ≤ n) : 0 < xh n := by rw [xh_eq]; exact sixX_pos hn

lemma pos_of_sq {a b : ℝ} (ha : 0 ≤ a) (h : a ^ 2 = b) (hb : 0 < b) : 0 < a :=
  lt_of_le_of_ne ha fun h0 => by rw [← h0] at h; norm_num at h; linarith

lemma alpha_true_pos {i : ℕ} (hi : i ≤ n) : 0 < alpha n true i := by
  have h : (i : ℝ) ≤ n := by exact_mod_cast hi
  exact pos_of_sq (alpha_nonneg _ _) (alpha_true_sq (by omega)) (div_pos (by linarith) (by positivity))

lemma alpha_false_pos {i : ℕ} (hn : 1 ≤ n) (hi : 1 ≤ i) : 0 < alpha n false i := by
  have h : (0 : ℝ) < i := by exact_mod_cast hi
  have h' : (0 : ℝ) < n := by exact_mod_cast hn
  exact pos_of_sq (alpha_nonneg _ _) (alpha_false_sq i) (by positivity)

lemma beta_true_pos (i : ℕ) : 0 < beta n true i :=
  pos_of_sq (beta_nonneg _ _) (beta_true_sq i) (by positivity)

lemma beta_false_pos {i : ℕ} (hi : i < n) : 0 < beta n false i := by
  have h : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := by positivity
  have h' : (0 : ℝ) < n := by linarith
  have : (0 : ℝ) < n - i := by linarith
  exact pos_of_sq (beta_nonneg _ _) (beta_false_sq hi.le) (by positivity)

lemma yh_pos {h : ℕ} (h1 : 1 ≤ h) (h2 : h ≤ n) : 0 < yh n h := by
  have a : (1 : ℝ) ≤ h := by exact_mod_cast h1
  have b : (h : ℝ) ≤ n := by exact_mod_cast h2
  have : 0 < (n : ℝ) + 1 - h := by linarith
  exact pos_of_sq (yh_nonneg _) (yh_sq (by omega)) (by positivity)

lemma yh_zero : yh n 0 = 0 := by simp [yh]
lemma yh_end : yh n (n + 1) = 0 := by simp [yh]
lemma alpha_false_zero : alpha n false 0 = 0 := by simp [alpha]
lemma beta_false_end : beta n false n = 0 := by simp [beta]

lemma unit_sq (hn : 1 ≤ n) (ρ : Bool) {i : ℕ} (hi : i ≤ n) : alpha n ρ i ^ 2 + beta n ρ i ^ 2 = 1 := by
  have h' : (0 : ℝ) < n := by exact_mod_cast hn
  cases ρ
  · rw [alpha_false_sq, beta_false_sq hi]; field_simp; ring
  · rw [alpha_true_sq (by omega), beta_true_sq]; field_simp; ring

lemma alpha_le_one (hn : 1 ≤ n) (ρ : Bool) {i : ℕ} (hi : i ≤ n) : alpha n ρ i ≤ 1 := by
  nlinarith [unit_sq hn ρ hi, alpha_nonneg (n := n) ρ i, sq_nonneg (beta n ρ i)]

lemma beta_le_one (hn : 1 ≤ n) (ρ : Bool) {i : ℕ} (hi : i ≤ n) : beta n ρ i ≤ 1 := by
  nlinarith [unit_sq hn ρ hi, beta_nonneg (n := n) ρ i, sq_nonneg (alpha n ρ i)]

lemma abs_sign (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

lemma abs_uA (ρ : Bool) (i : ℕ) : |uA n s ρ i| = alpha n ρ i := by
  rw [uA, abs_mul, abs_sign, one_mul, abs_of_nonneg (alpha_nonneg _ _)]
lemma abs_uB (ρ : Bool) (i : ℕ) : |uB n s ρ i| = beta n ρ i := by
  rw [uB, abs_mul, abs_sign, one_mul, abs_of_nonneg (beta_nonneg _ _)]
lemma abs_dY (ρ : Bool) (i : ℕ) : |dY n s ρ i| = yh n i := by
  rw [dY, abs_mul, abs_sign, one_mul, abs_of_nonneg (yh_nonneg _)]

lemma uA_ne {ρ : Bool} {i : ℕ} (hn : 1 ≤ n) (hi : i ≤ n) (h : ρ = true ∨ 1 ≤ i) : uA n s ρ i ≠ 0 := by
  rw [← abs_pos, abs_uA]
  cases ρ
  · exact alpha_false_pos hn (h.resolve_left (by simp))
  · exact alpha_true_pos hi
lemma uB_ne {ρ : Bool} {i : ℕ} (h : ρ = true ∨ i < n) : uB n s ρ i ≠ 0 := by
  rw [← abs_pos, abs_uB]
  cases ρ
  · exact beta_false_pos (h.resolve_left (by simp))
  · exact beta_true_pos i
lemma dY_ne {ρ : Bool} {i : ℕ} (h1 : 1 ≤ i) (h2 : i ≤ n) : dY n s ρ i ≠ 0 := by
  rw [← abs_pos, abs_dY]; exact yh_pos h1 h2
lemma dY_zero (ρ : Bool) : dY n s ρ 0 = 0 := by simp [dY, yh_zero]
lemma dY_end (ρ : Bool) : dY n s ρ (n + 1) = 0 := by simp [dY, yh_end]
lemma uA_zero : uA n s false 0 = 0 := by simp [uA, alpha_false_zero]
lemma uB_end : uB n s false n = 0 := by simp [uB, beta_false_end]

/-! ### The entries of the step matrices -/

lemma abs_xh : |xh n| = xh n := abs_of_nonneg (by unfold xh; positivity)

/-- **The printed moduli of the entries of `M₁(i)` and `M₂(i)`.** -/
theorem step_moduli (i : ℕ) :
    |a1 n s i| = yh n (i + 1) / (xh n * alpha n true (i + 1)) ∧
    |b1 n s i| = xh n * alpha n false (i + 1) * beta n false i / (yh n (i + 1) * beta n false (i + 1)) ∧
    |c1 n s i| = |a1 n s i| / beta n false (i + 1) ∧
    |a2 n s i| = yh n (i + 1) / (xh n * alpha n false (i + 1)) ∧
    |b2 n s i| = xh n * alpha n true (i + 1) * beta n true i / (yh n (i + 1) * beta n true (i + 1)) ∧
    |c2 n s i| = |a2 n s i| / beta n true (i + 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [a1, b1, c1, a2, b2, c2, abs_neg, abs_div, abs_mul, abs_uA, abs_uB, abs_dY, abs_xh]

/-- **The printed formulas of `ε₁(i)` and `ε₂(i)`.** For `i + 2 = n` the block `i + 2` is the last one. -/
theorem eps_formula {i : ℕ} (hi : i + 2 ≤ n) :
    eps1 n s i = xh n ^ 2 * alpha n false (i + 1) * alpha n true (i + 1) * beta n false i / yh n (i + 1) ^ 2 ∧
    eps2 n s i = xh n ^ 2 * alpha n true (i + 2) * beta n true (i + 1) * alpha n false (i + 2) *
      beta n false (i + 1) / yh n (i + 2) ^ 2 := by
  have hx := (xh_pos (n := n) (by omega)).ne'
  have y1 := (yh_pos (n := n) (h := i + 1) (by omega) (by omega)).ne'
  have y2 := (yh_pos (n := n) (h := i + 2) (by omega) hi).ne'
  have e1 := (alpha_true_pos (n := n) (i := i + 1) (by omega)).ne'
  have e2 := (alpha_true_pos (n := n) (i := i + 2) (by omega)).ne'
  have e3 := (alpha_false_pos (n := n) (i := i + 1) (by omega) (by omega)).ne'
  have e4 := (alpha_false_pos (n := n) (i := i + 2) (by omega) (by omega)).ne'
  have b1' := (beta_false_pos (n := n) (i := i + 1) (by omega)).ne'
  have b2' := (beta_true_pos (n := n) (i + 1)).ne'
  have b3' := (beta_true_pos (n := n) (i + 2)).ne'
  obtain ⟨m1, m2, m3, -, -, -⟩ := step_moduli (n := n) (s := s) i
  obtain ⟨-, -, -, m4, m5, m6⟩ := step_moduli (n := n) (s := s) (i + 1)
  constructor
  · rw [eps1, m3, m2, m1]; field_simp
  · rw [eps2, abs_mul, abs_mul, m6, m5, m4, m3, m1]
    simp only [add_assoc, Nat.reduceAdd]
    field_simp

lemma mul_le_one_aux {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

/-- `ε₁(i) ≤ x²/y_{i+1}²` and `ε₂(i) ≤ x²/y_{i+2}²`. -/
theorem eps_le {i : ℕ} (hi : i + 2 ≤ n) :
    eps1 n s i ≤ xh n ^ 2 / yh n (i + 1) ^ 2 ∧ eps2 n s i ≤ xh n ^ 2 / yh n (i + 2) ^ 2 := by
  obtain ⟨h1, h2⟩ := eps_formula (s := s) hi
  have hn : 1 ≤ n := by omega
  have key : ∀ {a b c d : ℝ}, 0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → a ≤ 1 → b ≤ 1 → c ≤ 1 → d ≤ 1 →
      xh n ^ 2 * a * b * c * d ≤ xh n ^ 2 := by
    intro a b c d ha hb hc hd ha' hb' hc' hd'
    calc _ = xh n ^ 2 * (a * b * (c * d)) := by ring
      _ ≤ xh n ^ 2 * 1 := by
        gcongr
        exact mul_le_one_aux (mul_le_one_aux ha' hb hb') (by positivity) (mul_le_one_aux hc' hd hd')
      _ = _ := mul_one _
  rw [h1, h2]
  constructor
  · gcongr
    simpa using key (d := 1) (alpha_nonneg false (i + 1)) (alpha_nonneg true (i + 1)) (beta_nonneg false i)
      zero_le_one (alpha_le_one hn _ (by omega)) (alpha_le_one hn _ (by omega)) (beta_le_one hn _ (by omega)) le_rfl
  · gcongr
    exact key (alpha_nonneg _ _) (beta_nonneg _ _) (alpha_nonneg _ _) (beta_nonneg _ _)
      (alpha_le_one hn _ hi) (beta_le_one hn _ (by omega)) (alpha_le_one hn _ hi) (beta_le_one hn _ (by omega))

/-! ### Lemma H.3 -/

lemma det_NN (i : ℕ) : (NN n s i).det = a1 n s i * b1 n s i * (a2 n s (i + 1) * b2 n s (i + 1)) := by
  rw [NN, det_mul, M1, M2, det_fin_two_of, det_fin_two_of]; ring

/-- **Lemma H.3, the two-step factors**, for every `i` for which `N(i)` acts between blocks of the ladder. -/
theorem det_NN_sq {i : ℕ} (hi : i + 2 ≤ n) :
    |(NN n s i).det| ^ 2 = ((n : ℝ) + 3 + i) / (n + 5 + i) := by
  have hx := (xh_pos (n := n) (by omega)).ne'
  have y1 := (yh_pos (n := n) (h := i + 1) (by omega) (by omega)).ne'
  have y2 := (yh_pos (n := n) (h := i + 2) (by omega) hi).ne'
  have e1 := (alpha_true_pos (n := n) (i := i + 1) (by omega)).ne'
  have e2 := (alpha_true_pos (n := n) (i := i + 2) (by omega)).ne'
  have e3 := (alpha_false_pos (n := n) (i := i + 1) (by omega) (by omega)).ne'
  have e4 := (alpha_false_pos (n := n) (i := i + 2) (by omega) (by omega)).ne'
  have b1' := (beta_false_pos (n := n) (i := i + 1) (by omega)).ne'
  have b2' := (beta_true_pos (n := n) (i + 1)).ne'
  have b3' := (beta_true_pos (n := n) (i + 2)).ne'
  obtain ⟨m1, m2, -, -, -, -⟩ := step_moduli (n := n) (s := s) i
  obtain ⟨-, -, -, m4, m5, -⟩ := step_moduli (n := n) (s := s) (i + 1)
  have e : |(NN n s i).det| = alpha n false (i + 1) * beta n false i * (alpha n true (i + 2) * beta n true (i + 1)) /
      (alpha n true (i + 1) * beta n false (i + 1) * (alpha n false (i + 2) * beta n true (i + 2))) := by
    rw [det_NN, abs_mul, abs_mul, abs_mul, m1, m2, m4, m5]
    simp only [add_assoc, Nat.reduceAdd]
    field_simp
  rw [e, div_pow]
  simp only [mul_pow]
  rw [alpha_false_sq, alpha_false_sq, beta_true_sq, beta_true_sq, alpha_true_sq (by omega), alpha_true_sq (by omega),
    beta_false_sq (by omega), beta_false_sq (by omega)]
  have g1 : (i : ℝ) + 2 ≤ n := by exact_mod_cast hi
  have g0 : (0 : ℝ) ≤ i := by positivity
  have k1 : (n : ℝ) - (i + 1) ≠ 0 := by linarith
  have k2 : (n : ℝ) + 1 - (i + 1) ≠ 0 := by linarith
  have k3 : (n : ℝ) ≠ 0 := by linarith
  have k4 : (n : ℝ) - i ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma det_pairs_sq {k : ℕ} (hk : 2 * k + 2 ≤ n) :
    |(pairs n s k).det| ^ 2 = ((n : ℝ) + 5) / (n + 5 + 2 * k) := by
  induction k with
  | zero => simp only [pairs, det_one, abs_one, one_pow]; field_simp; push_cast; ring
  | succ k ih =>
    rw [pairs, det_mul, abs_mul, mul_pow, det_NN_sq (by omega), ih (by omega)]
    push_cast
    field_simp
    ring

/-- **Lemma H.3, the rest of the transfer matrix.** For `n = 1` there is no pair of steps, and the formula would
give `√(3/2)`. -/
theorem det_Trest {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (s : Signs) :
    |(Trest n s).det| = √(((n : ℝ) + 5) / (2 * n + 2)) ∧ √(((n : ℝ) + 5) / (2 * n + 2)) ≤ 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := by obtain ⟨m, rfl⟩ := ho; exact ⟨m - 1, by omega⟩
  constructor
  · rw [← Real.sqrt_sq (abs_nonneg _), Trest, show (2 * k + 3 - 3) / 2 = k by omega, det_pairs_sq (by omega)]
    congr 2; push_cast; ring
  · refine Real.sqrt_le_one.2 ?_
    rw [div_le_one (by positivity)]
    push_cast; nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-! ### The grouping in pairs -/

lemma steps_pairs (k : ℕ) : steps n s (2 * k + 2) = pairs n s k * NN n s 0 := by
  induction k with
  | zero =>
    have h1 : ¬ Even (0 + 1) := by decide
    simp only [steps, pairs, h1, ite_false, NN, one_mul, Matrix.mul_one]; simp
  | succ k ih =>
    have h1 : Even (2 * k + 2) := ⟨k + 1, by ring⟩
    have h2 : ¬ Even (2 * k + 2 + 1) := by rw [Nat.not_even_iff_odd]; exact h1.add_one
    rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 1 + 1 by ring, steps, steps, ih, pairs]
    simp only [h1, h2, ite_true, ite_false]
    rw [show NN n s (2 * (k + 1)) = M2 n s (2 * k + 2 + 1) * M1 n s (2 * k + 2) from rfl]
    simp only [Matrix.mul_assoc]

/-- `𝖳 = 𝖳_rest 𝖳_left` with `𝖳_left = N(0)`, for odd `n ≥ 3`. -/
theorem TT_eq {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) (s : Signs) : TT n s = Trest n s * NN n s 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 3 := by obtain ⟨m, rfl⟩ := ho; exact ⟨m - 1, by omega⟩
  rw [TT, Trest, show 2 * k + 3 - 1 = 2 * k + 2 by omega, show (2 * k + 3 - 3) / 2 = k by omega, steps_pairs]

/-- For `n = 1` the product is empty. -/
theorem TT_one (s : Signs) : TT 1 s = 1 := rfl

theorem det_NN_ne {i : ℕ} (hi : i + 2 ≤ n) : (NN n s i).det ≠ 0 := by
  intro h
  have := det_NN_sq (s := s) hi
  rw [h] at this
  have h2 : 0 < ((n : ℝ) + 3 + i) / (n + 5 + i) := by positivity
  rw [← this] at h2; norm_num at h2

/-- The transfer matrix has a nonzero determinant. -/
theorem det_TT_ne {n : ℕ} (ho : Odd n) (s : Signs) : (TT n s).det ≠ 0 := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 1 := by obtain ⟨m, rfl⟩ := ho; omega
    rw [TT_one, det_one]; exact one_ne_zero
  · rw [TT_eq h ho, det_mul]
    refine mul_ne_zero (fun h0 => ?_) (det_NN_ne (by omega))
    have := (det_Trest h ho s).1
    rw [h0, abs_zero] at this
    have h2 : 0 < √(((n : ℝ) + 5) / (2 * n + 2)) := by positivity
    linarith

end VolumeGap.AppH
