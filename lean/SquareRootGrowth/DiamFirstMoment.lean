/-
"Square-root growth for four outer spins of bounded diameter", Section 4, estimate (detect): the localized moments of the
basic regular solutions form a triangular matrix, so `m` small moments bound a homogeneous solution of the model.
-/
import SquareRootGrowth.DiamFirstHom
import SquareRootGrowth.DiamFaces

namespace SquareRootGrowth.Diam.First

open Finset Polynomial

/-- Summation by parts along a row. -/
lemma parts_one {N : ℕ} {Q : ℝ[X]} (h : Q.natDegree < N) (f : ℝ → ℝ) :
    ∑ i ∈ range (N + 1), f i * ((X - 1) * Q).coeff i = ∑ i ∈ range N, (fwdDiff (1 : ℝ) f) i * Q.coeff i := by
  have e : ∀ i, ((X - 1) * Q).coeff (i + 1) = Q.coeff i - Q.coeff (i + 1) := fun i => by
    rw [sub_mul, one_mul, coeff_sub, coeff_X_mul]
  have e0 : ((X - 1) * Q).coeff 0 = -Q.coeff 0 := by rw [sub_mul, one_mul, coeff_sub]; simp
  rw [sum_range_succ', e0, sum_congr rfl fun i _ => by rw [e i]]
  simp only [fwdDiff, mul_sub, sub_mul, sum_sub_distrib]
  have h1 : ∑ i ∈ range N, f i * Q.coeff i + f N * Q.coeff N = ∑ i ∈ range N, f ((i + 1 : ℕ) : ℝ) * Q.coeff (i + 1) +
      f ((0 : ℕ) : ℝ) * Q.coeff 0 := by rw [← sum_range_succ, sum_range_succ']
  rw [coeff_eq_zero_of_natDegree_lt h, mul_zero, add_zero] at h1
  rw [h1]; push_cast; ring

lemma parts_iter (r : ℕ) : ∀ {N : ℕ} {Q : ℝ[X]} (_ : Q.natDegree < N) (f : ℝ → ℝ),
    ∑ i ∈ range (N + r), f i * ((X - 1) ^ r * Q).coeff i = ∑ i ∈ range N, ((fwdDiff (1 : ℝ))^[r] f) i * Q.coeff i := by
  induction r with
  | zero => intro N Q _ f; simp
  | succ r ih =>
    intro N Q h f
    have h1 : ((X - 1) * Q).natDegree < N + 1 := by
      refine lt_of_le_of_lt natDegree_mul_le ?_
      rw [show (X - 1 : ℝ[X]) = X - C 1 by simp, natDegree_X_sub_C]; omega
    rw [show N + (r + 1) = N + 1 + r by ring, show (X - 1 : ℝ[X]) ^ (r + 1) * Q = (X - 1) ^ r * ((X - 1) * Q) by ring,
      ih h1, parts_one h, Function.iterate_succ_apply']

/-- The differences of a power of a linear function. -/
lemma lin_diff {a b : ℝ} (ha : a ≠ 0) (j : ℕ) :
    (∀ r, j < r → (fwdDiff (1 : ℝ))^[r] (fun x : ℝ => (a * x + b) ^ j) = 0) ∧
      (fwdDiff (1 : ℝ))^[j] (fun x : ℝ => (a * x + b) ^ j) = fun _ => a ^ j * (j.factorial : ℝ) := by
  set P : ℝ[X] := (C a * X + C b) ^ j with hP
  have e : (fun x : ℝ => (a * x + b) ^ j) = P.eval := by funext x; rw [hP]; simp
  have hd : P.natDegree = j := by rw [hP, natDegree_pow, natDegree_linear ha, mul_one]
  have hl : P.leadingCoeff = a ^ j := by rw [hP, leadingCoeff_pow, leadingCoeff_linear ha]
  rw [e]
  refine ⟨fun r hr => fwdDiff_iter_eq_zero_of_degree_lt (by rw [hd]; exact hr), ?_⟩
  have := fwdDiff_iter_degree_eq_factorial P
  rw [hd, hl] at this
  rw [this]; funext x; simp

/-- The localized moment at the scale `T`, over the rows `i + l ≤ R + 1`. -/
noncomputable def mT (T : ℝ) (R : ℕ) (w : ℕ → ℕ → ℝ) (j : ℕ) : ℝ :=
  (∑ n ∈ range (R + 2), ∑ i ∈ range (n + 1), bump (((n : ℝ) - 1) / T) * ((2 * (i : ℝ) - n) / T) ^ j * w i (n - i)) / T ^ 2

lemma bump_nn (x : ℝ) : 0 ≤ bump x := le_max_left _ _
lemma bump_le1 (x : ℝ) : bump x ≤ 1 := max_le zero_le_one (by linarith [abs_nonneg (4 * x - 3)])

lemma mT_sub (T : ℝ) (R : ℕ) (w w' : ℕ → ℕ → ℝ) (j : ℕ) : mT T R (fun i l => w i l - w' i l) j = mT T R w j - mT T R w' j := by
  unfold mT; rw [← sub_div, ← sum_sub_distrib]
  congr 1; refine sum_congr rfl fun n _ => ?_
  rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring

/-- The moments are bounded by the maximum. -/
lemma mT_le {T W : ℝ} {R : ℕ} (hT : 1 ≤ T) (hR : (R : ℝ) ≤ T) (hW : 0 ≤ W) {w : ℕ → ℕ → ℝ}
    (h0 : ∀ i l, i = 0 ∨ l = 0 → w i l = 0) (h : ∀ i l, i + l ≤ R + 1 → |w i l| ≤ W) (j : ℕ) : |mT T R w j| ≤ 9 * W := by
  have hT0 : 0 < T := by linarith
  unfold mT
  rw [abs_div, abs_of_pos (by positivity : 0 < T ^ 2), div_le_iff₀ (by positivity)]
  have hterm : ∀ n ∈ range (R + 2), |∑ i ∈ range (n + 1), bump (((n : ℝ) - 1) / T) * ((2 * (i : ℝ) - n) / T) ^ j * w i (n - i)| ≤
      3 * T * W := by
    intro n hn
    have hn' : n ≤ R + 1 := by have := mem_range.1 hn; omega
    have hnr : (n : ℝ) ≤ T + 1 := by have : (n : ℝ) ≤ R + 1 := by exact_mod_cast hn'
                                     linarith
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ W fun i hi => ?_).trans ?_)
    · have hi' : i ≤ n := by have := mem_range.1 hi; omega
      by_cases hc : i = 0 ∨ n - i = 0
      · rw [h0 _ _ hc, mul_zero, abs_zero]; exact hW
      push Not at hc
      have h1 : (1 : ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hc.1
      have h2 : (i : ℝ) + 1 ≤ n := by exact_mod_cast (by omega : i + 1 ≤ n)
      have h3 : |(2 * (i : ℝ) - n) / T| ≤ 1 := by
        rw [abs_div, abs_of_pos hT0, div_le_one hT0, abs_le]; constructor <;> linarith
      rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (bump_nn _)]
      have h4 := pow_le_one₀ (n := j) (abs_nonneg _) h3
      calc _ ≤ 1 * 1 * W := by
            refine mul_le_mul (mul_le_mul (bump_le1 _) h4 (by positivity) zero_le_one) (h _ _ (by omega)) (abs_nonneg _) (by norm_num)
        _ = W := by ring
    · rw [card_range, nsmul_eq_mul]; push_cast
      have : (n : ℝ) + 1 ≤ 3 * T := by linarith
      gcongr
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ hterm).trans ?_)
  rw [card_range, nsmul_eq_mul]; push_cast
  calc ((R : ℝ) + 2) * (3 * T * W) ≤ (3 * T) * (3 * T * W) := by gcongr; linarith
    _ = _ := by ring

/-- One row of a moment of a basic solution. -/
lemma row_mom {m r : ℕ} (hr : r < m) {T : ℝ} (hT : 0 < T) (n j : ℕ) :
    (j < r → ∑ i ∈ range (n + 1), ((2 * (i : ℝ) - n) / T) ^ j * Arr m (Bd r m) i (n - i) = 0) ∧
    (j = r → ∑ i ∈ range (n + 1), ((2 * (i : ℝ) - n) / T) ^ j * Arr m (Bd r m) i (n - i) =
      (2 / T) ^ j * (j.factorial : ℝ) * (nu m (n - 1) * (Bs m (n - 1)).eval 1)) := by
  have e1 : ∑ i ∈ range (n + 1), ((2 * (i : ℝ) - n) / T) ^ j * Arr m (Bd r m) i (n - i) =
      nu m (n - 1) * ∑ i ∈ range (n + 1), (fun x : ℝ => (2 / T * x + -(n / T)) ^ j) i * (Bd r m (n - 1)).coeff i := by
    rw [mul_sum]
    refine sum_congr rfl fun i hi => ?_
    have : i + (n - i) = n := by have := mem_range.1 hi; omega
    unfold Arr; rw [this]
    rw [show (2 * (i : ℝ) - n) / T = 2 / T * i + -(n / T) by ring]; ring
  rw [e1]
  by_cases hn : m ≤ n - 1
  · have hdeg : (Bs m (n - 1)).natDegree < n + 1 - r := by have := (Bs_row (m := m) (n - 1)).2; omega
    have h := parts_iter r hdeg (fun x : ℝ => (2 / T * x + -(n / T)) ^ j)
    rw [show n + 1 - r + r = n + 1 by omega] at h
    unfold Bd
    rw [h]
    obtain ⟨d1, d2⟩ := lin_diff (a := 2 / T) (b := -(n / T)) (by positivity) j
    constructor
    · intro hj; rw [d1 r hj]; simp
    · intro hj; subst hj; rw [d2, ← mul_sum, eval_eq_sum_range' hdeg]; simp; ring
  · rw [nu_lt (by omega)]; simp

lemma bump_half {x : ℝ} (h1 : 5 / 8 ≤ x) (h2 : x ≤ 7 / 8) : 1 / 2 ≤ bump x := by
  refine le_trans ?_ (le_max_right _ _)
  have : |4 * x - 3| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith
  linarith

/-- The size of the sum of a row. -/
lemma row_ge {m : ℕ} (hm : 1 ≤ m) : ∃ c : ℝ, 0 < c ∧ ∀ (T : ℝ) (k : ℕ), 8 ≤ T → 2 * m ≤ T → 5 / 8 * T ≤ k → k ≤ 7 / 8 * T →
    c * T ^ ((m : ℝ) + 1 / 2) ≤ nu m k * (Bs m k).eval 1 := by
  have hf : (0 : ℝ) < (2 * m).factorial := by exact_mod_cast Nat.factorial_pos _
  refine ⟨(1 / 2) ^ m * ((1 / (2 * (m + 1))) ^ (2 * m) / (2 * m).factorial), by positivity, fun T k hT hmT h1 h2 => ?_⟩
  have hT0 : 0 < T := by linarith
  have hmk' : (m : ℝ) ≤ k := by linarith
  have hmk : m ≤ k := by exact_mod_cast hmk'
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have g1 := nu_ge hmk
  have g2 : T ^ ((1 / 2 : ℝ) - m) ≤ ((k : ℝ) + 1) ^ ((1 / 2 : ℝ) - m) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
  have g3 := Bs_sum m hm hmk
  have g4 : (((k + m + 1 - 2 * m) ^ (2 * m) : ℕ) : ℝ) ≤ ((k + m).descFactorial (2 * m) : ℝ) := by
    exact_mod_cast Nat.pow_sub_le_descFactorial (k + m) (2 * m)
  have g5 : (((k + m + 1 - 2 * m : ℕ)) : ℝ) = (k : ℝ) - m + 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [Nat.cast_pow, g5, ← g3] at g4
  have g6 : (1 / (2 * ((m : ℝ) + 1)) * T) ^ (2 * m) ≤ (Bs m k).eval 1 * (2 * m).factorial := by
    refine (pow_le_pow_left₀ (by positivity) ?_ _).trans g4
    rw [one_div, inv_mul_le_iff₀ (by positivity)]; nlinarith
  have g7 : (1 / (2 * ((m : ℝ) + 1))) ^ (2 * m) / (2 * m).factorial * T ^ (2 * m) ≤ (Bs m k).eval 1 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hf, ← mul_pow]; exact g6
  have e : T ^ ((m : ℝ) + 1 / 2) = T ^ ((1 / 2 : ℝ) - m) * T ^ (2 * m) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hT0]; congr 1; push_cast; ring
  rw [e]
  calc _ = ((1 / 2) ^ m * T ^ ((1 / 2 : ℝ) - m)) * ((1 / (2 * ((m : ℝ) + 1))) ^ (2 * m) / (2 * m).factorial * T ^ (2 * m)) := by ring
    _ ≤ nu m k * (Bs m k).eval 1 :=
      mul_le_mul ((mul_le_mul_of_nonneg_left g2 (by positivity)).trans g1) g7 (by positivity) (nu_nonneg _ _)

end SquareRootGrowth.Diam.First
