/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`), Lemmas E.5, E.6 and E.7: the inverse
of a bidiagonal path and the bounds of its Frobenius norm. The final statements are in `AppE.lean`.
-/
import VolumeGap.AppELin

namespace VolumeGap

open Matrix Finset

/-- The CR chain with `n` rows and `n` columns: `(D x)_b = q_b x_b + p_b x_{b+1}` for `b < n`, and
the term `p_{n-1} x_n` is absent. The paper's `b` runs over `lo, …, hi`; here `lo` is subtracted, so
`hi - c + 1` is `n - c`. The chain with `n = 0` is empty. -/
def crChain (n : ℕ) (q p : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun b c =>
  if (c : ℕ) = b then q b else if (c : ℕ) = b + 1 then p b else 0

/-- The RC chain with `n` rows and `n` columns: the rows are `R_lo, …, R_hi`, `n = hi - lo + 1`, and the columns are
`C_{lo+1}, …, C_{hi+1}`. The row `i` stands for `R_{lo+i}` and the column `j` for `C_{lo+1+j}`, so
`(D x)_{R_b} = q_b x_b + p_b x_{b+1}`, and the term `q_lo x_lo` is absent. -/
def rcChain (n : ℕ) (q p : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (j : ℕ) = i then p i else if (i : ℕ) = j + 1 then q i else 0

/-- The tall chain with `m + 1` rows and `m` columns: the rows are `R_lo, …, R_hi`, `m = hi - lo`, and the
columns are `C_{lo+1}, …, C_hi`. The row `i` stands for `R_{lo+i}` and the column `j` for `C_{lo+1+j}`, so
`(D x)_{R_b} = q_b x_b + p_b x_{b+1}`, and the terms `q_lo x_lo` and `p_hi x_{hi+1}` are absent. -/
def tallChain (m : ℕ) (q p : ℕ → ℝ) : Matrix (Fin (m + 1)) (Fin m) ℝ := fun i j =>
  if (j : ℕ) = i then p i else if (i : ℕ) = j + 1 then q i else 0

/-- The sum of a function on `Fin n` that is supported on at most two points. -/
lemma sum_two {n : ℕ} (f : ℕ → ℝ) (i : ℕ) (A B : ℝ) :
    ∑ j : Fin n, (if (j : ℕ) = i then A else if (j : ℕ) = i + 1 then B else 0) * f j =
      (if i < n then A * f i else 0) + (if i + 1 < n then B * f (i + 1) else 0) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if j = i then A else if j = i + 1 then B else 0) * f j) n]
  have : ∀ j, (if j = i then A else if j = i + 1 then B else 0) * f j =
      (if j = i then A * f j else 0) + (if j = i + 1 then B * f j else 0) := fun j => by
    split_ifs <;> first | omega | ring
  simp only [this, sum_add_distrib, sum_ite_eq', mem_range]

/-- The inverse of the CR chain: the entry in the row `c` and the column `k`. -/
noncomputable def crInv (q p : ℕ → ℝ) (c k : ℕ) : ℝ :=
  if c ≤ k then (q k)⁻¹ * ∏ t ∈ Ico c k, (-(p t / q t)) else 0

lemma crInv_self (q p : ℕ → ℝ) (k : ℕ) : crInv q p k k = (q k)⁻¹ := by simp [crInv]

lemma crInv_step {q p : ℕ → ℝ} {c k : ℕ} (hq : q c ≠ 0) (h : c < k) :
    q c * crInv q p c k + p c * crInv q p (c + 1) k = 0 := by
  rw [crInv, crInv, ite_eq_left h.le, ite_eq_left (show c + 1 ≤ k from h), prod_eq_prod_Ico_succ_bot h]
  field_simp
  ring

lemma crChain_mul_inv {n : ℕ} {q p : ℕ → ℝ} (hq : ∀ b < n, q b ≠ 0) :
    crChain n q p * (Matrix.of fun c k : Fin n => crInv q p c k) = 1 := by
  ext b k
  rw [Matrix.mul_apply]
  simp only [crChain, Matrix.of_apply]
  rw [sum_two (fun j => crInv q p j k) b (q b) (p b), ite_eq_left b.2, Matrix.one_apply]
  have hb := hq b b.2
  rcases lt_trichotomy (b : ℕ) k with h | h | h
  · rw [ite_eq_left (show (b : ℕ) + 1 < n by omega), crInv_step hb h,
      ite_eq_right (show ¬b = k by intro h'; rw [h'] at h; omega)]
  · obtain rfl : b = k := Fin.ext h
    rw [crInv_self, mul_inv_cancel₀ hb, ite_eq_left rfl]
    simp [crInv]
  · rw [ite_eq_right (show ¬b = k by intro h'; rw [h'] at h; omega)]
    have e1 : crInv q p b k = 0 := by rw [crInv, ite_eq_right (by omega)]
    have e2 : crInv q p (b + 1) k = 0 := by rw [crInv, ite_eq_right (by omega)]
    rw [e1, e2, mul_zero, mul_zero, ite_self, add_zero]

theorem crChain_inv {n : ℕ} {q p : ℕ → ℝ} (hq : ∀ b < n, q b ≠ 0) :
    (crChain n q p)⁻¹ = Matrix.of fun c k : Fin n => crInv q p c k :=
  Matrix.inv_eq_right_inv (crChain_mul_inv hq)

lemma crChain_inv_mul {n : ℕ} {q p : ℕ → ℝ} (hq : ∀ b < n, q b ≠ 0) :
    (crChain n q p)⁻¹ * crChain n q p = 1 := by
  rw [crChain_inv hq]; exact mul_eq_one_comm.1 (crChain_mul_inv hq)

/-- The two forms of the entry: the same-row and the same-column ratios. -/
lemma prod_shift {q p : ℕ → ℝ} {n c k : ℕ} (hq : ∀ b < n, 0 < q b) (hck : c ≤ k) (hk : k < n) :
    (q k)⁻¹ * ∏ t ∈ Ico c k, |p t / q t| = (q c)⁻¹ * ∏ t ∈ Ico c k, |p t / q (t + 1)| := by
  induction k, hck using Nat.le_induction with
  | base => simp
  | succ k hck ih =>
    have h1 := hq k (by omega)
    have h2 := hq (k + 1) hk
    rw [prod_Ico_succ_top hck, prod_Ico_succ_top hck, ← mul_assoc (q c)⁻¹, ← ih (by omega), abs_div, abs_div,
      abs_of_pos h1, abs_of_pos h2]
    field_simp

/-- **Lemma E.5**, the entries. -/
theorem crInv_abs {q p : ℕ → ℝ} {n c k : ℕ} (hq : ∀ b < n, 0 < q b) (hck : c ≤ k) (hk : k < n) :
    |crInv q p c k| = (q c)⁻¹ * ∏ t ∈ Ico c k, √(p t ^ 2 / q (t + 1) ^ 2) := by
  rw [crInv, ite_eq_left hck, abs_mul, abs_of_pos (inv_pos.2 (hq k hk)), abs_prod]
  simp only [abs_neg, ← div_pow, Real.sqrt_sq_eq_abs]
  exact prod_shift hq hck hk

lemma crInv_sq {q p : ℕ → ℝ} {n c k : ℕ} (hq : ∀ b < n, 0 < q b) (hck : c ≤ k) (hk : k < n) :
    crInv q p c k ^ 2 = (q c ^ 2)⁻¹ * ∏ t ∈ Ico c k, (p t ^ 2 / q (t + 1) ^ 2) := by
  rw [← sq_abs, crInv_abs hq hck hk, mul_pow, inv_pow, ← prod_pow]
  congr 1
  exact prod_congr rfl fun t _ => Real.sq_sqrt (by positivity)

/-- The bound of the entry `(c, k)` with `ℓ_c ≤ q_c²`. -/
noncomputable def crBound (ℓ p : ℕ → ℝ) (c k : ℕ) : ℝ :=
  if c ≤ k then (ℓ c)⁻¹ * ∏ t ∈ Ico c k, (p t ^ 2 / ℓ (t + 1)) else 0

lemma crInv_sq_le_bound {q p ℓ : ℕ → ℝ} {n c k : ℕ} (hq : ∀ b < n, 0 < q b) (hℓ : ∀ b < n, 0 < ℓ b)
    (hℓq : ∀ b < n, ℓ b ≤ q b ^ 2) (hk : k < n) : crInv q p c k ^ 2 ≤ crBound ℓ p c k := by
  unfold crBound
  split_ifs with hck
  · rw [crInv_sq hq hck hk]
    refine mul_le_mul (inv_anti₀ (hℓ c (by omega)) (hℓq c (by omega))) ?_ (prod_nonneg fun t _ => by positivity)
      (inv_nonneg.2 (hℓ c (by omega)).le)
    refine prod_le_prod₀ (fun t _ => by positivity) fun t ht => ?_
    have := (mem_Ico.1 ht).2
    exact div_le_div_of_nonneg_left (sq_nonneg _) (hℓ _ (by omega)) (hℓq _ (by omega))
  · simp [crInv, hck]

/-- The forward recursion: `Φ_k` is the sum of the column `k` of the bounds. -/
lemma crBound_forward {ℓ p Φ : ℕ → ℝ} {n : ℕ} (h0 : 0 < n → Φ 0 = 1 / ℓ 0)
    (h : ∀ k, k + 1 < n → Φ (k + 1) = (p k ^ 2 * Φ k + 1) / ℓ (k + 1)) {k : ℕ} (hk : k < n) :
    Φ k = ∑ c ∈ range (k + 1), crBound ℓ p c k := by
  induction k with
  | zero => simp [crBound, h0 hk]
  | succ k ih =>
    rw [h k hk, ih (by omega), sum_range_succ _ (k + 1), add_div, mul_div_right_comm, mul_sum]
    congr 1
    · refine sum_congr rfl fun c hc => ?_
      have hc' : c ≤ k := by have := mem_range.1 hc; omega
      rw [crBound, crBound, ite_eq_left hc', ite_eq_left (by omega), prod_Ico_succ_top hc']
      ring
    · simp [crBound]

/-- The backward recursion: `R_c` is the sum of the row `c` of the bounds. -/
lemma crBound_backward {ℓ p R : ℕ → ℝ} {n : ℕ} (h0 : R n = 0)
    (h : ∀ c < n, R c = (1 + p c ^ 2 * R (c + 1)) / ℓ c) {c : ℕ} (hc : c ≤ n) :
    R c = ∑ k ∈ Ico c n, crBound ℓ p c k := by
  induction hd : n - c generalizing c with
  | zero => obtain rfl : c = n := by omega
            simp [h0]
  | succ d ih =>
    have hc' : c < n := by omega
    rw [h c hc', ih (c := c + 1) (by omega) (by omega), sum_eq_sum_Ico_succ_bot hc', add_div, mul_div_right_comm, mul_sum]
    congr 1
    · simp [crBound]
    · refine sum_congr rfl fun k hk => ?_
      have hk' := (mem_Ico.1 hk).1
      rw [crBound, crBound, ite_eq_left hk', ite_eq_left (by omega), prod_eq_prod_Ico_succ_bot (show c < k by omega)]
      ring

end VolumeGap
