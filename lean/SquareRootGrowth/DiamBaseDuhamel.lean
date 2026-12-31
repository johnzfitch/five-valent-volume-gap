/-
"Square-root growth for four outer spins of bounded diameter", Section 5: an array with two zero sides is the sum of its
residuals for the exact chain against the kernel (the displayed formula for `V_N` in the proof of Lemma (base)).
-/
import SquareRootGrowth.DiamBaseWave

namespace SquareRootGrowth.Diam.Wave

open Finset

variable {M : ℕ}

/-- The residual of an array for the chain. The site of `(i, l)` is `σ + i - l`. -/
noncomputable def rs (M : ℕ) (σ : ℤ) (w : ℕ → ℕ → ℝ) (j m : ℕ) : ℝ :=
  w (j + 1) (m + 1) + w j m - 2 * al M (σ + j - m) * w j (m + 1) - 2 * al M (σ + j - m + 1) * w (j + 1) m

/-- The coefficient of the source `(j, m)` in the value at `(i, l)`. -/
noncomputable def gk (M : ℕ) (σ : ℤ) (i l j m : ℕ) : ℝ := ker M ((i : ℤ) + l - 2 - j - m) (σ + i - l) (σ + j - m)

lemma gk_edge (σ : ℤ) {i l j m : ℕ} (hj : j ≤ i) (hm : m ≤ l) (h : j = i ∧ m < l ∨ m = l ∧ j < i) :
    gk M σ i l j m = 0 := by
  unfold gk
  have := ker_cone (M := M) (i + l - 1 - j - m) (σ + i - l) (σ + j - m) (by
    rcases abs_cases (σ + i - l - (σ + j - m)) with g | g <;> omega)
  rw [show ((i + l - 1 - j - m : ℕ) : ℤ) - 1 = (i : ℤ) + l - 2 - j - m by omega] at this
  exact this

/-- The sum of the residuals against the kernel. -/
noncomputable def dh (M : ℕ) (σ : ℤ) (r : ℕ → ℕ → ℝ) (i l : ℕ) : ℝ :=
  ∑ j ∈ range i, ∑ m ∈ range l, gk M σ i l j m * r j m

lemma dh_col (σ : ℤ) (r : ℕ → ℕ → ℝ) (i l : ℕ) :
    dh M σ r i (l + 1) = ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1), gk M σ i (l + 1) j m * r j m := by
  unfold dh
  rw [sum_range_succ, left_eq_add]
  exact sum_eq_zero fun m hm => by
    rw [gk_edge σ le_rfl (mem_range.1 hm).le (Or.inl ⟨rfl, mem_range.1 hm⟩), zero_mul]

lemma dh_row (σ : ℤ) (r : ℕ → ℕ → ℝ) (i l : ℕ) :
    dh M σ r (i + 1) l = ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1), gk M σ (i + 1) l j m * r j m := by
  unfold dh
  refine sum_congr rfl fun j hj => ?_
  rw [sum_range_succ, left_eq_add]
  rw [gk_edge σ (mem_range.1 hj).le le_rfl (Or.inr ⟨rfl, mem_range.1 hj⟩), zero_mul]

lemma dh_diag (σ : ℤ) (r : ℕ → ℕ → ℝ) (i l : ℕ) : dh M σ r i l = ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1),
    (gk M σ i l j m + if j = i ∧ m = l then ker M 0 (σ + i - l) (σ + i - l) else 0) * r j m := by
  have h1 : dh M σ r i l = ∑ j ∈ range (i + 1), ∑ m ∈ range l, gk M σ i l j m * r j m := by
    unfold dh
    rw [sum_range_succ, left_eq_add]
    exact sum_eq_zero fun m hm => by
      rw [gk_edge σ le_rfl (mem_range.1 hm).le (Or.inl ⟨rfl, mem_range.1 hm⟩), zero_mul]
  rw [h1]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_range_succ]
  have h2 : (gk M σ i l j l + if j = i ∧ l = l then ker M 0 (σ + i - l) (σ + i - l) else 0) = 0 := by
    by_cases hji : j = i
    · subst hji
      simp only [and_self, ite_true]
      unfold gk
      have h := ker_rec (M := M) (-1) (σ + j - l) (σ + j - l)
      rw [ker_neg_one, ker_neg_one] at h
      rw [show (j : ℤ) + l - 2 - j - l = -1 - 1 by ring]
      rw [show (-1 : ℤ) + 1 = 0 by ring] at h
      linarith
    · have := mem_range.1 hj
      rw [gk_edge σ (by omega) le_rfl (Or.inr ⟨rfl, by omega⟩), ite_eq_right (fun h => hji h.1), add_zero]
  rw [h2, zero_mul, add_zero]
  refine sum_congr rfl fun m hm => ?_
  rw [ite_eq_right (fun h => (mem_range.1 hm).ne h.2), add_zero]

/-- The sum satisfies the equation. -/
lemma rs_dh (σ : ℤ) (r : ℕ → ℕ → ℝ) (hr : ∀ j m : ℕ, σ + j - m < 0 → r j m = 0) (i l : ℕ) :
    rs M σ (dh M σ r) i l = r i l := by
  unfold rs
  rw [dh_col σ r i l, dh_row σ r i l, dh_diag σ r i l]
  unfold dh
  rw [mul_sum, mul_sum]
  simp_rw [mul_sum]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  simp_rw [← sum_add_distrib, ← sum_sub_distrib]
  have h : ∀ j m : ℕ, gk M σ (i + 1) (l + 1) j m * r j m +
      (gk M σ i l j m + if j = i ∧ m = l then ker M 0 (σ + i - l) (σ + i - l) else 0) * r j m -
        2 * al M (σ + i - l) * (gk M σ i (l + 1) j m * r j m) - 2 * al M (σ + i - l + 1) * (gk M σ (i + 1) l j m * r j m) =
      if m = l then (if j = i then r i l else 0) else 0 := by
    intro j m
    have e := ker_rec' (M := M) ((i : ℤ) + l - 1 - j - m) (σ + i - l) (σ + j - m)
    have e' : gk M σ (i + 1) (l + 1) j m + gk M σ i l j m =
        2 * al M (σ + i - l + 1) * gk M σ (i + 1) l j m + 2 * al M (σ + i - l) * gk M σ i (l + 1) j m := by
      unfold gk
      push_cast
      rw [show (i : ℤ) + 1 + (l + 1) - 2 - j - m = i + l - 1 - j - m + 1 by ring,
        show σ + ((i : ℤ) + 1) - (l + 1) = σ + i - l by ring, show (i : ℤ) + l - 2 - j - m = i + l - 1 - j - m - 1 by ring, e,
        show (i : ℤ) + 1 + l - 2 - j - m = i + l - 1 - j - m by ring, show σ + ((i : ℤ) + 1) - l = σ + i - l + 1 by ring,
        show (i : ℤ) + (l + 1) - 2 - j - m = i + l - 1 - j - m by ring, show σ + (i : ℤ) - (l + 1) = σ + i - l - 1 by ring]
    by_cases hc : j = i ∧ m = l
    · obtain ⟨rfl, rfl⟩ := hc
      simp only [and_self, ite_true]
      by_cases hn : σ + j - m < 0
      · rw [hr j m hn]; ring
      · rw [ker_zero, ite_eq_left ⟨rfl, by omega⟩]
        linear_combination r j m * e'
    · rw [ite_eq_right hc]
      have : (if m = l then (if j = i then r i l else 0) else 0) = 0 := by
        by_cases h1 : m = l
        · rw [ite_eq_left h1, ite_eq_right fun h2 => hc ⟨h2, h1⟩]
        · rw [ite_eq_right h1]
      rw [this]
      linear_combination r j m * e'
  simp_rw [h]
  simp

/-- **The representation.** An array with two zero sides, zero at the sites below the bottom label. -/
theorem duhamel (σ : ℤ) {w : ℕ → ℕ → ℝ} (h1 : ∀ l, w 0 l = 0) (h2 : ∀ i, w i 0 = 0)
    (h3 : ∀ i l : ℕ, σ + i - l < 0 → w i l = 0) (i l : ℕ) : w i l = dh M σ (rs M σ w) i l := by
  have hr : ∀ j m : ℕ, σ + j - m < 0 → rs M σ w j m = 0 := by
    intro j m h
    unfold rs
    rw [h3 (j + 1) (m + 1) (by push_cast; omega), h3 j m h, h3 j (m + 1) (by push_cast; omega), al_nonpos (z := σ + j - m + 1) (by omega)]
    ring
  induction i generalizing l with
  | zero => rw [h1]; simp [dh]
  | succ i ihi =>
    induction l with
    | zero => rw [h2]; simp [dh]
    | succ l ihl =>
      have h := rs_dh (M := M) σ (rs M σ w) hr i l
      unfold rs at h ⊢
      unfold rs at ihi ihl
      rw [← ihi l, ← ihi (l + 1), ← ihl] at h
      linarith

end SquareRootGrowth.Diam.Wave
