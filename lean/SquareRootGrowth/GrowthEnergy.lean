/-
"Square-root growth on the half-step family", Section 5: the exact identity (21), for arbitrary links `x`, `y` and
arbitrary weights `α`, `β` on the outputs. Nothing in this file depends on the spins.
-/
import Mathlib

namespace SquareRootGrowth

open Finset

section
variable (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (α β : ℕ → ℕ → ℝ)

/-- The four partial sums at an output. -/
def Ap (i l : ℕ) : ℝ := x (i + l + 1) * w (i + 1) (l + 1) - y (i - l) * w i (l + 1)
def Am (i l : ℕ) : ℝ := x (i + l) * w i l - y (i - l + 1) * w (i + 1) l
def Bp (i l : ℕ) : ℝ := x (i + l + 1) * w (i + 1) (l + 1) - y (i - l + 1) * w (i + 1) l
def Bm (i l : ℕ) : ℝ := x (i + l) * w i l - y (i - l) * w i (l + 1)

/-- Half-sums of the weights. -/
noncomputable def am (i l : ℕ) : ℝ := (α i l + α i (l + 1)) / 2
noncomputable def bm (i l : ℕ) : ℝ := (β i l + β (i + 1) l) / 2

/-- The diagonal (22) at the source `(i + 1, l + 1)`. -/
noncomputable def diagW (i l : ℕ) : ℝ :=
  am α i l * (x (i + l + 1) ^ 2 - y (i - l) ^ 2) - am α (i + 1) l * (x (i + l + 2) ^ 2 - y (i - l + 1) ^ 2)
    + bm β i l * (x (i + l + 1) ^ 2 - y (i - l + 1) ^ 2) - bm β i (l + 1) * (x (i + l + 2) ^ 2 - y (i - l) ^ 2)

/-- The squares (20). -/
noncomputable def sqA (i l : ℕ) : ℝ := (α i l - α i (l + 1)) / 2 * (Ap x y w i l ^ 2 + Am x y w i (l + 1) ^ 2)
noncomputable def sqB (i l : ℕ) : ℝ := (β i l - β (i + 1) l) / 2 * (Bp x y w i l ^ 2 + Bm x y w (i + 1) l ^ 2)

lemma sum_shift {f : ℕ → ℝ} (n : ℕ) (h0 : f 0 = 0) (hn : f n = 0) : ∑ i ∈ range n, f i = ∑ i ∈ range n, f (i + 1) := by
  have h1 := sum_range_succ f n
  have h2 := sum_range_succ' f n
  linarith

lemma sum_parts (c v : ℕ → ℝ) (n : ℕ) (h0 : v 0 = 0) (hn : v n = 0) :
    ∑ i ∈ range n, c i * (v (i + 1) - v i) = ∑ i ∈ range n, (c i - c (i + 1)) * v (i + 1) := by
  have h := sum_shift (f := fun i => c i * v i) n (by simp [h0]) (by simp [hn])
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [h]

variable {x y w}

lemma energyA {I K : ℕ} (hi0 : ∀ l, w 0 l = 0) (hI : ∀ l, w I l = 0) (hl0 : ∀ i, w i 0 = 0)
    (hK : ∀ i, w i (K + 1) = 0) :
    ∑ i ∈ range I, ∑ l ∈ range (K + 1), α i l * (Ap x y w i l ^ 2 - Am x y w i l ^ 2) =
      ∑ i ∈ range I, ∑ l ∈ range K, sqA x y w α i l + ∑ i ∈ range I, ∑ l ∈ range K,
        (am α i l * (x (i + l + 1) ^ 2 - y (i - l) ^ 2) - am α (i + 1) l * (x (i + l + 2) ^ 2 - y (i - l + 1) ^ 2))
          * w (i + 1) (l + 1) ^ 2 := by
  have h1 : ∀ i, ∑ l ∈ range (K + 1), α i l * (Ap x y w i l ^ 2 - Am x y w i l ^ 2) =
      ∑ l ∈ range K, sqA x y w α i l + ∑ l ∈ range K,
        am α i l * (x (i + l + 1) ^ 2 - y (i - l) ^ 2) * (w (i + 1) (l + 1) ^ 2 - w i (l + 1) ^ 2) := by
    intro i
    simp only [mul_sub, sum_sub_distrib]
    rw [sum_range_succ, sum_range_succ' (fun l => α i l * Am x y w i l ^ 2)]
    have e1 : Ap x y w i K = 0 := by simp [Ap, hK]
    have e2 : Am x y w i 0 = 0 := by simp [Am, hl0]
    rw [e1, e2, ← sum_sub_distrib, ← sum_add_distrib]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold sqA am Ap Am
    rw [show i + (l + 1) = i + l + 1 by ring, show ((i : ℤ) - ((l + 1 : ℕ) : ℤ) + 1) = i - l by push_cast; ring]
    ring
  rw [sum_congr rfl fun i _ => h1 i, sum_add_distrib]
  congr 1
  rw [sum_comm, sum_comm (s := range I)]
  refine sum_congr rfl fun l _ => ?_
  rw [sum_parts (fun i => am α i l * (x (i + l + 1) ^ 2 - y (i - l) ^ 2)) (fun i => w i (l + 1) ^ 2) I
    (by simp [hi0]) (by simp [hI])]
  refine sum_congr rfl fun i _ => ?_
  rw [show i + 1 + l + 1 = i + l + 2 by ring, show (((i + 1 : ℕ) : ℤ) - l) = i - l + 1 by push_cast; ring]

lemma energyB {I K : ℕ} (hi0 : ∀ l, w 0 l = 0) (hI : ∀ l, w I l = 0) (hl0 : ∀ i, w i 0 = 0)
    (hK : ∀ i, w i (K + 1) = 0) :
    ∑ i ∈ range I, ∑ l ∈ range (K + 1), β i l * (Bp x y w i l ^ 2 - Bm x y w i l ^ 2) =
      ∑ i ∈ range I, ∑ l ∈ range (K + 1), sqB x y w β i l + ∑ i ∈ range I, ∑ l ∈ range K,
        (bm β i l * (x (i + l + 1) ^ 2 - y (i - l + 1) ^ 2) - bm β i (l + 1) * (x (i + l + 2) ^ 2 - y (i - l) ^ 2))
          * w (i + 1) (l + 1) ^ 2 := by
  rw [sum_comm, sum_comm (s := range I) (t := range (K + 1))]
  have h1 : ∀ l, ∑ i ∈ range I, β i l * (Bp x y w i l ^ 2 - Bm x y w i l ^ 2) =
      ∑ i ∈ range I, sqB x y w β i l + ∑ i ∈ range I,
        bm β i l * (x (i + l + 1) ^ 2 - y (i - l + 1) ^ 2) * (w (i + 1) (l + 1) ^ 2 - w (i + 1) l ^ 2) := by
    intro l
    simp only [mul_sub, sum_sub_distrib]
    rw [sum_shift (f := fun i => β i l * Bm x y w i l ^ 2) I (by simp [Bm, hi0]) (by simp [Bm, hI]),
      ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold sqB bm Bp Bm
    rw [show i + 1 + l = i + l + 1 by ring, show (((i + 1 : ℕ) : ℤ) - l) = i - l + 1 by push_cast; ring]
    ring
  rw [sum_congr rfl fun l _ => h1 l, sum_add_distrib]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_parts (fun l => bm β i l * (x (i + l + 1) ^ 2 - y (i - l + 1) ^ 2)) (fun l => w (i + 1) l ^ 2) (K + 1)
    (by simp [hl0]) (by simp [hK]), sum_range_succ, hK]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [show i + (l + 1) + 1 = i + l + 2 by ring, show ((i : ℤ) - ((l + 1 : ℕ) : ℤ) + 1) = i - l by push_cast; ring]

/-- **The identity (21)** with (22) on a full rectangle. -/
theorem energy_identity {I K : ℕ} (hi0 : ∀ l, w 0 l = 0) (hI : ∀ l, w I l = 0) (hl0 : ∀ i, w i 0 = 0)
    (hK : ∀ i, w i (K + 1) = 0) :
    ∑ i ∈ range I, ∑ l ∈ range (K + 1), (α i l * (Ap x y w i l ^ 2 - Am x y w i l ^ 2) +
        β i l * (Bp x y w i l ^ 2 - Bm x y w i l ^ 2)) =
      ∑ i ∈ range I, ∑ l ∈ range K, sqA x y w α i l + ∑ i ∈ range I, ∑ l ∈ range (K + 1), sqB x y w β i l +
        ∑ i ∈ range I, ∑ l ∈ range K, diagW x y α β i l * w (i + 1) (l + 1) ^ 2 := by
  simp only [sum_add_distrib]
  rw [energyA α hi0 hI hl0 hK, energyB β hi0 hI hl0 hK]
  have : ∑ i ∈ range I, ∑ l ∈ range K, diagW x y α β i l * w (i + 1) (l + 1) ^ 2 =
      ∑ i ∈ range I, ∑ l ∈ range K,
        (am α i l * (x (i + l + 1) ^ 2 - y (i - l) ^ 2) - am α (i + 1) l * (x (i + l + 2) ^ 2 - y (i - l + 1) ^ 2))
          * w (i + 1) (l + 1) ^ 2 + ∑ i ∈ range I, ∑ l ∈ range K,
        (bm β i l * (x (i + l + 1) ^ 2 - y (i - l + 1) ^ 2) - bm β i (l + 1) * (x (i + l + 2) ^ 2 - y (i - l) ^ 2))
          * w (i + 1) (l + 1) ^ 2 := by
    simp only [← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
    unfold diagW; ring
  rw [this]; ring

end
end SquareRootGrowth
