/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (h), all spins at most `19`: the window of the elimination as one
number, `W = n + 1` rows of `W` lanes, and what a step does to its lanes.
-/
import VolumeGap.SmallRangeLanes

namespace VolumeGap.SmallRange

open Finset

/-- The window with the lanes `a i j`. -/
def L2 (W : ℕ) (a : ℕ → ℕ → ℕ) : ℕ := lan (81 * W) W fun j => lan 81 W fun i => a i j

lemma L2_eq (W : ℕ) (a : ℕ → ℕ → ℕ) :
    L2 W a = ∑ j ∈ range W, ∑ i ∈ range W, a i j * 2 ^ (81 * i + 81 * W * j) := by
  unfold L2 lan
  refine sum_congr rfl fun j _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun i _ => by rw [pow_add]; ring

lemma L2_congr {W : ℕ} {a b : ℕ → ℕ → ℕ} (h : ∀ i < W, ∀ j < W, a i j = b i j) : L2 W a = L2 W b :=
  lan_congr fun j hj => lan_congr fun i hi => h i hi j hj

lemma L2_land {W : ℕ} {a b : ℕ → ℕ → ℕ} (ha : ∀ i < W, ∀ j < W, a i j < 2 ^ 81) (hb : ∀ i < W, ∀ j < W, b i j < 2 ^ 81) :
    Nat.land (L2 W a) (L2 W b) = L2 W fun i j => Nat.land (a i j) (b i j) := by
  unfold L2
  rw [lan_land (fun j hj => lan_lt fun i hi => ha i hi j hj) fun j hj => lan_lt fun i hi => hb i hi j hj]
  exact lan_congr fun j hj => lan_land (fun i hi => ha i hi j hj) fun i hi => hb i hi j hj

/-- The row of the pivot. -/
lemma L2_row {n : ℕ} {a : ℕ → ℕ → ℕ} {b : ℕ → ℕ} (ha : ∀ i < n + 1, ∀ j < n + 1, a i j < 2 ^ 81)
    (hb : ∀ i < n + 1, a i n = 2 ^ 34 * b i) :
    Nat.shiftRight (L2 (n + 1) a) (81 * ((n + 1) * n) + 34) = lan 81 (n + 1) b := by
  change L2 (n + 1) a >>> _ = _
  rw [Nat.shiftRight_eq_div_pow, pow_add, ← Nat.div_div_eq_div_mul]
  have h1 : L2 (n + 1) a / 2 ^ (81 * ((n + 1) * n)) = lan 81 (n + 1) fun i => a i n := by
    unfold L2
    rw [lan_succ, ← mul_assoc, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt, add_zero]
    exact lan_lt fun j hj => lan_lt fun i hi => ha i hi j (by omega)
  rw [h1, lan_congr hb, ← mul_lan, Nat.mul_div_cancel_left _ (by positivity)]

/-- The lanes of the window after a step. -/
def nxt (z : ℕ → ℕ → ℕ) (g : ℕ) (i j : ℕ) : ℕ :=
  if i = 0 then (if j = 0 then 2 ^ 80 + g else 2 ^ 80) else if j = 0 then 2 ^ 80 else z (i - 1) (j - 1)

lemma L2_shift {n : ℕ} {z : ℕ → ℕ → ℕ} (h1 : ∀ i, z i n = 0) (h2 : ∀ j, z n j = 0) (g : ℕ) :
    Nat.shiftLeft (L2 (n + 1) z) (81 * (n + 2)) +
      (1208925819614629174706176 * (ones 81 (n + 1) + ones (81 * (n + 1)) (n + 1) - 1) + g) = L2 (n + 1) (nxt z g) := by
  change L2 (n + 1) z <<< _ + _ = _
  have o : ∀ k, ones k (n + 1) = ∑ i ∈ range n, 2 ^ (k * (i + 1)) + 1 := fun k => by
    rw [ones_eq, sum_range_succ', mul_zero, pow_zero]
  rw [Nat.shiftLeft_eq, o, o, ← add_assoc, ← add_assoc, Nat.add_sub_cancel, L2_eq, L2_eq, sum_range_succ]
  have e1 : ∑ i ∈ range (n + 1), z i n * 2 ^ (81 * i + 81 * (n + 1) * n) = 0 := sum_eq_zero fun i _ => by rw [h1]; simp
  have e2 : ∀ j ∈ range n, ∑ i ∈ range (n + 1), z i j * 2 ^ (81 * i + 81 * (n + 1) * j) =
      ∑ i ∈ range n, z i j * 2 ^ (81 * i + 81 * (n + 1) * j) := fun j _ => by rw [sum_range_succ, h2]; simp
  have e3 : ∀ j ∈ range n, ∑ i ∈ range (n + 1), nxt z g i (j + 1) * 2 ^ (81 * i + 81 * (n + 1) * (j + 1)) =
      ∑ i ∈ range n, z i j * 2 ^ (81 * i + 81 * (n + 1) * j) * 2 ^ (81 * (n + 2)) +
        2 ^ 80 * 2 ^ (81 * (n + 1) * (j + 1)) := fun j _ => by
    rw [sum_range_succ']
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
    · rw [nxt, ite_eq_right (Nat.succ_ne_zero i), ite_eq_right (Nat.succ_ne_zero j), Nat.add_sub_cancel, Nat.add_sub_cancel,
        mul_assoc (z i j), ← pow_add]
      exact congrArg (fun t => z i j * 2 ^ t) (by ring)
    · rw [nxt, ite_eq_left rfl, ite_eq_right (Nat.succ_ne_zero j), mul_zero, zero_add]
  have e4 : ∑ i ∈ range (n + 1), nxt z g i 0 * 2 ^ (81 * i + 81 * (n + 1) * 0) =
      ∑ i ∈ range n, 2 ^ 80 * 2 ^ (81 * (i + 1)) + (2 ^ 80 + g) := by
    rw [sum_range_succ']
    refine congrArg₂ (· + ·) (sum_congr rfl fun i _ => ?_) ?_
    · rw [nxt, ite_eq_right (Nat.succ_ne_zero i), ite_eq_left rfl, mul_zero, add_zero]
    · rw [nxt, ite_eq_left rfl, ite_eq_left rfl, mul_zero, mul_zero, add_zero, pow_zero, mul_one]
  rw [e1, add_zero, sum_congr rfl e2, sum_range_succ' _ n, sum_congr rfl e3, e4, sum_add_distrib, sum_mul]
  simp only [← mul_sum, ← sum_mul]
  rw [show (1208925819614629174706176 : ℕ) = 2 ^ 80 by norm_num]
  generalize (2 : ℕ) ^ 80 = c
  ring

/-- The mask of a step. -/
lemma mask_eq (n : ℕ) : 2417851639229241169543168 * (ones 81 n * ones (81 * (n + 1)) n) =
    L2 (n + 1) fun i j => if i < n ∧ j < n then 2 ^ 81 - 2 ^ 34 else 0 := by
  rw [L2_eq, sum_range_succ, sum_eq_zero (s := range (n + 1)) fun i _ => by simp, add_zero, ones_eq, ones_eq, sum_mul_sum,
    sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [sum_range_succ, mul_sum]
  have hj := mem_range.1 hj
  simp only [lt_irrefl, false_and, ite_false, zero_mul, add_zero]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.1 hi
  simp only [hi, hj, and_self, ite_true]
  rw [pow_add]; norm_num

/-- A step without a pivot. -/
lemma step_mask {n : ℕ} {y : ℕ → ℕ → ℕ} (hy : ∀ i < n + 1, ∀ j < n + 1, y i j < 2 ^ 81) (g : ℕ) :
    Nat.shiftLeft (Nat.land (L2 (n + 1) y) (2417851639229241169543168 * (ones 81 n * ones (81 * (n + 1)) n))) (81 * (n + 2)) +
      (1208925819614629174706176 * (ones 81 (n + 1) + ones (81 * (n + 1)) (n + 1) - 1) + g) =
      L2 (n + 1) (nxt (fun i j => if i < n ∧ j < n then y i j / 2 ^ 34 * 2 ^ 34 else 0) g) := by
  rw [mask_eq, L2_land hy fun i _ j _ => by split_ifs <;> norm_num, ← L2_shift (by simp) (by simp)]
  congr 2
  refine L2_congr fun i hi j hj => ?_
  split_ifs with h
  · exact land_high (by norm_num) (hy i hi j hj)
  · exact land_zero' _

/-- Subtraction in the lanes. -/
lemma L2_sub {W : ℕ} {a : ℕ → ℕ → ℕ} {x : ℕ → ℕ → ℤ} {X : ℕ}
    (hX : (X : ℤ) = ∑ j ∈ range W, ∑ i ∈ range W, x i j * 2 ^ (81 * i + 81 * W * j))
    (h : ∀ i < W, ∀ j < W, 0 ≤ (a i j : ℤ) - x i j) :
    Nat.sub (L2 W a) X = L2 W fun i j => ((a i j : ℤ) - x i j).toNat := by
  have : (L2 W a : ℤ) - X = (L2 W fun i j => ((a i j : ℤ) - x i j).toNat : ℕ) := by
    rw [hX, L2_eq, L2_eq]
    push_cast
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j hj => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [Int.toNat_of_nonneg (h i (mem_range.1 hi) j (mem_range.1 hj))]; ring
  change L2 W a - X = _
  omega

end VolumeGap.SmallRange
