/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: the quadratic form of the checker is
the sum of the squares of the rows of the approximate grid (`blk_form`), and the bound passes to the grid itself
(`blk_perturb`). Points are numbered `k = m + W n`; `X k` is the link between `k - 1` and `k`, and `D k` the link
between `k - W` and `k`.
-/
import VolumeGap.BoundedLegsPsd
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Intervals

namespace VolumeGap

open Finset

/-- A sum with a shifted index. -/
lemma blk_sum_shift {T s : ℕ} (hs : s ≤ T) {F G : ℕ → ℝ} (h0 : ∀ k < s, F k = 0) (h1 : ∀ p, F (p + s) = G p)
    (h2 : ∀ p, T ≤ p + s → G p = 0) : ∑ k ∈ range T, F k = ∑ p ∈ range T, G p := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [sum_range_add, sum_eq_zero fun k hk => h0 k (mem_range.1 hk), zero_add, add_comm s t, sum_range_add,
    sum_eq_zero (s := range s) fun k _ => h2 (t + k) (by omega), add_zero]
  exact sum_congr rfl fun k _ => by rw [← h1, add_comm]

/-- The row of a grid operator at the point `k`. -/
def blkOp (W : ℕ) (X D z : ℕ → ℝ) (k : ℕ) : ℝ :=
  X k * z (k - 1) + X (k + 1) * z (k + 1) + D k * z (k - W) + D (k + W) * z (k + W)

section Form

variable {W N : ℕ} {X D z : ℕ → ℝ}

lemma blk_form (hW : 1 ≤ W) (hz : ∀ k, N ≤ k → z k = 0) (hX : X 0 = 0) (hD : ∀ k < W, D k = 0) :
    ∑ k ∈ range (N + 2 * W), blkOp W X D z k ^ 2 = ∑ p ∈ range (N + 2 * W), z p *
      ((X p ^ 2 + X (p + 1) ^ 2 + (D p ^ 2 + D (p + W) ^ 2)) * z p + 2 * (X (p + 1) * X (p + 2) * z (p + 2) +
        (X p * D (p + W - 1) + D (p + W) * X (p + W)) * z (p + W - 1) +
        (X (p + 1) * D (p + W + 1) + D (p + W) * X (p + W + 1)) * z (p + W + 1) +
        D (p + W) * D (p + 2 * W) * z (p + 2 * W))) := by
  have s1 : ∑ k ∈ range (N + 2 * W), (X k * z (k - 1)) ^ 2 = ∑ p ∈ range (N + 2 * W), X (p + 1) ^ 2 * z p ^ 2 :=
    blk_sum_shift (s := 1) (by omega) (fun k hk => by rw [show k = 0 by omega, hX]; ring)
      (fun p => by rw [Nat.add_sub_cancel]; ring) fun p hp => by rw [hz p (by omega)]; ring
  have s2 : ∑ k ∈ range (N + 2 * W), X k ^ 2 * z k ^ 2 =
      ∑ k ∈ range (N + 2 * W), (X (k + 1) * z (k + 1)) ^ 2 :=
    blk_sum_shift (s := 1) (by omega) (fun k hk => by rw [show k = 0 by omega, hX]; ring)
      (fun p => by ring) fun p hp => by rw [hz (p + 1) (by omega)]; ring
  have s3 : ∑ k ∈ range (N + 2 * W), (D k * z (k - W)) ^ 2 =
      ∑ p ∈ range (N + 2 * W), D (p + W) ^ 2 * z p ^ 2 :=
    blk_sum_shift (s := W) (by omega) (fun k hk => by rw [hD k hk]; ring)
      (fun p => by rw [Nat.add_sub_cancel]; ring) fun p hp => by rw [hz p (by omega)]; ring
  have s4 : ∑ k ∈ range (N + 2 * W), D k ^ 2 * z k ^ 2 =
      ∑ k ∈ range (N + 2 * W), (D (k + W) * z (k + W)) ^ 2 :=
    blk_sum_shift (s := W) (by omega) (fun k hk => by rw [hD k hk]; ring)
      (fun p => by ring) fun p hp => by rw [hz (p + W) (by omega)]; ring
  have c1 : ∑ k ∈ range (N + 2 * W), X k * z (k - 1) * (X (k + 1) * z (k + 1)) =
      ∑ p ∈ range (N + 2 * W), X (p + 1) * z p * (X (p + 2) * z (p + 2)) :=
    blk_sum_shift (s := 1) (by omega) (fun k hk => by rw [show k = 0 by omega, hX]; ring)
      (fun p => by rw [Nat.add_sub_cancel]) fun p hp => by rw [hz p (by omega)]; ring
  have c2 : ∑ k ∈ range (N + 2 * W), X k * z (k - 1) * (D k * z (k - W)) =
      ∑ p ∈ range (N + 2 * W), X (p + W) * z (p + W - 1) * (D (p + W) * z p) :=
    blk_sum_shift (s := W) (by omega) (fun k hk => by rw [hD k hk]; ring)
      (fun p => by rw [Nat.add_sub_cancel]) fun p hp => by rw [hz p (by omega)]; ring
  have c3 : ∑ k ∈ range (N + 2 * W), X k * z (k - 1) * (D (k + W) * z (k + W)) =
      ∑ p ∈ range (N + 2 * W), X (p + 1) * z p * (D (p + W + 1) * z (p + W + 1)) :=
    blk_sum_shift (s := 1) (by omega) (fun k hk => by rw [show k = 0 by omega, hX]; ring)
      (fun p => by rw [Nat.add_sub_cancel, add_right_comm]) fun p hp => by rw [hz p (by omega)]; ring
  have c4 : ∑ k ∈ range (N + 2 * W), X (k + 1) * z (k + 1) * (D k * z (k - W)) =
      ∑ p ∈ range (N + 2 * W), X (p + W + 1) * z (p + W + 1) * (D (p + W) * z p) :=
    blk_sum_shift (s := W) (by omega) (fun k hk => by rw [hD k hk]; ring)
      (fun p => by rw [Nat.add_sub_cancel]) fun p hp => by rw [hz p (by omega)]; ring
  have c5 : ∑ p ∈ range (N + 2 * W), X p * z p * (D (p + W - 1) * z (p + W - 1)) =
      ∑ k ∈ range (N + 2 * W), X (k + 1) * z (k + 1) * (D (k + W) * z (k + W)) :=
    blk_sum_shift (s := 1) (by omega) (fun k hk => by rw [show k = 0 by omega, hX]; ring)
      (fun p => by rw [show p + 1 + W - 1 = p + W by omega]) fun p hp => by rw [hz (p + 1) (by omega)]; ring
  have c6 : ∑ k ∈ range (N + 2 * W), D k * z (k - W) * (D (k + W) * z (k + W)) =
      ∑ p ∈ range (N + 2 * W), D (p + W) * z p * (D (p + 2 * W) * z (p + 2 * W)) :=
    blk_sum_shift (s := W) (by omega) (fun k hk => by rw [hD k hk]; ring)
      (fun p => by rw [Nat.add_sub_cancel, show p + W + W = p + 2 * W by ring]) fun p hp => by
        rw [hz p (by omega)]; ring
  calc _ = ∑ k ∈ range (N + 2 * W), ((X k * z (k - 1)) ^ 2 + (X (k + 1) * z (k + 1)) ^ 2 +
        (D k * z (k - W)) ^ 2 + (D (k + W) * z (k + W)) ^ 2 + 2 * (X k * z (k - 1) * (X (k + 1) * z (k + 1))) +
        2 * (X k * z (k - 1) * (D k * z (k - W))) + 2 * (X k * z (k - 1) * (D (k + W) * z (k + W))) +
        2 * (X (k + 1) * z (k + 1) * (D k * z (k - W))) + 2 * (X (k + 1) * z (k + 1) * (D (k + W) * z (k + W))) +
        2 * (D k * z (k - W) * (D (k + W) * z (k + W)))) :=
        sum_congr rfl fun k _ => by unfold blkOp; ring
    _ = _ := by
      simp only [sum_add_distrib, ← mul_sum]
      rw [s1, ← s2, s3, ← s4, c1, c2, c3, c4, ← c5, c6]
      simp only [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun p _ => by ring

/-- The bound for the approximate links gives the bound for the links. -/
lemma blk_perturb {LX LD : ℕ → ℝ} {e g : ℝ} (hW : 1 ≤ W) (he : 0 < e) (hg : 0 < g) (hz : ∀ k, N ≤ k → z k = 0)
    (hX : X 0 = 0) (hD : ∀ k < W, D k = 0) (hLX : LX 0 = 0) (hLD : ∀ k < W, LD k = 0)
    (eX : ∀ k, |LX k - X k| ≤ e) (eD : ∀ k, |LD k - D k| ≤ e)
    (h : (g + 4 * e) ^ 2 * ∑ p ∈ range (N + 2 * W), z p ^ 2 ≤ ∑ k ∈ range (N + 2 * W), blkOp W X D z k ^ 2) :
    g ^ 2 * ∑ p ∈ range (N + 2 * W), z p ^ 2 ≤ ∑ k ∈ range (N + 2 * W), blkOp W LX LD z k ^ 2 := by
  set Z := ∑ p ∈ range (N + 2 * W), z p ^ 2 with hZ
  have hsq : ∀ (t : ℝ) (y : ℝ), |t| ≤ e → (t * y) ^ 2 ≤ e ^ 2 * y ^ 2 := fun t y ht => by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 ht).1 (abs_le.1 ht).2) (sq_nonneg _)
  have a1 : ∑ k ∈ range (N + 2 * W), ((LX k - X k) * z (k - 1)) ^ 2 ≤ e ^ 2 * Z := by
    rw [blk_sum_shift (s := 1) (G := fun p => ((LX (p + 1) - X (p + 1)) * z p) ^ 2) (by omega)
      (fun k hk => by rw [show k = 0 by omega, hX, hLX]; ring) (fun p => by rw [Nat.add_sub_cancel])
      (fun p hp => by rw [hz p (by omega)]; ring), hZ, mul_sum]
    exact sum_le_sum fun p _ => hsq _ _ (eX _)
  have a2 : ∑ k ∈ range (N + 2 * W), ((LX (k + 1) - X (k + 1)) * z (k + 1)) ^ 2 ≤ e ^ 2 * Z := by
    rw [← blk_sum_shift (s := 1) (F := fun p => ((LX p - X p) * z p) ^ 2) (by omega)
      (fun k hk => by rw [show k = 0 by omega, hX, hLX]; ring) (fun p => rfl)
      (fun p hp => by rw [hz (p + 1) (by omega)]; ring), hZ, mul_sum]
    exact sum_le_sum fun p _ => hsq _ _ (eX _)
  have a3 : ∑ k ∈ range (N + 2 * W), ((LD k - D k) * z (k - W)) ^ 2 ≤ e ^ 2 * Z := by
    rw [blk_sum_shift (s := W) (G := fun p => ((LD (p + W) - D (p + W)) * z p) ^ 2) (by omega)
      (fun k hk => by rw [hD k hk, hLD k hk]; ring) (fun p => by rw [Nat.add_sub_cancel])
      (fun p hp => by rw [hz p (by omega)]; ring), hZ, mul_sum]
    exact sum_le_sum fun p _ => hsq _ _ (eD _)
  have a4 : ∑ k ∈ range (N + 2 * W), ((LD (k + W) - D (k + W)) * z (k + W)) ^ 2 ≤ e ^ 2 * Z := by
    rw [← blk_sum_shift (s := W) (F := fun p => ((LD p - D p) * z p) ^ 2) (by omega)
      (fun k hk => by rw [hD k hk, hLD k hk]; ring) (fun p => rfl)
      (fun p hp => by rw [hz (p + W) (by omega)]; ring), hZ, mul_sum]
    exact sum_le_sum fun p _ => hsq _ _ (eD _)
  have hδ : ∑ k ∈ range (N + 2 * W), (blkOp W LX LD z k - blkOp W X D z k) ^ 2 ≤ (4 * e) ^ 2 * Z := by
    calc _ ≤ ∑ k ∈ range (N + 2 * W), 4 * (((LX k - X k) * z (k - 1)) ^ 2 +
          ((LX (k + 1) - X (k + 1)) * z (k + 1)) ^ 2 + ((LD k - D k) * z (k - W)) ^ 2 +
          ((LD (k + W) - D (k + W)) * z (k + W)) ^ 2) := sum_le_sum fun k _ => by
            set A := (LX k - X k) * z (k - 1)
            set B := (LX (k + 1) - X (k + 1)) * z (k + 1)
            set C := (LD k - D k) * z (k - W)
            set E := (LD (k + W) - D (k + W)) * z (k + W)
            have : blkOp W LX LD z k - blkOp W X D z k = A + B + C + E := by
              unfold blkOp; ring
            rw [this]
            nlinarith [sq_nonneg (A - B), sq_nonneg (A - C), sq_nonneg (A - E), sq_nonneg (B - C),
              sq_nonneg (B - E), sq_nonneg (C - E)]
      _ ≤ _ := by
        rw [← mul_sum, sum_add_distrib, sum_add_distrib, sum_add_distrib]
        nlinarith
  have key : ∑ k ∈ range (N + 2 * W), blkOp W X D z k ^ 2 ≤
      (g + 4 * e) / g * ∑ k ∈ range (N + 2 * W), blkOp W LX LD z k ^ 2 +
      (g + 4 * e) / (4 * e) * ∑ k ∈ range (N + 2 * W), (blkOp W LX LD z k - blkOp W X D z k) ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    set s := blkOp W LX LD z k
    set t := blkOp W X D z k
    have e1 : (g + 4 * e) / g * s ^ 2 + (g + 4 * e) / (4 * e) * (s - t) ^ 2 - t ^ 2 =
        (4 * e * s + g * (s - t)) ^ 2 / (g * (4 * e)) := by
      field_simp; ring
    have : 0 ≤ (4 * e * s + g * (s - t)) ^ 2 / (g * (4 * e)) := by positivity
    linarith
  set Y := ∑ k ∈ range (N + 2 * W), blkOp W LX LD z k ^ 2
  have h1 : (g + 4 * e) / (4 * e) * ∑ k ∈ range (N + 2 * W), (blkOp W LX LD z k - blkOp W X D z k) ^ 2 ≤
      (g + 4 * e) / (4 * e) * ((4 * e) ^ 2 * Z) := mul_le_mul_of_nonneg_left hδ (by positivity)
  have h2 : (g + 4 * e) / (4 * e) * ((4 * e) ^ 2 * Z) = (g + 4 * e) * (4 * e) * Z := by field_simp
  have h3 : (g + 4 * e) * g * Z ≤ (g + 4 * e) / g * Y := by nlinarith
  have h4 : (g + 4 * e) / g * (g ^ 2 * Z) ≤ (g + 4 * e) / g * Y := by
    refine le_trans (le_of_eq ?_) h3; field_simp
  exact le_of_mul_le_mul_left h4 (by positivity)

end Form

end VolumeGap
