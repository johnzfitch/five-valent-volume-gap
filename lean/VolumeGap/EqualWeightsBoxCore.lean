/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the inequality of the row weights `n (n - L) (a/8 + L/K)` in doubled
variables `v = 2 n`, `C = 2 c`, `A = v - C`, and bounds for it on a box.
-/
import Mathlib

namespace VolumeGap

/-- The inequality of the weights as a polynomial: `x` is sixteen times the excess of `π` over `κ + κ / c`, `k = 32 κ`,
`Q` is four times the factor of `κ` in `q²`, `t = 32 K T` for a gain `T`. -/
noncomputable def rowF (a K v C Q t x k : ℝ) : ℝ :=
  k * K * (2 * a * K * v * (v - C) ^ 2 * (v + C) / C +
      v * (a * K + 4 * C + 8) * ((v - C) * ((v - C) * (v + C) - Q) + 2 * Q) - Q * t) +
    2 * (v * (v - C) * (a * K + 4 * C)) *
      (K * ((v - C) * (v + C)) * x - 2 * (v * (v - C - 2) * (a * K + 4 * C + 8) + t))

lemma rowF_eq {a K v C Q t x k : ℝ} (hK : 0 < K) (hC : 0 < C) :
    v * (v - C) * (a * K + 4 * C) / (32 * K) * ((v - C) * (v + C) / 4 * (k / 32 + k / 32 / (C / 2) + x / 16)) -
      (v * (v - C - 2) * (a * K + 4 * C + 8) / (32 * K) + t / (32 * K)) *
        (Q / 4 * (k / 32) + v * (v - C) * (a * K + 4 * C) / (32 * K)) = rowF a K v C Q t x k / (4096 * K ^ 2) := by
  unfold rowF
  field_simp
  ring

lemma affine_nonneg {α β p q x : ℝ} (h0 : 0 ≤ α + β * p) (h1 : 0 ≤ α + β * q) (hp : p ≤ x) (hq : x ≤ q) :
    0 ≤ α + β * x := by
  rcases le_total 0 β with h | h
  · linarith [mul_le_mul_of_nonneg_left hp h]
  · linarith [mul_le_mul_of_nonpos_left hq h]

/-- Lower bound of a product with a nonnegative factor between `a0` and `a1`. -/
noncomputable def lmZ (a0 a1 x : ℤ) : ℤ :=
  Int.rec (fun n => a0 * Int.ofNat n) (fun n => a1 * Int.negSucc n) x

lemma lmZ_le {a0 a1 x : ℤ} {a y : ℝ} (h : 0 ≤ a) (h0 : (a0 : ℝ) ≤ a) (h1 : a ≤ a1) (hx : (x : ℝ) ≤ y) :
    ((lmZ a0 a1 x : ℤ) : ℝ) ≤ a * y := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hx h)
  rcases x with n | n
  · show ((a0 * Int.ofNat n : ℤ) : ℝ) ≤ _
    push_cast
    exact mul_le_mul_of_nonneg_right h0 (by simp)
  · show ((a1 * Int.negSucc n : ℤ) : ℝ) ≤ _
    rw [Int.cast_mul]
    exact mul_le_mul_of_nonpos_right h1 (by simp; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])

/-- A box of the doubled variables. -/
structure InBox (v0 v1 C0 C1 A0 A1 : ℤ) (v C : ℝ) : Prop where
  lv0 : (v0 : ℝ) ≤ v
  lv1 : v ≤ v1
  lC0 : (C0 : ℝ) ≤ C
  lC1 : C ≤ C1
  lA0 : (A0 : ℝ) ≤ v - C
  lA1 : v - C ≤ A1
  hA : 2 ≤ (A0 : ℝ)
  hC : 2 ≤ (C0 : ℝ)
  hv : 0 ≤ (v0 : ℝ)

/-- Integer bounds of the row polynomial at a corner. -/
noncomputable def rowLo (K k0 k1 W0 W1 H X R : ℤ) : ℤ := lmZ (k0 * K) (k1 * K) H + 2 * lmZ W0 W1 (X - 2 * R)

section
variable {v0 v1 C0 C1 A0 A1 : ℤ} {v C : ℝ} {a K : ℤ}

lemma rowLo_le (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) {k0 k1 H X R : ℤ} {k h x r : ℝ}
    (hk : 0 ≤ k) (h0 : (k0 : ℝ) ≤ k) (h1 : k ≤ k1) (hH : (H : ℝ) ≤ h) (hX : (X : ℝ) ≤ x) (hR : r ≤ R) :
    ((rowLo K k0 k1 (v0 * A0 * (a * K + 4 * C0)) (v1 * A1 * (a * K + 4 * C1)) H X R : ℤ) : ℝ) ≤
      k * K * h + 2 * (v * (v - C) * (a * K + 4 * C)) * (x - 2 * r) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hC : 0 < C := by linarith
  have hA : 0 < v - C := by linarith
  have hv : 0 < v := by linarith
  have hC1 : (0 : ℝ) < C1 := by linarith
  have hA1 : (0 : ℝ) < A1 := by linarith
  have hv1 : (0 : ℝ) < v1 := by linarith
  have hA0 : (0 : ℝ) < A0 := by linarith
  have hC0 : (0 : ℝ) < C0 := by linarith
  unfold rowLo
  push_cast
  have e1 := lmZ_le (a0 := k0 * K) (a1 := k1 * K) (a := k * K) (by positivity) (by push_cast; gcongr)
    (by push_cast; gcongr) hH
  have e2 := lmZ_le (a0 := v0 * A0 * (a * K + 4 * C0)) (a1 := v1 * A1 * (a * K + 4 * C1)) (x := X - 2 * R)
    (a := v * (v - C) * (a * K + 4 * C)) (y := x - 2 * r) (by positivity) (by push_cast; gcongr)
    (by push_cast; gcongr) (by push_cast; linarith)
  linarith

/-- The bound of `W'`. -/
lemma next_le (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) :
    v * (v - C - 2) * (a * K + 4 * C + 8) ≤ ((v1 * (A1 - 2) * (a * K + 4 * C1 + 8) : ℤ) : ℝ) := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hC : 0 < C := by linarith
  have hA : 0 ≤ v - C - 2 := by linarith
  have hv : 0 < v := by linarith
  have hA1 : (0 : ℝ) ≤ A1 - 2 := by linarith
  have hv1 : (0 : ℝ) ≤ v1 := by linarith
  push_cast
  gcongr

lemma ediv_le_real {x y : ℤ} (hy : 0 < y) : ((x / y : ℤ) : ℝ) ≤ (x : ℝ) / y := by
  have hy' : (0 : ℝ) < y := by exact_mod_cast hy
  rw [le_div_iff₀ hy']
  exact_mod_cast Int.ediv_mul_le x hy.ne'

/-- The bound of the first part of the coefficient of `κ`. -/
lemma head_le (b : InBox v0 v1 C0 C1 A0 A1 v C) (ha : 0 ≤ a) (hK : 0 < K) :
    ((2 * a * K * v0 * A0 * A0 * (v0 + C0) / C1 : ℤ) : ℝ) ≤ 2 * a * K * v * (v - C) ^ 2 * (v + C) / C := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
  have hC : 0 < C := by linarith
  have hA : 0 < v - C := by linarith
  have hv : 0 < v := by linarith
  refine (ediv_le_real (by have : (0 : ℝ) < C1 := by linarith
                           exact_mod_cast this)).trans ?_
  push_cast
  have hC1 : (0 : ℝ) < C1 := by linarith
  have hC0 : (0 : ℝ) < C0 := by linarith
  have hA0 : (0 : ℝ) < A0 := by linarith
  calc (2 * a * K * v0 * A0 * A0 * (v0 + C0) / C1 : ℝ) = 2 * a * K * v0 * (A0 : ℝ) ^ 2 * (v0 + C0) / C1 := by ring
    _ ≤ _ := by gcongr

/-- The bound of the factor `(v - C) (v + C)` times a number. -/
lemma lineX_le (b : InBox v0 v1 C0 C1 A0 A1 v C) (hK : 0 < K) {d : ℤ} {x : ℝ} (hd : (d : ℝ) ≤ x) :
    ((lmZ (K * A0 * (v0 + C0)) (K * A1 * (v1 + C1)) d : ℤ) : ℝ) ≤ K * ((v - C) * (v + C)) * x := by
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := b
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hC : 0 < C := by linarith
  have hA : 0 < v - C := by linarith
  have hv : 0 < v := by linarith
  have hC0 : (0 : ℝ) < C0 := by linarith
  have hA0 : (0 : ℝ) < A0 := by linarith
  have hA1 : (0 : ℝ) < A1 := by linarith
  refine lmZ_le (by positivity) ?_ ?_ hd
  · push_cast
    calc (K * A0 * (v0 + C0) : ℝ) = K * (A0 * (v0 + C0)) := by ring
      _ ≤ _ := by gcongr
  · push_cast
    calc K * ((v - C) * (v + C)) ≤ K * (A1 * (v1 + C1)) := by gcongr
      _ = _ := by ring

end

end VolumeGap
