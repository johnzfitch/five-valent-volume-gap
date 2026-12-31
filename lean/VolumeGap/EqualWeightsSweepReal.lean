/-
The slices `j₁ = 3/2` and `j₁ = 2`, small legs: the integers of the checker as values of the coefficients.
-/
import VolumeGap.EqualWeightsSweepRun
import VolumeGap.EqualWeightsBoxTests
import VolumeGap.EqualWeightsChains

namespace VolumeGap

lemma tP_zT (n m B : ℤ) : tP ((n : ℝ) ^ 2 / 4) ((m : ℝ) ^ 2 / 4) ((B : ℝ) / 2) = ((zT n m B : ℤ) : ℝ) / 16 := by
  unfold tP zT; push_cast; ring

/-- The diagonal of the coupling as a fraction of integers. -/
lemma tLam_zT {S : ℕ} (hS : S = 3 ∨ S = 4) {v m N M B : ℤ} (hB : 1 ≤ B) :
    tLam (S / 2) ((v : ℝ) ^ 2 / 4) ((m : ℝ) ^ 2 / 4) ((N : ℝ) ^ 2 / 4) ((M : ℝ) ^ 2 / 4) ((B : ℝ) / 2) =
      2 * ((S : ℝ) - 1) / S * (((zT v m (B + 2) * B * (B + S + 1) - zT v m B * (B + S) * (B + 3)) *
        ((B + S - 1) * (B + S - 3)) - (zT N M (B + S) * B * (B + S - 3) - zT N M (B + S - 2) * (B + S) * (B - 1)) *
        ((B + 1) * (B + 3)) : ℤ) : ℝ) / (16 * ((((B + 1) * (B + 3) : ℤ) : ℝ) * (((B + S - 1) * (B + S - 3) : ℤ) : ℝ))) := by
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have t1 := tP_zT v m (B + 2)
  have t2 := tP_zT v m B
  have t3 := tP_zT N M (B + S)
  have t4 := tP_zT N M (B + S - 2)
  push_cast at t1 t2 t3 t4
  unfold tLam
  rw [show (B : ℝ) / 2 + 1 = (B + 2) / 2 by ring, show (B : ℝ) / 2 + S / 2 = (B + S) / 2 by ring,
    show (B + S : ℝ) / 2 - 1 = (B + S - 2) / 2 by ring, t1, t2, t3, t4]
  push_cast
  generalize ((zT v m (B + 2) : ℤ) : ℝ) = x1
  generalize ((zT v m B : ℤ) : ℝ) = x2
  generalize ((zT N M (B + S) : ℤ) : ℝ) = x3
  generalize ((zT N M (B + S - 2) : ℤ) : ℝ) = x4
  rw [show 2 * ((B : ℝ) / 2) = B by ring]
  rcases hS with rfl | rfl
  · push_cast
    rw [show (2 : ℝ) * (3 / 2) = 3 by norm_num, show (B : ℝ) + 3 - 3 = B by ring, show (B : ℝ) + 3 - 1 = B + 2 by ring]
    field_simp
    ring
  · push_cast
    rw [show (2 : ℝ) * (4 / 2) = 4 by norm_num, show (B : ℝ) + 4 - 3 = B + 1 by ring, show (B : ℝ) + 4 - 1 = B + 3 by ring]
    field_simp
    ring

/-- The gain asked for by the checker is enough. -/
lemma ndA_ge {S : ℕ} (hS : S = 3 ∨ S = 4) {G v m N M e1 e2 B : ℤ} (hB : 1 ≤ B) (h2 : 0 < e2)
    (hd : 0 < e2 * S - 2 * e1 * (S - 1)) :
    (G : ℝ) / 1000 ≤ (1 - (e1 : ℝ) / e2 * (((S : ℝ) - 1) / (S / 2))) * (((ndA S G v m N M e1 e2 B : ℤ) : ℝ) / 64) -
      (e1 : ℝ) / e2 *
        tLam (S / 2) ((v : ℝ) ^ 2 / 4) ((m : ℝ) ^ 2 / 4) ((N : ℝ) ^ 2 / 4) ((M : ℝ) ^ 2 / 4) ((B : ℝ) / 2) := by
  rw [tLam_zT hS hB]
  have hd1 : 0 < (B + 1) * (B + 3) := by positivity
  have hd2 : 0 < (B + S - 1) * (B + S - 3) := by
    refine mul_pos ?_ ?_ <;> rcases hS with rfl | rfl <;> push_cast <;> omega
  simp only [ndA, fI_eq]
  generalize (zT v m (B + 2) * B * (B + S + 1) - zT v m B * (B + S) * (B + 3)) *
        ((B + S - 1) * (B + S - 3)) - (zT N M (B + S) * B * (B + S - 3) - zT N M (B + S - 2) * (B + S) * (B - 1)) *
        ((B + 1) * (B + 3)) = L
  generalize (B + 1) * (B + 3) = d1 at *
  generalize (B + S - 1) * (B + S - 3) = d2 at *
  have key := ediv_add_one_ge (x := 64 * (S * e2 * G * 16 * (d1 * d2) + 2000 * e1 * (S - 1) * L))
    (y := 16000 * (d1 * d2) * (e2 * S - 2 * e1 * (S - 1))) (by positivity)
  generalize ((64 * (S * e2 * G * 16 * (d1 * d2) + 2000 * e1 * (S - 1) * L) /
    (16000 * (d1 * d2) * (e2 * S - 2 * e1 * (S - 1))) + 1 : ℤ) : ℝ) = nd at key ⊢
  have hS0 : (0 : ℝ) < S := by rcases hS with rfl | rfl <;> norm_num
  have h2' : (0 : ℝ) < e2 := by exact_mod_cast h2
  have hd' : (0 : ℝ) < e2 * S - 2 * e1 * (S - 1) := by exact_mod_cast hd
  have hd1' : (0 : ℝ) < d1 := by exact_mod_cast hd1
  have hd2' : (0 : ℝ) < d2 := by exact_mod_cast hd2
  push_cast at key
  have e : 1 - (e1 : ℝ) / e2 * (((S : ℝ) - 1) / (S / 2)) = (e2 * S - 2 * e1 * (S - 1)) / (e2 * S) := by
    field_simp
  rw [e]
  have h := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ (e2 * S - 2 * e1 * (S - 1)) / (e2 * S) / (64 : ℝ))
  have e' : (e2 * S - 2 * e1 * (S - 1)) / (e2 * S) / (64 : ℝ) *
      (64 * (S * e2 * G * 16 * (d1 * d2) + 2000 * e1 * (S - 1) * L) / (16000 * (d1 * d2) * (e2 * S - 2 * e1 * (S - 1)))) =
      G / 1000 + (e1 : ℝ) / e2 * (2 * ((S : ℝ) - 1) / S * L / (16 * (d1 * d2))) := by
    generalize (e2 * S - 2 * e1 * (S - 1) : ℝ) = D at hd' ⊢
    field_simp
    ring
  rw [e'] at h
  linarith

/-- The diagonal decreases when the second pair grows. -/
lemma tLam_mono {S : ℕ} (hS : S = 3 ∨ S = 4) {n2 m2 N2 M2 N0 M0 c : ℝ} (hc : 1 ≤ c) (hN : N0 ≤ N2) (hM : M0 ≤ M2)
    (hN2 : 0 ≤ N2) (hM0 : 0 ≤ M0) : tLam (S / 2) n2 m2 N2 M2 c ≤ tLam (S / 2) n2 m2 N0 M0 c := by
  have a1 : 0 ≤ (M2 - M0) := by linarith
  have a2 : 0 ≤ (N2 - N0) := by linarith
  obtain ⟨y, rfl⟩ : ∃ y, c = 1 + y := ⟨c - 1, by ring⟩
  have hy : 0 ≤ y := by linarith
  rw [← sub_nonneg]
  rcases hS with rfl | rfl
  · have e : tLam ((3 : ℕ) / 2) n2 m2 N0 M0 (1 + y) - tLam ((3 : ℕ) / 2) n2 m2 N2 M2 (1 + y) =
        ((M2 - M0) * (16 * N2 * y + 4 * N2 + 16 * (1 + y) ^ 3 + 28 * (1 + y) ^ 2 + 8 * (1 + y) + 3) +
          (N2 - N0) * (16 * M0 * y + 4 * M0 + 16 * (1 + y) ^ 3 + 28 * (1 + y) ^ 2 + 8 * (1 + y) + 3)) /
          (12 * (1 + y) * (2 + y)) := by
      unfold tLam tP
      push_cast
      rw [show 2 * (1 + y) + 2 * (3 / 2) - 3 = 2 * (1 + y) by ring,
        show 2 * (1 + y) + 2 * (3 / 2) - 1 = 2 * (2 + y) by ring]
      field_simp
      ring
    rw [e]; positivity
  · have e : tLam ((4 : ℕ) / 2) n2 m2 N0 M0 (1 + y) - tLam ((4 : ℕ) / 2) n2 m2 N2 M2 (1 + y) =
        3 * ((M2 - M0) * (2 * N2 * y + 2 * (1 + y) ^ 3 + 6 * (1 + y) ^ 2 + 5 * (1 + y) + 2) +
          (N2 - N0) * (2 * M0 * y + 2 * (1 + y) ^ 3 + 6 * (1 + y) ^ 2 + 5 * (1 + y) + 2)) /
          ((3 + 2 * y) * (5 + 2 * y)) := by
      unfold tLam tP
      push_cast
      rw [show 2 * (1 + y) + 2 * (4 / 2) - 3 = 3 + 2 * y by ring,
        show 2 * (1 + y) + 2 * (4 / 2) - 1 = 5 + 2 * y by ring]
      field_simp
      ring
    rw [e]; positivity

end VolumeGap
