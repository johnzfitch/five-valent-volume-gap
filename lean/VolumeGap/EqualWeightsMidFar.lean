/-
The slices `j₁ = 3/2` and `j₁ = 2`, middle range: the first chain when the first pair has the larger sum.
-/
import VolumeGap.EqualWeightsMidFirst

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma far_scale {K G z L1 L2 n c j : ℝ} (hK : 0 < K) (hn : 0 < n) (hd : 0 < 16 * n - 3 * z) :
    (32 * K * (8 * G * (2 * n) + 500 * z * (L1 * (2 * c * (2 * c)) + 2 * L2 * (2 * c))) /
      (1000 * (8 * (2 * n) - 3 * z)) + 64 * K * z * (2 * c) * (2 * n) * (2 * n - 2 * c) / (8 * (2 * n) - 3 * z) * j / 16) /
        (32 * K) = (16 * n) / (16 * n - 3 * z) *
          (G / 1000 + z / (8 * n) * (4 * (j * (n * (n - c)) / 8) * c + L1 * c ^ 2 + L2 * c)) := by
  have hne' : 16 * n - 3 * z ≠ 0 := hd.ne'
  rw [show 8 * (2 * n) - 3 * z = 16 * n - 3 * z by ring]
  field_simp
  ring

set_option maxHeartbeats 800000 in
theorem first_far (hS : S = 3 ∨ S = 4) {g ε : ℝ} {G L1 L2 z a K : ℤ} {f V0 V1 : ℕ}
    (hg1 : ∀ x : ℝ, (G : ℝ) / 1000 ≤ x → g ^ 2 ≤ 8 * (S / 2 : ℝ) * x)
    (hG : 0 ≤ G) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) (hz : 0 < z) (hz2 : z ≤ 16) (ha : 0 < a) (hK : 0 < K) (hV : 36 ≤ V0)
    (hc : cover (farB ((S : ℤ) - 2) G L1 L2 z a K) f V0 V1 2 V1 = true)
    (h1 : V0 ≤ a₂ + a₃ + 2) (h2 : a₂ + a₃ + 2 ≤ V1) (hN : nL a₄ a₅ ≤ nL a₂ a₃)
    (hε : ε = z / (8 * nL a₂ a₃))
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2)
    (fA : ∀ B, ColA S a₂ a₃ a₄ a₅ B →
      ((B : ℝ) / 2 + 1) * tK0 (S / 2) (mSq a₄ a₅) (B / 2) ≤ B / 2 * tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK0 (S / 2) (mSq a₄ a₅) (B / 2) + B / 2 ≤ tPi0 (S / 2) (mSq a₂ a₃) (B / 2) ∧
      tK0 (S / 2) (mSq a₄ a₅) (B / 2) ≤ 5 / 4 * ((B : ℝ) / 2) ^ 2 ∧
      tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) ≤
        4 * (nSq a₂ a₃ - nSq a₄ a₅) * (B / 2) + L1 * ((B : ℝ) / 2) ^ 2 + L2 * ((B : ℝ) / 2)) :
    FirstChain S a₂ a₃ a₄ a₅ g ε := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  obtain ⟨hρ0, hρ1⟩ := rho_bounds hS
  have hG' : (0 : ℝ) ≤ G := by exact_mod_cast hG
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have hz' : (0 : ℝ) < z := by exact_mod_cast hz
  have hz2' : (z : ℝ) ≤ 16 := by exact_mod_cast hz2
  have hL1' : (0 : ℝ) ≤ L1 := by exact_mod_cast hL1
  have hL2' : (0 : ℝ) ≤ L2 := by exact_mod_cast hL2
  have hn2 := nL_two a₂ a₃
  have hv36 : (36 : ℝ) ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by exact_mod_cast hV.trans h1
  refine first_row hS (α := (a : ℝ) / 8) (β := 1 / K) (by positivity) (by positivity) (by linarith) cA fun B hB => hg1 _ ?_
  obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
  have b6 := cA _ hB
  obtain ⟨f1, f2, f3, f4⟩ := fA _ hB
  obtain ⟨C, rfl, hC2⟩ := col_nat (l := 2) (B := B) (by push_cast; linarith)
  obtain ⟨c, hcd⟩ : ∃ c : ℝ, c = ((C : ℤ) : ℝ) / 2 := ⟨_, rfl⟩
  rw [← hcd] at b1 b2 b3 b4 b5 b6 f1 f2 f3 f4 ⊢
  have hCc : (C : ℝ) = 2 * c := by rw [hcd]; push_cast; ring
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N, N = nL a₄ a₅ := ⟨_, rfl⟩
  simp only [rowP0, rowQ0, nSq_eq] at f4 ⊢
  rw [← hn'] at hn2 b3 hN hε f4 ⊢
  rw [← hN'] at b5 hN f4 ⊢
  obtain ⟨κ, hκd⟩ : ∃ κ, κ = tK0 (S / 2) (mSq a₄ a₅) c := ⟨_, rfl⟩
  obtain ⟨π, hπd⟩ : ∃ π, π = tPi0 (S / 2) (mSq a₂ a₃) c := ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by rw [hκd]; unfold tK0; exact mul_nonneg (by linarith) (tE0_nonneg hs1 (by linarith))
  -- the difference of the squares
  obtain ⟨t, ht⟩ : ∃ t, t = n ^ 2 - N ^ 2 := ⟨_, rfl⟩
  have hnc : 0 < n - c := by linarith
  have hn0 : 0 < n := by linarith
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith
  have ht1 : t ≤ 2 * n * (n - c) := by rw [ht]; nlinarith
  obtain ⟨j, hj⟩ : ∃ j, j = 8 * t / (n * (n - c)) := ⟨_, rfl⟩
  have hjt : j * (n * (n - c)) = 8 * t := by rw [hj]; field_simp
  have hj0 : 0 ≤ j := by rw [hj]; positivity
  have hj1 : j ≤ 16 := by rw [hj, div_le_iff₀ (by positivity)]; linarith
  have eQ : (2 * n - 2 * c) * (2 * n + 2 * c) - (2 * ((S : ℝ) - 2) * (2 * c) + ((S : ℝ) - 2) * ((S : ℝ) - 2)) -
      2 * (2 * n) * (2 * n - 2 * c) * j / 16 = 4 * (N ^ 2 - (c + S / 2 - 1) ^ 2) := by
    have : N ^ 2 = n ^ 2 - t := by rw [ht]; ring
    rw [this]; linear_combination (-1 / 2 : ℝ) * hjt
  have hN2 : 0 ≤ N ^ 2 - (c + S / 2 - 1) ^ 2 := by
    have := pow_le_pow_left₀ (show 0 ≤ c + S / 2 - 1 by linarith) (show c + S / 2 - 1 ≤ N by linarith) 2
    linarith
  have hP : tR0 (S / 2) (c - 1) * tP (n ^ 2) (mSq a₂ a₃) (c - 1 + 1) = (n - c) * (n + c) * π := by
    rw [hπd]; unfold tPi0 tP; ring
  have hQ : tE0 (S / 2) (c - 1) * tP (N ^ 2) (mSq a₄ a₅) (c - 1 + S / 2) =
      (4 * (N ^ 2 - (c + S / 2 - 1) ^ 2)) / 4 * κ := by rw [hκd]; unfold tK0 tP; ring
  rw [← hκd, ← hπd] at f1 f2
  rw [← hκd] at f3
  have hv : ((a₂ + a₃ + 2 : ℕ) : ℝ) = 2 * n := hn2.symm
  have hCv : C + 2 ≤ a₂ + a₃ + 2 := by
    have : (C : ℝ) + 2 ≤ ((a₂ + a₃ + 2 : ℕ) : ℝ) := by rw [hv, hCc]; linarith
    exact_mod_cast this
  have test := far_test (y := 8 * κ / c ^ 2) (j := j) (by omega) hG hL1 hL2 hz ha.le hK (by omega) (by omega) hc h1 h2 hC2
    hCv (by positivity) (by rw [div_le_iff₀ (by positivity)]; linarith) hj0 hj1 (by
      rw [hv, hCc]; push_cast; linarith)
  rw [hv, hCc, show 8 * κ / c ^ 2 * (2 * c) ^ 2 = 32 * κ by field_simp; ring] at test
  push_cast at test
  rw [eQ] at test
  have gain := row_gain_two ha'.le hK' (by linarith) (by linarith) hκ (by linarith) f1 f2 test
  rw [hP, hQ]
  have hd : 0 < 16 * n - 3 * z := by linarith
  have e0 : 1 - 3 * z / (16 * n) = (16 * n - 3 * z) / (16 * n) := by field_simp
  have e1 : ε * (((S : ℝ) - 1) / (S / 2)) ≤ 3 * z / (16 * n) := by
    rw [hε, show 3 * z / (16 * n) = z / (8 * n) * (3 / 2) by field_simp; ring]
    exact mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have e1' : 0 ≤ 1 - ε * (((S : ℝ) - 1) / (S / 2)) := by
    have : 0 ≤ 1 - 3 * z / (16 * n) := by rw [e0]; positivity
    linarith
  refine le_trans ?_ (sub_le_sub_right (mul_le_mul_of_nonneg_left gain e1') _)
  have hSn : 0 < 8 * (2 * n) - 3 * z := by linarith
  have eT : (32 * K * (8 * G * (2 * n) + 500 * z * (L1 * (2 * c * (2 * c)) + 2 * L2 * (2 * c))) /
      (1000 * (8 * (2 * n) - 3 * z)) + 64 * K * z * (2 * c) * (2 * n) * (2 * n - 2 * c) / (8 * (2 * n) - 3 * z) * j / 16) /
        (32 * K) = (16 * n) / (16 * n - 3 * z) * (G / 1000 + z / (8 * n) * (4 * t * c + L1 * c ^ 2 + L2 * c)) := by
    have h8 : t = j * (n * (n - c)) / 8 := by linarith
    rw [h8]; exact far_scale hK' hn0 hd
  rw [eT]
  have hL : 0 ≤ 4 * t * c + L1 * c ^ 2 + L2 * c := by
    have : 0 ≤ c := by linarith
    positivity
  have hX : 0 ≤ (16 * n) / (16 * n - 3 * z) * (G / 1000 + z / (8 * n) * (4 * t * c + L1 * c ^ 2 + L2 * c)) := by positivity
  have e3 := mul_le_mul_of_nonneg_right (sub_le_sub_left e1 1) hX
  have e4 : (1 - 3 * z / (16 * n)) * ((16 * n) / (16 * n - 3 * z) *
      (G / 1000 + z / (8 * n) * (4 * t * c + L1 * c ^ 2 + L2 * c))) =
      G / 1000 + z / (8 * n) * (4 * t * c + L1 * c ^ 2 + L2 * c) := by
    rw [e0, ← mul_assoc, show (16 * n - 3 * z) / (16 * n) * (16 * n / (16 * n - 3 * z)) = 1 by
      rw [div_mul_div_comm, mul_comm (16 * n - 3 * (z : ℝ))]; exact div_self (by positivity), one_mul]
  have e2 : ε * tLam (S / 2) (n ^ 2) (mSq a₂ a₃) (N ^ 2) (mSq a₄ a₅) c ≤
      z / (8 * n) * (4 * t * c + L1 * c ^ 2 + L2 * c) := by
    rw [hε]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [ht]; exact f4
  linarith

end VolumeGap
