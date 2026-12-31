/-
The slice `j₁ = 5/2`, small legs: the test of one block (a pair and a range of the other pair) by three stages, and the gap
that it gives.
-/
import VolumeGap.EqualWeightsFiveStage

namespace VolumeGap

noncomputable section

def mxB (a b : ℕ) : ℕ := cond (Nat.ble a b) b a
def mnB (a b : ℕ) : ℕ := cond (Nat.ble a b) a b

lemma mxB_eq (a b : ℕ) : mxB a b = max a b := by
  unfold mxB
  cases h : Nat.ble a b
  · have : ¬a ≤ b := fun h1 => by rw [Nat.ble_eq_true_of_le h1] at h; cases h
    simp only [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]; omega

lemma mnB_eq (a b : ℕ) : mnB a b = min a b := by
  unfold mnB
  cases h : Nat.ble a b
  · have : ¬a ≤ b := fun h1 => by rw [Nat.ble_eq_true_of_le h1] at h; cases h
    simp only [Bool.cond_false]; omega
  · have := Nat.le_of_ble_eq_true h
    simp only [Bool.cond_true]; omega

/-- The three stages for `S = 5` with `β₀ = x / W`, `β₁ = y / W`, `W = 100 V`. The first pair has `n = V`, `|a - b| = m`; the
second one has `N0 ≤ n ≤ N1` and `|a - b| = M` (`ex = true`) or `|a - b| ≥ M`. -/
def tri (ex : Bool) (V m N0 N1 M x y : ℕ) : Bool :=
  fN (Nat.mul 100 V) fun W =>
  and (fN (mxB m (Nat.add M 5)) fun B => fN (Nat.sub B 5) fun C =>
      fN (Nat.div (Nat.sub (mnB V (Nat.add N1 5)) B) 2) fun n => stage1 ex 5 V m N0 N1 M 20 0 y (Nat.add y W) 0 1 B C n)
    (and (fN (mxB m (mxB (Nat.add M 1) (Nat.add 3 (Nat.mod M 2)))) fun B => fN (Nat.sub B 1) fun C =>
        fN (Nat.div (Nat.sub (mnB V (Nat.add N1 1)) B) 2) fun n => stage1 ex 5 V m N0 N1 M 36 32 x (Nat.add x W) y W B C n)
      (fN (mxB m (mxB (Nat.sub M 3) (Nat.add 1 (Nat.mod M 2)))) fun B => fN (Nat.add B 3) fun C =>
        fN (Nat.div (Nat.sub (mnB V (Nat.sub N1 3)) B) 2) fun n => stage1 ex 5 V m N0 N1 M 20 32 1 1 x W B C n))

end

set_option maxHeartbeats 800000 in
theorem tri_sound {ex : Bool} {V m N0 N1 M0 x y a₂ a₃ a₄ a₅ N M : ℕ} (h : tri ex V m N0 N1 M0 x y = true)
    (hx : 0 < x) (hy : 0 < y) (hV : V = a₂ + a₃ + 2) (hm : (m : ℤ) = |(a₂ : ℤ) - a₃|) (hN : N = a₄ + a₅ + 2)
    (hM : (M : ℤ) = |(a₄ : ℤ) - a₅|) (hN0 : N0 ≤ N) (hN1 : N ≤ N1) (hM0 : M0 ≤ M) (hex : ex = true → M = M0)
    (hex2 : ex = true ∨ 2 ≤ M0) (hpar : (m + M0) % 2 = 1) (hpar' : (M + M0) % 2 = 0) :
    GapAtLeast (gridMatrix 2 2 5 a₂ a₃ a₄ a₅) 4.5579607 := by
  unfold tri at h
  simp only [fN_eq, mxB_eq, mnB_eq, Bool.and_eq_true] at h
  obtain ⟨h2, h1, h0⟩ := h
  change stage1 ex 5 V m N0 N1 M0 20 0 y (y + 100 * V) 0 1 (max m (M0 + 5)) (max m (M0 + 5) - 5)
    ((min V (N1 + 5) - max m (M0 + 5)) / 2) = true at h2
  change stage1 ex 5 V m N0 N1 M0 36 32 x (x + 100 * V) y (100 * V) (max m (max (M0 + 1) (3 + M0 % 2)))
    (max m (max (M0 + 1) (3 + M0 % 2)) - 1) ((min V (N1 + 1) - max m (max (M0 + 1) (3 + M0 % 2))) / 2) = true at h1
  change stage1 ex 5 V m N0 N1 M0 20 32 1 1 x (100 * V) (max m (max (M0 - 3) (1 + M0 % 2)))
    (max m (max (M0 - 3) (1 + M0 % 2)) + 3) ((min V (N1 - 3) - max m (max (M0 - 3) (1 + M0 % 2))) / 2) = true at h0
  have hW : 0 < 100 * V := by omega
  have hWr : (0 : ℝ) < ((100 * V : ℕ) : ℝ) := by exact_mod_cast hW
  have hxr : (0 : ℝ) < x := by exact_mod_cast hx
  have hyr : (0 : ℝ) < y := by exact_mod_cast hy
  have site : ∀ (k : ℕ) (B : ℤ), StCol 5 a₂ a₃ a₄ a₅ k B ↔ ((m : ℤ) ≤ B ∧ B + 2 ≤ V ∧ (B - V) % 2 = 0) ∧
      ((M : ℤ) ≤ B + (3 - 4 * k) ∧ B + (3 - 4 * k) + 2 ≤ N ∧ (B + (3 - 4 * k) - N) % 2 = 0) ∧
      -5 ≤ (3 - 4 * k : ℤ) ∧ (3 - 4 * k : ℤ) ≤ 5 ∧ 5 ≤ 2 * B + (3 - 4 * k) := fun k B => by
    unfold StCol
    rw [mem_gridSite]
    push_cast
    rcases abs_cases ((a₂ : ℤ) - a₃) with h1 | h1 <;> rcases abs_cases ((a₄ : ℤ) - a₅) with h2 | h2 <;> omega
  have hlam : 1024 * (4.5579607 : ℝ) ^ 2 ≤ 21274 := by norm_num
  have pV : (m + V) % 2 = 0 := by
    rcases abs_cases ((a₂ : ℤ) - a₃) with h1 | h1 <;> omega
  have pN : (M + N) % 2 = 0 := by
    rcases abs_cases ((a₄ : ℤ) - a₅) with h1 | h1 <;> omega
  refine gap_of_stages (n := 3) (by norm_num) (by norm_num)
    (fun k => if k = 0 then (x : ℝ) / ((100 * V : ℕ) : ℝ) else if k = 1 then (y : ℝ) / ((100 * V : ℕ) : ℝ) else 0)
    (fun k hk => ?_) (fun k hk => ?_) fun k hk K a ha hC => ?_
  · obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    · simp only [ite_true]; positivity
    · simp only [one_ne_zero, ite_false, ite_true]; positivity
  · obtain rfl : k = 2 := by omega
    norm_num
  · obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    · have := stage_sound (k := 0) (by norm_num) h0 hV hm hN hM hN0 hN1 hM0 hex hex2 (by push_cast; ring) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hW
        (fun B hB => by
          rw [site] at hB
          exact ⟨((B - max m (max (M0 - 3) (1 + M0 % 2) : ℕ)) / 2).toNat, by omega, by omega⟩)
        (fun he B hB hB2 => by
          rw [site] at hB2 ⊢
          have := hex he
          omega) hlam K a ha hC
      simpa using this
    · have := stage_sound (k := 1) (by norm_num) h1 hV hm hN hM hN0 hN1 hM0 hex hex2 (by push_cast; omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by omega) hW
        (fun B hB => by
          rw [site] at hB
          exact ⟨((B - max m (max (M0 + 1) (3 + M0 % 2) : ℕ)) / 2).toNat, by omega, by omega⟩)
        (fun he B hB hB2 => by
          rw [site] at hB2 ⊢
          have := hex he
          omega) hlam K a ha hC
      have e : (x : ℝ) / ((100 * V : ℕ) : ℝ) / (1 + (x : ℝ) / ((100 * V : ℕ) : ℝ)) = (x : ℝ) / ((x + 100 * V : ℕ) : ℝ) := by
        rw [Nat.cast_add]; field_simp; ring
      simp only [one_ne_zero, ite_false, ite_true, Nat.sub_self]
      rw [e]
      exact this
    · have := stage_sound (k := 2) (by norm_num) h2 hV hm hN hM hN0 hN1 hM0 hex hex2 (by push_cast; omega) (by omega) (by omega)
        (by norm_num) (by norm_num) (by norm_num) (by omega) (by norm_num)
        (fun B hB => by
          rw [site] at hB
          exact ⟨((B - max m (M0 + 5 : ℕ)) / 2).toNat, by omega, by omega⟩)
        (fun he B hB hB2 => by
          rw [site] at hB2 ⊢
          have := hex he
          omega) hlam K a ha hC
      have e : (y : ℝ) / ((100 * V : ℕ) : ℝ) / (1 + (y : ℝ) / ((100 * V : ℕ) : ℝ)) = (y : ℝ) / ((y + 100 * V : ℕ) : ℝ) := by
        rw [Nat.cast_add]; field_simp; ring
      simp only [show (2 : ℕ) ≠ 0 by norm_num, show (2 : ℕ) ≠ 1 by norm_num, show 2 - 1 = 1 by norm_num, one_ne_zero, ite_false,
        ite_true]
      rw [e]
      rw [Nat.cast_zero, zero_div] at this
      exact this

end VolumeGap
