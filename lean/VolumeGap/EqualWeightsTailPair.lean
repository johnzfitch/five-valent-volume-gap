/-
The slice `j₁ = 2` with a large outer spin: the pairs `(j, j + 1/2)` and `(k, k + 1/2)`, where both lowest labels are `1/2`.
-/
import VolumeGap.EqualWeightsTailRegimes

namespace VolumeGap

variable {a₂ a₃ a₄ a₅ : ℕ}

lemma pair_Q0 {N2 b : ℝ} (hb : 0 ≤ b) : tE0 2 b * tP N2 (1 / 4) (b + 2) = b * (b + 5 / 2) * (N2 - (b + 2) ^ 2) := by
  unfold tE0 tP
  rw [show 2 * b + 2 * 2 - 1 = 2 * b + 3 by ring]
  field_simp
  ring

lemma pair_P0 {n2 b : ℝ} (hb : 0 ≤ b) :
    tR0 2 b * tP n2 (1 / 4) (b + 1) = (b + 3) * (b + 1 / 2) * (n2 - (b + 1) ^ 2) := by
  unfold tR0 tP
  field_simp
  ring

lemma pair_Q1 {N2 b : ℝ} (hb : 1 ≤ b) :
    tE1 2 b * tP N2 (1 / 4) (b + (2 - 2)) = (b + 3 / 2) * (b - 1) * (N2 - b ^ 2) := by
  rw [tE1_two]; unfold tP
  have h1 : 2 * b - 1 ≠ 0 := by linarith
  have h2 : 2 * b + 1 ≠ 0 := by linarith
  field_simp
  ring

lemma pair_P1 {n2 b : ℝ} (hb : 0 ≤ b) :
    tR1 2 b * tP n2 (1 / 4) (b + 1) = (b + 2) * (b - 1 / 2) * (n2 - (b + 1) ^ 2) := by
  unfold tR1 tP
  field_simp
  ring

lemma pair_lam {c n N2 : ℝ} (hc : 1 / 2 ≤ c) (hn : c + 1 ≤ n) (hN : (n + 2) ^ 2 ≤ N2) :
    tLam 2 (n ^ 2) (1 / 4) N2 (1 / 4) c ≤ 0 := by
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℝ, 0 ≤ i ∧ c = 1 / 2 + i := ⟨c - 1 / 2, by linarith, by ring⟩
  obtain ⟨j, hj, rfl⟩ : ∃ j : ℝ, 0 ≤ j ∧ n = 1 / 2 + i + 1 + j := ⟨n - (1 / 2 + i) - 1, by linarith, by ring⟩
  obtain ⟨ga, hga, rfl⟩ : ∃ ga : ℝ, 0 ≤ ga ∧ N2 = (1 / 2 + i + 1 + j + 2) ^ 2 + ga :=
    ⟨N2 - (1 / 2 + i + 1 + j + 2) ^ 2, by linarith, by ring⟩
  have e : tLam 2 ((1 / 2 + i + 1 + j) ^ 2) (1 / 4) ((1 / 2 + i + 1 + j + 2) ^ 2 + ga) (1 / 4) (1 / 2 + i) =
      -(3 * (2 * ga * i + 3 * ga + 8 * i * j + 8 * i + 12 * j + 18) / 4) := by
    unfold tLam tP
    rw [show 2 * (1 / 2 + i) + 2 * 2 - 1 = 2 * i + 4 by ring, show 2 * (1 / 2 + i) + 2 * 2 - 3 = 2 * i + 2 by ring,
      show 2 * (1 / 2 + i) + 1 = 2 * i + 2 by ring, show 2 * (1 / 2 + i) + 3 = 2 * i + 4 by ring]
    field_simp
    ring
  rw [e]
  have : 0 ≤ 3 * (2 * ga * i + 3 * ga + 8 * i * j + 8 * i + 12 * j + 18) / 4 := by positivity
  linarith

/-- The gain with the weight `-D b²/2`. -/
lemma pair_gain {D Z κ π b Q : ℝ} (hD : 0 < D) (hZ : 0 ≤ Z) (_hκ : 0 ≤ κ)
    (hπ : b ^ 2 * π ≤ ((b + 1) ^ 2 - 1 / 4) * κ) (hQ : Z * κ ≤ Q + -(D * b ^ 2 / 2)) (hQ0 : 0 < Q + -(D * b ^ 2 / 2))
    (hb : 0 ≤ b) :
    D / 8 ≤ -(D * b ^ 2 / 2) * (π * Z) / (Q + -(D * b ^ 2 / 2)) - -(D * (b + 1) ^ 2 / 2) := by
  have h1 : -(D * (b + 1) ^ 2 / 2) + D / 8 ≤ -(D * b ^ 2 / 2) * (π * Z) / (Q + -(D * b ^ 2 / 2)) := by
    rw [le_div_iff₀ hQ0]
    have h2 : 0 ≤ D / 2 * ((b + 1) ^ 2 - 1 / 4) := mul_nonneg (by linarith) (by nlinarith)
    have h3 := mul_le_mul_of_nonneg_left hQ h2
    have h4 := mul_le_mul_of_nonneg_left hπ (show 0 ≤ D / 2 * Z by positivity)
    nlinarith
  linarith

set_option maxHeartbeats 800000 in
theorem regime_pair {g : ℝ} (hg : g = 4.5579607) (m1 : mSq a₂ a₃ = 1 / 4) (m2 : mSq a₄ a₅ = 1 / 4)
    (hpar : ∀ B, (ColA 4 a₂ a₃ a₄ a₅ B ∨ ColX 4 a₂ a₃ a₄ a₅ B) → B % 2 = 1)
    (hN : nL a₂ a₃ + 2 ≤ nL a₄ a₅) (hbig : 42 ≤ nL a₄ a₅ ^ 2 - nL a₂ a₃ ^ 2) :
    GapAtLeast (gridMatrix 2 2 4 a₂ a₃ a₄ a₅) g := by
  have hS : (4 : ℕ) = 3 ∨ (4 : ℕ) = 4 := Or.inr rfl
  obtain ⟨hg0, hg1, hg2⟩ := scale_bounds (S := 4) hS (g := g) (by norm_num) (fun _ => hg)
  obtain ⟨n, hn'⟩ : ∃ n, n = nL a₂ a₃ := ⟨_, rfl⟩
  obtain ⟨N, hN'⟩ : ∃ N, N = nL a₄ a₅ := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by
    rw [hn']; unfold nL
    have : (0 : ℝ) ≤ a₂ := Nat.cast_nonneg _
    have : (0 : ℝ) ≤ a₃ := Nat.cast_nonneg _
    linarith
  rw [← hn', ← hN'] at hN
  rw [← hN', ← hn'] at hbig
  obtain ⟨D, hD⟩ : ∃ D, D = N ^ 2 - n ^ 2 := ⟨_, rfl⟩
  have hD1 : 4 * n + 4 ≤ D := by rw [hD]; nlinarith
  have hD2 : 42 ≤ D := by rw [hD]; exact hbig
  have hD0 : 0 < D := by linarith
  have hN2 : N ^ 2 = n ^ 2 + D := by rw [hD]; ring
  have s4 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have Q0 : ∀ b : ℝ, 0 ≤ b → rowQ0 4 a₄ a₅ b = b * (b + 5 / 2) * (n ^ 2 + D - (b + 2) ^ 2) := fun b hb => by
    unfold rowQ0; rw [s4, nSq_eq, m2, ← hN', hN2, pair_Q0 hb]
  have P0 : ∀ b : ℝ, 0 ≤ b → rowP0 4 a₂ a₃ b = (b + 3) * (b + 1 / 2) * (n ^ 2 - (b + 1) ^ 2) := fun b hb => by
    unfold rowP0; rw [s4, nSq_eq, m1, ← hn', pair_P0 hb]
  have Q1 : ∀ b : ℝ, 1 ≤ b → rowQ1 4 a₄ a₅ b = (b + 3 / 2) * (b - 1) * (n ^ 2 + D - b ^ 2) := fun b hb => by
    unfold rowQ1; rw [s4, nSq_eq, m2, ← hN', hN2, pair_Q1 hb]
  have P1 : ∀ b : ℝ, 0 ≤ b → rowP1 4 a₂ a₃ b = (b + 2) * (b - 1 / 2) * (n ^ 2 - (b + 1) ^ 2) := fun b hb => by
    unfold rowP1; rw [s4, nSq_eq, m1, ← hn', pair_P1 hb]
  -- the denominators
  have L0 : ∀ b : ℝ, 1 / 2 ≤ b → b + 1 ≤ n → (n ^ 2 - (b + 1) ^ 2) * (b * (b + 5 / 2)) ≤
      rowQ0 4 a₄ a₅ b + -(D * b ^ 2 / 2) ∧ 0 < rowQ0 4 a₄ a₅ b + -(D * b ^ 2 / 2) ∧ 0 ≤ n ^ 2 - (b + 1) ^ 2 := by
    intro b h1 h2
    have hZ : 0 ≤ n ^ 2 - (b + 1) ^ 2 := by nlinarith
    have hb2 : 0 < b * (b + 5 / 2) := by positivity
    have h3 : (n ^ 2 - (b + 1) ^ 2) * (b * (b + 5 / 2)) + D * b * (5 / 4) ≤ rowQ0 4 a₄ a₅ b + -(D * b ^ 2 / 2) := by
      rw [Q0 b (by linarith)]
      have h5 : 2 * b + 3 ≤ D / 2 := by linarith
      have := mul_le_mul_of_nonneg_left h5 hb2.le
      nlinarith
    have h4 : 0 < D * b * (5 / 4) := by positivity
    exact ⟨by linarith, by nlinarith [mul_nonneg hZ hb2.le], hZ⟩
  have L1 : ∀ b : ℝ, 3 / 2 ≤ b → b + 1 ≤ n → (n ^ 2 - (b + 1) ^ 2) * ((b + 3 / 2) * (b - 1)) ≤
      rowQ1 4 a₄ a₅ b + -(D * b ^ 2 / 2) ∧ 0 < rowQ1 4 a₄ a₅ b + -(D * b ^ 2 / 2) ∧ 0 ≤ n ^ 2 - (b + 1) ^ 2 := by
    intro b h1 h2
    have hZ : 0 ≤ n ^ 2 - (b + 1) ^ 2 := by nlinarith
    have hb2 : 0 < (b + 3 / 2) * (b - 1) := mul_pos (by linarith) (by linarith)
    have h5 : 3 / 8 ≤ (b + 3 / 2) * (b - 1) - b ^ 2 / 2 := by nlinarith
    have h6 := mul_le_mul_of_nonneg_left h5 hD0.le
    have h7 : 0 ≤ (b + 3 / 2) * (b - 1) * (2 * b + 1) := by positivity
    have h3 : (n ^ 2 - (b + 1) ^ 2) * ((b + 3 / 2) * (b - 1)) + D * (3 / 8) ≤ rowQ1 4 a₄ a₅ b + -(D * b ^ 2 / 2) := by
      rw [Q1 b (by linarith)]
      nlinarith
    exact ⟨by linarith, by nlinarith [mul_nonneg hZ hb2.le], hZ⟩
  refine gap_of_tail hS hg0 (ε := 1 / 2) (by norm_num) (by norm_num)
    (fun c => -(D * (c - 1) ^ 2 / 2) * rowP0 4 a₂ a₃ (c - 1) / (rowQ0 4 a₄ a₅ (c - 1) + -(D * (c - 1) ^ 2 / 2)))
    (fun b => -(D * b ^ 2 / 2))
    (fun c => -(D * (c - 1) ^ 2 / 2) * rowP1 4 a₂ a₃ (c - 1) / (rowQ1 4 a₄ a₅ (c - 1) + -(D * (c - 1) ^ 2 / 2)))
    (fun b => -(D * b ^ 2 / 2)) (fun B hB => ?_) (fun B hB _ => ?_) (fun B hB => ?_) (fun B hB _ => ?_)
    (fun B hB => hg1 _ ?_) (fun B hB => hg2 _ _ (by norm_num) ?_)
  · obtain ⟨b1, -, b3, -, -⟩ := colA_facts hS hB
    have hp := hpar _ (Or.inl hB)
    rw [← hn'] at b3
    push_cast at b1 b3
    simp only [add_sub_cancel_right]
    have hB1 : -1 ≤ B := by
      have : (-1 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    rcases (show B = -1 ∨ 1 ≤ B by omega) with h | h
    · right
      refine ⟨fun h' => ?_, Or.inl (le_of_eq ?_)⟩
      · have := (colA_facts hS h').1
        rw [h] at this; norm_num at this
      · have : rowP0 4 a₂ a₃ ((B : ℝ) / 2) = 0 := by
          rw [h]; unfold rowP0 tP; rw [m1]; norm_num
        rw [this, mul_zero, zero_div]
    · left
      have h' : (1 : ℝ) ≤ B := by exact_mod_cast h
      obtain ⟨-, l2, -⟩ := L0 ((B : ℝ) / 2) (by linarith) (by linarith)
      exact ⟨by omega, l2, (div_mul_cancel₀ _ l2.ne').le⟩
  · obtain ⟨b1, -, b3, -, -⟩ := colA_facts hS hB
    rw [← hn'] at b3
    exact (L0 _ b1 b3).2.1.le
  · obtain ⟨b1, -, b3, -, -⟩ := colX_facts hS hB
    have hp := hpar _ (Or.inr hB)
    rw [← hn'] at b3
    push_cast at b1 b3
    simp only [add_sub_cancel_right]
    have hB1 : 1 ≤ B := by
      have : (1 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    rcases (show B = 1 ∨ 3 ≤ B by omega) with h | h
    · right
      refine ⟨fun h' => ?_, le_of_eq ?_⟩
      · have := (colX_facts hS h').1
        rw [h] at this; norm_num at this
      · have : rowP1 4 a₂ a₃ ((B : ℝ) / 2) = 0 := by
          rw [h]; unfold rowP1 tR1; norm_num
        rw [this, mul_zero, zero_div]
    · left
      intro x _ hx _
      have h' : (3 : ℝ) ≤ B := by exact_mod_cast h
      obtain ⟨-, l2, -⟩ := L1 ((B : ℝ) / 2) (by linarith) (by linarith)
      rw [hx h]
      exact ⟨l2, (div_mul_cancel₀ _ l2.ne').le⟩
  · obtain ⟨b1, -, b3, -, -⟩ := colX_facts hS hB
    rw [← hn'] at b3
    exact (L1 _ b1 b3).2.1.le
  · obtain ⟨b1, -, b3, -, -⟩ := colA_facts hS hB
    have hp := hpar _ (Or.inl hB)
    rw [← hn'] at b3
    have hlam := pair_lam (N2 := N ^ 2) b1 b3 (by nlinarith)
    simp only [s4, nSq_eq, m1, m2, ← hn', ← hN']
    have hB1 : 1 ≤ B := by
      have : (1 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    have hV : D / 8 ≤ -(D * ((B : ℝ) / 2 - 1) ^ 2 / 2) * rowP0 4 a₂ a₃ ((B : ℝ) / 2 - 1) /
        (rowQ0 4 a₄ a₅ ((B : ℝ) / 2 - 1) + -(D * ((B : ℝ) / 2 - 1) ^ 2 / 2)) - -(D * ((B : ℝ) / 2) ^ 2 / 2) := by
      rcases (show B = 1 ∨ 3 ≤ B by omega) with h | h
      · have : rowP0 4 a₂ a₃ ((B : ℝ) / 2 - 1) = 0 := by
          rw [h]; unfold rowP0 tP; rw [m1]; norm_num
        rw [this, h, mul_zero, zero_div]
        norm_num
        linarith
      · have h' : (3 : ℝ) ≤ B := by exact_mod_cast h
        obtain ⟨b, hb⟩ : ∃ b : ℝ, b = B / 2 - 1 := ⟨_, rfl⟩
        rw [show (B : ℝ) / 2 = b + 1 by rw [hb]; ring, add_sub_cancel_right]
        obtain ⟨l1, l2, l3⟩ := L0 b (by linarith) (by linarith)
        rw [P0 b (by linarith)]
        exact pair_gain hD0 l3 (by nlinarith) (by nlinarith [sq_nonneg b, mul_nonneg (show 0 ≤ b by linarith) (sq_nonneg b)])
          l1 l2 (by linarith)
    norm_num at hV hlam ⊢
    linarith
  · obtain ⟨b1, -, b3, -, -⟩ := colX_facts hS hB
    have hp := hpar _ (Or.inr hB)
    rw [← hn'] at b3
    have hB1 : 3 ≤ B := by
      have : (3 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    have hV : D / 8 ≤ -(D * ((B : ℝ) / 2 - 1) ^ 2 / 2) * rowP1 4 a₂ a₃ ((B : ℝ) / 2 - 1) /
        (rowQ1 4 a₄ a₅ ((B : ℝ) / 2 - 1) + -(D * ((B : ℝ) / 2 - 1) ^ 2 / 2)) - -(D * ((B : ℝ) / 2) ^ 2 / 2) := by
      rcases (show B = 3 ∨ 5 ≤ B by omega) with h | h
      · have : rowP1 4 a₂ a₃ ((B : ℝ) / 2 - 1) = 0 := by
          rw [h]; unfold rowP1 tR1; norm_num
        rw [this, h, mul_zero, zero_div]
        norm_num
        linarith
      · have h' : (5 : ℝ) ≤ B := by exact_mod_cast h
        obtain ⟨b, hb⟩ : ∃ b : ℝ, b = B / 2 - 1 := ⟨_, rfl⟩
        rw [show (B : ℝ) / 2 = b + 1 by rw [hb]; ring, add_sub_cancel_right]
        obtain ⟨l1, l2, l3⟩ := L1 b (by linarith) (by linarith)
        rw [P1 b (by linarith)]
        refine pair_gain hD0 l3 (mul_nonneg (by linarith) (by linarith)) ?_ l1 l2 (by linarith)
        obtain ⟨y, hy, hy0⟩ : ∃ y : ℝ, b = 3 / 2 + y ∧ 0 ≤ y := ⟨b - 3 / 2, by ring, by linarith⟩
        rw [hy, ← sub_nonneg]
        ring_nf
        positivity
    linarith

end VolumeGap
