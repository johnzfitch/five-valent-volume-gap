/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the gap from weights of the two chains.
-/
import VolumeGap.EqualWeightsTailGap

namespace VolumeGap

open Finset

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The reduced squares of the links in the row `b`. -/
noncomputable def rowQ0 (S a₄ a₅ : ℕ) (b : ℝ) : ℝ := tE0 (S / 2) b * tP (nSq a₄ a₅) (mSq a₄ a₅) (b + S / 2)
noncomputable def rowP0 (S a₂ a₃ : ℕ) (b : ℝ) : ℝ := tR0 (S / 2) b * tP (nSq a₂ a₃) (mSq a₂ a₃) (b + 1)
noncomputable def rowQ1 (S a₄ a₅ : ℕ) (b : ℝ) : ℝ := tE1 (S / 2) b * tP (nSq a₄ a₅) (mSq a₄ a₅) (b + (S / 2 - 2))
noncomputable def rowP1 (S a₂ a₃ : ℕ) (b : ℝ) : ℝ := tR1 (S / 2) b * tP (nSq a₂ a₃) (mSq a₂ a₃) (b + 1)

lemma second_q_zero (hS : S = 3 ∨ S = 4) {B : ℤ} (h1 : 1 ≤ B) (h2 : B ≤ 2) : gridD S a₄ a₅ (B, B + S - 4) = 0 := by
  have h1' : (1 : ℝ) ≤ B := by exact_mod_cast h1
  have h2' : (B : ℝ) ≤ 2 := by exact_mod_cast h2
  unfold gridD
  rw [Real.sqrt_eq_zero_of_nonpos (x := gridF _ _ * _), mul_zero]
  refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_
  · unfold gridF
    rcases hS with rfl | rfl <;> push_cast <;> ring_nf <;> norm_num
  · unfold gridG
    refine mul_nonpos_of_nonneg_of_nonpos ?_ ?_ <;> rcases hS with rfl | rfl <;> push_cast <;> linarith

theorem gap_of_tail (hS : S = 3 ∨ S = 4) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε)
    (hρ : 0 ≤ 1 - ε * ((S - 1 : ℝ) / (S / 2))) (u w u' w' : ℝ → ℝ)
    (k0 : ∀ B, ColA S a₂ a₃ a₄ a₅ (B + 2) →
      (0 ≤ B ∧ 0 < rowQ0 S a₄ a₅ (B / 2) + w (B / 2) ∧
        u (B / 2 + 1) * (rowQ0 S a₄ a₅ (B / 2) + w (B / 2)) ≤ w (B / 2) * rowP0 S a₂ a₃ (B / 2)) ∨
      (¬ColA S a₂ a₃ a₄ a₅ B ∧ (u (B / 2 + 1) ≤ 0 ∨ 0 ≤ B ∧ u (B / 2 + 1) ≤ rowP0 S a₂ a₃ (B / 2))))
    (t0 : ∀ B, ColA S a₂ a₃ a₄ a₅ B → ¬ColA S a₂ a₃ a₄ a₅ (B + 2) → 0 ≤ rowQ0 S a₄ a₅ (B / 2) + w (B / 2))
    (k1 : ∀ B, ColX S a₂ a₃ a₄ a₅ (B + 2) →
      (∀ x : ℝ, 0 ≤ x → (3 ≤ B → x = rowQ1 S a₄ a₅ (B / 2)) → (B ≤ 2 → x = 0) →
        0 < x + w' (B / 2) ∧ u' (B / 2 + 1) * (x + w' (B / 2)) ≤ w' (B / 2) * rowP1 S a₂ a₃ (B / 2)) ∨
      (¬ColX S a₂ a₃ a₄ a₅ B ∧ u' (B / 2 + 1) ≤ rowP1 S a₂ a₃ (B / 2)))
    (t1 : ∀ B, ColX S a₂ a₃ a₄ a₅ B → ¬ColX S a₂ a₃ a₄ a₅ (B + 2) → 0 ≤ rowQ1 S a₄ a₅ (B / 2) + w' (B / 2))
    (hV : ∀ B : ℤ, ColA S a₂ a₃ a₄ a₅ B → g ^ 2 ≤ 8 * (S / 2 : ℝ) * ((1 - ε * ((S - 1 : ℝ) / (S / 2))) *
      (u (B / 2) - w (B / 2)) - ε * tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2)))
    (hV' : ∀ B : ℤ, ColX S a₂ a₃ a₄ a₅ B → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * (ε * (u' (B / 2) - w' (B / 2)))) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  have c0 : (0 : ℝ) < 8 * (S / 2 : ℝ) := by rcases hS with rfl | rfl <;> norm_num
  have c1 : (0 : ℝ) < 24 * (S / 2 - 1 : ℝ) := by rcases hS with rfl | rfl <;> norm_num
  refine gap_of_block hS hg fun K a x ha hx ha' hx' => ?_
  have shift : ∀ B : ℤ, ((B + 2 : ℤ) : ℝ) / 2 = B / 2 + 1 := fun B => by push_cast; ring
  refine block_bound (C := ColA S a₂ a₃ a₄ a₅) (D := ColX S a₂ a₃ a₄ a₅)
    (u := fun B => 8 * (S / 2 : ℝ) * u (B / 2)) (w := fun B => 8 * (S / 2 : ℝ) * w (B / 2))
    (u' := fun B => 24 * (S / 2 - 1 : ℝ) * u' (B / 2)) (w' := fun B => 24 * (S / 2 - 1 : ℝ) * w' (B / 2))
    (q := fun B => 2 * gridD S a₄ a₅ (B, B + S)) (p := fun B => 2 * gridX S a₂ a₃ (B + 2, B + S))
    (q' := fun B => 2 * gridD S a₄ a₅ (B, B + S - 4)) (p' := fun B => 2 * gridX S a₂ a₃ (B + 2, B + S - 4))
    (n₁ := fun B => 2 * gridX S a₂ a₃ (B, B + S - 4)) (n₂ := fun B => 2 * gridD S a₄ a₅ (B, B + S - 2))
    (Λ := fun B => 8 * (S / 2 : ℝ) * tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2))
    (ρ := (S - 1 : ℝ) / (S / 2)) ⟨?_, ?_⟩ ⟨?_, ?_⟩ ha hx
    (fun B hB => by_contra fun h => hB (ha' B h)) (fun B hB => by_contra fun h => hB (hx' B h)) hε hρ
    (fun B _ _ => coupling_cross hS) (fun B hB => (coupling_diag hS hB).le) (fun B hB => ?_) (fun B hB => ?_)
  · intro B hB
    simp only [shift]
    rcases k0 B hB with ⟨h0, h1, h2⟩ | ⟨h0, h1⟩
    · left
      obtain ⟨e1, e2⟩ := first_links hS hB h0
      simp only [rowQ0, rowP0] at h1 h2
      rw [e1, e2]
      constructor
      · rw [← mul_add]; exact mul_pos c0 h1
      · have := mul_le_mul_of_nonneg_left h2 (mul_pos c0 c0).le
        linarith
    · right
      refine ⟨h0, ?_⟩
      rcases h1 with h1 | ⟨h3, h1⟩
      · exact (mul_nonpos_of_nonneg_of_nonpos c0.le h1).trans (sq_nonneg _)
      · rw [(first_links hS hB h3).2]
        exact mul_le_mul_of_nonneg_left h1 c0.le
  · intro B hB hB2
    have := t0 B hB hB2
    simp only [rowQ0] at this
    simp only [first_q hS hB, ← mul_add]
    exact mul_nonneg c0.le this
  · intro B hB
    simp only [shift]
    have hm := mem_gridSite.1 hB
    dsimp only at hm
    rw [second_p hS hB]
    rcases k1 B hB with h1 | ⟨h0, h1⟩
    · left
      obtain ⟨X, hX⟩ : ∃ X, (2 * gridD S a₄ a₅ (B, B + S - 4)) ^ 2 = 24 * (S / 2 - 1 : ℝ) * X :=
        ⟨(2 * gridD S a₄ a₅ (B, B + S - 4)) ^ 2 / (24 * (S / 2 - 1 : ℝ)), (mul_div_cancel₀ _ c1.ne').symm⟩
      have hX0 : 0 ≤ X := by
        have : 0 ≤ 24 * (S / 2 - 1 : ℝ) * X := hX ▸ sq_nonneg _
        exact nonneg_of_mul_nonneg_right this c1
      obtain ⟨h2, h3⟩ := h1 X hX0 (fun h3 => by
          have := second_q (a₄ := a₄) (a₅ := a₅) hS h3 (by omega) (by omega) (by omega)
          rw [hX] at this
          exact mul_left_cancel₀ c1.ne' this) (fun h3 => by
          rw [second_q_zero hS (by omega) h3] at hX
          have h4 : 24 * (S / 2 - 1 : ℝ) * X = 0 := by rw [← hX]; norm_num
          exact (mul_eq_zero.1 h4).resolve_left c1.ne')
      simp only [rowP1] at h3
      rw [hX]
      constructor
      · rw [← mul_add]; exact mul_pos c1 h2
      · have := mul_le_mul_of_nonneg_left h3 (mul_pos c1 c1).le
        linarith
    · right
      exact ⟨h0, mul_le_mul_of_nonneg_left h1 c1.le⟩
  · intro B hB hB2
    have hm := mem_gridSite.1 hB
    dsimp only at hm
    have := t1 B hB hB2
    simp only [rowQ1] at this
    simp only [second_q (a₄ := a₄) (a₅ := a₅) hS (show 3 ≤ B by omega) (by omega) (by omega) (by omega), ← mul_add]
    exact mul_nonneg c1.le this
  · have := hV B hB
    linarith
  · have := hV' B hB
    linarith

end VolumeGap
