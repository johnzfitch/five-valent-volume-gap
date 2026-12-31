/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the grid on the diagonals `c - b = s - 1`, `s - 3` as a block of
two chains.
-/
import VolumeGap.EqualWeightsBlock
import VolumeGap.SpinOneGrid

namespace VolumeGap

open Matrix Finset Module.End

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The sum of a function over the sites of one diagonal. -/
lemma diag_sum_le {A : Finset (ℤ × ℤ)} {K δ : ℤ} {F : ℤ × ℤ → ℝ} (hK : ∀ p ∈ A, -K ≤ p.1 ∧ p.1 ≤ K)
    (h0 : ∀ p, p ∉ A → F p = 0) :
    ∑ p ∈ A.filter (fun p => p.2 = p.1 + δ), F p = ∑ B ∈ Icc (-K) K, F (B, B + δ) := by
  have h1 : ∑ p ∈ A.filter (fun p => p.2 = p.1 + δ), F p =
      ∑ B ∈ (Icc (-K) K).filter (fun B => (B, B + δ) ∈ A), F (B, B + δ) := by
    refine sum_nbij' (fun p => p.1) (fun B => (B, B + δ)) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, y⟩ hp
      obtain ⟨hp, h⟩ := mem_filter.1 hp
      dsimp only at h ⊢
      subst h
      exact mem_filter.2 ⟨mem_Icc.2 (hK _ hp), hp⟩
    · intro B hB
      exact mem_filter.2 ⟨(mem_filter.1 hB).2, rfl⟩
    · rintro ⟨x, y⟩ hp
      obtain ⟨hp, h⟩ := mem_filter.1 hp
      dsimp only at h ⊢
      rw [h]
    · intro B _; rfl
    · rintro ⟨x, y⟩ hp
      obtain ⟨hp, h⟩ := mem_filter.1 hp
      dsimp only at h ⊢
      rw [h]
  rw [h1]
  refine sum_subset (filter_subset _ _) fun B hB h => h0 _ fun h2 => h (mem_filter.2 ⟨hB, h2⟩)

/-- The colour: `false` on the diagonals `c - b = s - 1` and `s - 3`. -/
def tailColour (S : ℕ) (p : ℤ × ℤ) : Bool := decide (¬(p.1 - p.2 + S - 2) % 4 = 0)

lemma gridMatrix_tailColour (p q : gridSite S a₂ a₃ a₄ a₅) (h : tailColour S p = tailColour S q) :
    gridMatrix 2 2 S a₂ a₃ a₄ a₅ p q = 0 := by
  have hp := mem_gridSite.1 p.2
  have hq := mem_gridSite.1 q.2
  simp only [tailColour, decide_eq_decide] at h
  unfold gridMatrix gridEntry linkKernel
  split_ifs <;> first | rfl | (exfalso; omega)

set_option maxHeartbeats 800000 in
/-- The gap from the estimate of the two rows of diagonals. -/
theorem gap_of_block (hS : S = 3 ∨ S = 4) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ (K : ℤ) (a x : ℤ → ℝ), InWin K a → InWin K x →
      (∀ B, a B ≠ 0 → (B, B + S - 2) ∈ gridSite S a₂ a₃ a₄ a₅) →
      (∀ B, x B ≠ 0 → (B, B + S - 6) ∈ gridSite S a₂ a₃ a₄ a₅) →
      g ^ 2 * (∑ B ∈ Icc (-K) K, a B ^ 2 + ∑ B ∈ Icc (-K) K, x B ^ 2) ≤
        ∑ B ∈ Icc (-K) K, (2 * gridD S a₄ a₅ (B, B + S) * a B + 2 * gridX S a₂ a₃ (B + 2, B + S) * a (B + 2)) ^ 2 +
        ∑ B ∈ Icc (-K) K, (2 * gridX S a₂ a₃ (B, B + S - 4) * a (B - 2) + 2 * gridD S a₄ a₅ (B, B + S - 2) * a B +
          (2 * gridD S a₄ a₅ (B, B + S - 4) * x B + 2 * gridX S a₂ a₃ (B + 2, B + S - 4) * x (B + 2))) ^ 2) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  refine gap_of_class gridMatrix_isHermitian (col := fun p => tailColour S p) gridMatrix_tailColour ?_ hg
  intro y hy
  set v : ℤ × ℤ → ℝ := fun q => if h : q ∈ gridSite S a₂ a₃ a₄ a₅ then y ⟨q, h⟩ else 0 with hv
  have hv0 : ∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → v p = 0 := fun p hp => by simp [hv, hp]
  have hvy : ∀ p : gridSite S a₂ a₃ a₄ a₅, y p = v p := fun p => by simp [hv]
  have hvc : ∀ p : ℤ × ℤ, (p.1 - p.2 + S - 2) % 4 ≠ 0 → v p = 0 := fun p hp => by
    by_cases h1 : p ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [← hvy ⟨p, h1⟩]; exact hy _ (by simp [tailColour, hp])
    · exact hv0 p h1
  set K : ℤ := a₂ + a₃ + 10 with hK
  have hKs : ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, 0 ≤ p.1 ∧ p.1 ≤ K - 10 := fun p hp => by
    have := mem_gridSite.1 hp; omega
  have hKs' : ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, -K ≤ p.1 ∧ p.1 ≤ K := fun p hp => by
    have := hKs p hp; omega
  set a : ℤ → ℝ := fun B => v (B, B + S - 2) with ha
  set x : ℤ → ℝ := fun B => v (B, B + S - 6) with hx
  have ha0 : ∀ B, a B ≠ 0 → (B, B + S - 2) ∈ gridSite S a₂ a₃ a₄ a₅ := fun B hB => by
    by_contra h1; exact hB (hv0 _ h1)
  have hx0 : ∀ B, x B ≠ 0 → (B, B + S - 6) ∈ gridSite S a₂ a₃ a₄ a₅ := fun B hB => by
    by_contra h1; exact hB (hv0 _ h1)
  have key := h K a x (fun B hB => by have := hKs _ (ha0 B hB); dsimp only at this; omega)
    (fun B hB => by have := hKs _ (hx0 B hB); dsimp only at this; omega) ha0 hx0
  -- the norm of the vector
  have n1 : ∑ p, y p ^ 2 = ∑ B ∈ Icc (-K) K, a B ^ 2 + ∑ B ∈ Icc (-K) K, x B ^ 2 := by
    have e1 : ∑ p, y p ^ 2 = ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, v p ^ 2 := by
      rw [← Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) (fun p => v p ^ 2)]
      exact sum_congr rfl fun p _ => congrArg (· ^ 2) (hvy p)
    have e2 := diag_sum_le (δ := S - 2) (F := fun p => v p ^ 2) hKs' (fun p hp => by simp [hv0 p hp])
    have e3 := diag_sum_le (δ := S - 6) (F := fun p => v p ^ 2) hKs' (fun p hp => by simp [hv0 p hp])
    simp only [← add_sub_assoc] at e2 e3
    rw [e1, ← e2, ← e3, ← sum_union]
    · refine (sum_subset (union_subset (filter_subset _ _) (filter_subset _ _)) fun p hp hp' => ?_).symm
      have h1 := mem_gridSite.1 hp
      by_cases h2 : (p.1 - p.2 + S - 2) % 4 = 0
      · exfalso; apply hp'
        have h3 : p.2 = p.1 + S - 2 ∨ p.2 = p.1 + S - 6 := by omega
        exact h3.elim (fun h4 => mem_union_left _ (mem_filter.2 ⟨hp, h4⟩))
          (fun h4 => mem_union_right _ (mem_filter.2 ⟨hp, h4⟩))
      · rw [hvc p h2]; norm_num
    · rw [disjoint_left]
      intro p h1 h2
      have := (mem_filter.1 h1).2
      have := (mem_filter.1 h2).2
      omega
  rw [n1]
  refine key.trans ?_
  -- the norm of the image
  set G := gridOp 2 2 S a₂ a₃ a₄ a₅ v with hG
  have hG0 : ∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → G p = 0 := fun p hp => gridOp_support hv0 hp
  have e1 : ∑ p, (gridMatrix 2 2 S a₂ a₃ a₄ a₅ *ᵥ y) p ^ 2 = ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, G p ^ 2 := by
    rw [← Finset.sum_coe_sort (gridSite S a₂ a₃ a₄ a₅) (fun p => G p ^ 2)]
    exact sum_congr rfl fun p _ => congrArg (· ^ 2) (gridMatrix_mulVec y p)
  have e2 := diag_sum_le (δ := S) (F := fun p => G p ^ 2) hKs' (fun p hp => by simp [hG0 p hp])
  have e3 := diag_sum_le (δ := S - 4) (F := fun p => G p ^ 2) hKs' (fun p hp => by simp [hG0 p hp])
  rw [e1]
  have e4 : ∑ B ∈ Icc (-K) K, G (B, B + S) ^ 2 + ∑ B ∈ Icc (-K) K, G (B, B + (S - 4)) ^ 2 ≤
      ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, G p ^ 2 := by
    rw [← e2, ← e3, ← sum_union]
    · exact sum_le_sum_of_subset_of_nonneg (union_subset (filter_subset _ _) (filter_subset _ _))
        fun p _ _ => sq_nonneg _
    · rw [disjoint_left]
      intro p h1 h2
      have := (mem_filter.1 h1).2
      have := (mem_filter.1 h2).2
      omega
  refine le_trans (le_of_eq ?_) e4
  congr 1
  · refine sum_congr rfl fun B _ => ?_
    have z1 : v (B - 2, B + S) = 0 := hv0 _ fun h1 => by have := mem_gridSite.1 h1; omega
    have z2 : v (B, B + S + 2) = 0 := hv0 _ fun h1 => by have := mem_gridSite.1 h1; omega
    rw [hG, gridOp_apply]
    dsimp only
    rw [z1, z2, ha, abs_two]
    dsimp only
    rw [show B + 2 + (S : ℤ) - 2 = B + S by ring]
    ring
  · refine sum_congr rfl fun B _ => ?_
    rw [hG, gridOp_apply]
    dsimp only
    rw [ha, hx, abs_two]
    dsimp only
    rw [show B + 2 + (S : ℤ) - 6 = B + (S - 4) by ring, show B - 2 + (S : ℤ) - 2 = B + (S - 4) by ring,
      show B + ((S : ℤ) - 4) + 2 = B + S - 2 by ring, show B + ((S : ℤ) - 4) - 2 = B + S - 6 by ring,
      show B + (S : ℤ) - 4 = B + (S - 4) by ring]
    ring

end VolumeGap
