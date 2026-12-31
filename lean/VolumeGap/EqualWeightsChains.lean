/-
The slices `j₁ = 3/2` and `j₁ = 2`: the certificate of the gap, separated into the two chains, and the weights
`n (n - L) (α + β L)` of the rows.
-/
import VolumeGap.EqualWeightsTailRegimes

namespace VolumeGap

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- Weights of the first chain whose gain covers the gap and the loss by the coupling. -/
def FirstChain (S a₂ a₃ a₄ a₅ : ℕ) (g ε : ℝ) : Prop := ∃ u w : ℝ → ℝ,
  (∀ B, ColA S a₂ a₃ a₄ a₅ (B + 2) →
      (0 ≤ B ∧ 0 < rowQ0 S a₄ a₅ (B / 2) + w (B / 2) ∧
        u (B / 2 + 1) * (rowQ0 S a₄ a₅ (B / 2) + w (B / 2)) ≤ w (B / 2) * rowP0 S a₂ a₃ (B / 2)) ∨
      (¬ColA S a₂ a₃ a₄ a₅ B ∧ (u (B / 2 + 1) ≤ 0 ∨ 0 ≤ B ∧ u (B / 2 + 1) ≤ rowP0 S a₂ a₃ (B / 2)))) ∧
  (∀ B, ColA S a₂ a₃ a₄ a₅ B → ¬ColA S a₂ a₃ a₄ a₅ (B + 2) → 0 ≤ rowQ0 S a₄ a₅ (B / 2) + w (B / 2)) ∧
  (∀ B : ℤ, ColA S a₂ a₃ a₄ a₅ B → g ^ 2 ≤ 8 * (S / 2 : ℝ) * ((1 - ε * ((S - 1 : ℝ) / (S / 2))) *
      (u (B / 2) - w (B / 2)) - ε * tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2)))

/-- Weights of the second chain. -/
def SecondChain (S a₂ a₃ a₄ a₅ : ℕ) (g ε : ℝ) : Prop := ∃ u' w' : ℝ → ℝ,
  (∀ B, ColX S a₂ a₃ a₄ a₅ (B + 2) →
      (∀ x : ℝ, 0 ≤ x → (3 ≤ B → x = rowQ1 S a₄ a₅ (B / 2)) → (B ≤ 2 → x = 0) →
        0 < x + w' (B / 2) ∧ u' (B / 2 + 1) * (x + w' (B / 2)) ≤ w' (B / 2) * rowP1 S a₂ a₃ (B / 2)) ∨
      (¬ColX S a₂ a₃ a₄ a₅ B ∧ u' (B / 2 + 1) ≤ rowP1 S a₂ a₃ (B / 2))) ∧
  (∀ B, ColX S a₂ a₃ a₄ a₅ B → ¬ColX S a₂ a₃ a₄ a₅ (B + 2) → 0 ≤ rowQ1 S a₄ a₅ (B / 2) + w' (B / 2)) ∧
  (∀ B : ℤ, ColX S a₂ a₃ a₄ a₅ B → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * (ε * (u' (B / 2) - w' (B / 2))))

theorem gap_of_chains (hS : S = 3 ∨ S = 4) {g ε : ℝ} (hg : 0 ≤ g) (hε : 0 < ε)
    (hρ : 0 ≤ 1 - ε * ((S - 1 : ℝ) / (S / 2))) (h : FirstChain S a₂ a₃ a₄ a₅ g ε) (h' : SecondChain S a₂ a₃ a₄ a₅ g ε) :
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) g := by
  obtain ⟨u, w, k0, t0, hV⟩ := h
  obtain ⟨u', w', k1, t1, hV'⟩ := h'
  exact gap_of_tail hS hg hε hρ u w u' w' k0 t0 k1 t1 hV hV'

/-- The weight `n (n - L) (α + β L)` of a row. -/
noncomputable def rowA (α β n L : ℝ) : ℝ := n * (n - L) * (α + β * L)

section
variable {α β n : ℝ}

lemma rowA_pos (hα : 0 < α) (hβ : 0 ≤ β) (hn : 0 < n) {L : ℝ} (h : 0 ≤ L) (h' : L < n) : 0 < rowA α β n L := by
  unfold rowA; exact mul_pos (mul_pos hn (by linarith)) (by positivity)

lemma rowA_nonneg (hα : 0 < α) (hβ : 0 ≤ β) (hn : 0 < n) {L : ℝ} (h : 0 ≤ L) (h' : L ≤ n) : 0 ≤ rowA α β n L := by
  unfold rowA; exact mul_nonneg (mul_nonneg hn.le (by linarith)) (by positivity)

end

theorem first_row (hS : S = 3 ∨ S = 4) {g ε α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hn : 1 ≤ nL a₂ a₃)
    (cA : ∀ B, ColA S a₂ a₃ a₄ a₅ B → 1 ≤ (B : ℝ) / 2)
    (hV : ∀ B : ℤ, ColA S a₂ a₃ a₄ a₅ B → g ^ 2 ≤ 8 * (S / 2 : ℝ) * ((1 - ε * ((S - 1 : ℝ) / (S / 2))) *
      (rowA α β (nL a₂ a₃) (B / 2) * rowP0 S a₂ a₃ (B / 2 - 1) /
          (rowQ0 S a₄ a₅ (B / 2 - 1) + rowA α β (nL a₂ a₃) (B / 2)) - rowA α β (nL a₂ a₃) (B / 2 + 1)) -
        ε * tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2))) :
    FirstChain S a₂ a₃ a₄ a₅ g ε := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  have hn0 : 0 < nL a₂ a₃ := by linarith
  refine ⟨fun c => rowA α β (nL a₂ a₃) c * rowP0 S a₂ a₃ (c - 1) / (rowQ0 S a₄ a₅ (c - 1) + rowA α β (nL a₂ a₃) c),
    fun b => rowA α β (nL a₂ a₃) (b + 1), ?_, ?_, hV⟩
  · intro B hB
    left
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    have b6 := cA _ hB
    push_cast at b1 b2 b3 b4 b5 b6
    have hw := rowA_pos hα hβ hn0 (L := (B : ℝ) / 2 + 1) (by linarith) (by linarith)
    have hQ : 0 ≤ rowQ0 S a₄ a₅ (B / 2) := by
      unfold rowQ0
      rw [nSq_eq]
      refine mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    refine ⟨?_, by linarith, le_of_eq ?_⟩
    · have : (0 : ℝ) ≤ B := by linarith
      exact_mod_cast this
    · simp only [add_sub_cancel_right]
      exact div_mul_cancel₀ _ (by linarith)
  · intro B hB _
    obtain ⟨b1, b2, b3, b4, b5⟩ := colA_facts hS hB
    refine add_nonneg ?_ (rowA_nonneg hα hβ hn0 (by linarith) b3)
    unfold rowQ0
    rw [nSq_eq]
    refine mul_nonneg (tE0_nonneg hs1 (by linarith)) (tP_nonneg (b4.trans ?_) (by linarith) (by linarith))
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

theorem second_row (hS : S = 3 ∨ S = 4) {g ε α β : ℝ} (hα : 0 < α) (hβ : 0 ≤ β) (hn : 1 ≤ nL a₂ a₃)
    (cX : ∀ B, ColX S a₂ a₃ a₄ a₅ B → 2 ≤ (B : ℝ) / 2)
    (hV : ∀ B : ℤ, ColX S a₂ a₃ a₄ a₅ B → g ^ 2 * (1 + ε) ≤ 24 * (S / 2 - 1 : ℝ) * (ε *
      (rowA α β (nL a₂ a₃) (B / 2) * rowP1 S a₂ a₃ (B / 2 - 1) /
          (rowQ1 S a₄ a₅ (B / 2 - 1) + rowA α β (nL a₂ a₃) (B / 2)) - rowA α β (nL a₂ a₃) (B / 2 + 1)))) :
    SecondChain S a₂ a₃ a₄ a₅ g ε := by
  obtain ⟨hs1, hs2⟩ := half_ge hS
  have hn0 : 0 < nL a₂ a₃ := by linarith
  refine ⟨fun c => rowA α β (nL a₂ a₃) c * rowP1 S a₂ a₃ (c - 1) / (rowQ1 S a₄ a₅ (c - 1) + rowA α β (nL a₂ a₃) c),
    fun b => rowA α β (nL a₂ a₃) (b + 1), ?_, ?_, hV⟩
  · intro B hB
    left
    intro x hx0 hx3 hx2
    obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
    have b6 := cX _ hB
    push_cast at b1 b2 b3 b4 b5 b6
    have hw := rowA_pos hα hβ hn0 (L := (B : ℝ) / 2 + 1) (by linarith) (by linarith)
    have hQ : 0 ≤ rowQ1 S a₄ a₅ (B / 2) := by
      unfold rowQ1
      rw [nSq_eq]
      refine mul_nonneg (tE1_nonneg (by linarith)) (tP_nonneg (b4.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    have hP : 0 ≤ rowP1 S a₂ a₃ (B / 2) := by
      unfold rowP1
      rw [nSq_eq]
      refine mul_nonneg (tR1_nonneg hs1 (by linarith)) (tP_nonneg (b2.trans (le_of_eq (by ring))) (by linarith) (by linarith))
    have hxQ : x ≤ rowQ1 S a₄ a₅ (B / 2) := by
      rcases le_or_gt 3 B with h | h
      · exact (hx3 h).le
      · rw [hx2 (by omega)]; exact hQ
    refine ⟨by linarith, ?_⟩
    simp only [add_sub_cancel_right]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw.le hP)
  · intro B hB _
    obtain ⟨b1, b2, b3, b4, b5⟩ := colX_facts hS hB
    refine add_nonneg ?_ (rowA_nonneg hα hβ hn0 (by linarith) b3)
    unfold rowQ1
    rw [nSq_eq]
    refine mul_nonneg (tE1_nonneg (by linarith)) (tP_nonneg (b4.trans ?_) (by linarith) (by linarith))
    exact pow_le_pow_left₀ (by linarith) (by linarith) 2

end VolumeGap
