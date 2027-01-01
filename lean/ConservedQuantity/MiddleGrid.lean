/-
"The Other Conserved Quantity" (`conserved.tex`), Lemma "The quartic operator in the middle": the action of the matrix of `Q` on a function on the sites of the grid, as a sum of
five terms (`links_sum`).
-/
import ConservedQuantity.MiddleLink

namespace ConservedQuantity.Middle

open VolumeGap Finset

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- The value of a function on the grid, zero outside. -/
noncomputable def ext (S a₂ a₃ a₄ a₅ : ℕ) (F : ℤ × ℤ → ℂ) (r : ℤ × ℤ) : ℂ := if r ∈ gridSite S a₂ a₃ a₄ a₅ then F r else 0

theorem sum_single (F : ℤ × ℤ → ℂ) (r : ℤ × ℤ) (x : ℂ) :
    ∑ q : gridSite S a₂ a₃ a₄ a₅, (if (q : ℤ × ℤ) = r then x else 0) * F q = x * ext S a₂ a₃ a₄ a₅ F r := by
  unfold ext
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨r, h⟩]
    · simp
    · intro q _ hq
      rw [ite_eq_right (fun h1 => hq (Subtype.ext h1)), zero_mul]
    · simp
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun q _ => ?_
    rw [ite_eq_right (fun h1 : (q : ℤ × ℤ) = r => h (h1 ▸ q.2)), zero_mul]

/-- The diagonal of `Q`. -/
noncomputable def diagQ (a₂ a₃ a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  1 / 4 * ((p.1 / 2 : ℝ) * (p.1 / 2 + 1) - (casR a₂ + casR a₃)) * ((p.2 / 2 : ℝ) * (p.2 / 2 + 1) - (casR a₄ + casR a₅))

theorem links_sum (F : ℤ × ℤ → ℂ) (p : gridSite S a₂ a₃ a₄ a₅) :
    ∑ q : gridSite S a₂ a₃ a₄ a₅, (linksQ S a₂ a₃ a₄ a₅ p q : ℂ) * F q =
      diagQ a₂ a₃ a₄ a₅ p * F p + linkSame S a₂ a₃ a₄ a₅ p * ext S a₂ a₃ a₄ a₅ F (p.1.1 - 2, p.1.2 - 2) +
        linkSame S a₂ a₃ a₄ a₅ (p.1.1 + 2, p.1.2 + 2) * ext S a₂ a₃ a₄ a₅ F (p.1.1 + 2, p.1.2 + 2) +
          linkOpp S a₂ a₃ a₄ a₅ p * ext S a₂ a₃ a₄ a₅ F (p.1.1 - 2, p.1.2 + 2) +
            linkOpp S a₂ a₃ a₄ a₅ (p.1.1 + 2, p.1.2 - 2) * ext S a₂ a₃ a₄ a₅ F (p.1.1 + 2, p.1.2 - 2) := by
  have h0 : ext S a₂ a₃ a₄ a₅ F p = F p := ite_eq_left p.2
  conv_rhs => rw [← h0]
  rw [← sum_single, ← sum_single, ← sum_single, ← sum_single, ← sum_single, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]
  congr 1
  obtain ⟨⟨x, y⟩, hp⟩ := p
  obtain ⟨⟨x', y'⟩, hq⟩ := q
  unfold linksQ diagQ
  simp only [Subtype.mk.injEq, Prod.mk.injEq]
  by_cases h1 : x = x' ∧ y = y'
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [and_self, ite_true]
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  by_cases h2 : x' = x - 2 ∧ y' = y - 2
  · obtain ⟨rfl, rfl⟩ := h2
    rw [ite_eq_right h1, ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  by_cases h3 : x' = x + 2 ∧ y' = y + 2
  · obtain ⟨rfl, rfl⟩ := h3
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  by_cases h4 : x' = x - 2 ∧ y' = y + 2
  · obtain ⟨rfl, rfl⟩ := h4
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (by omega)]; ring
  by_cases h5 : x' = x + 2 ∧ y' = y - 2
  · obtain ⟨rfl, rfl⟩ := h5
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h4, ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨rfl, rfl⟩]; ring
  rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right h4, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, ite_eq_right h5]; simp

end ConservedQuantity.Middle
