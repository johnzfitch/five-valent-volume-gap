/-
"The Volume Gap at Five-Valent Vertices", Theorem 6.1 (a): the slice `j₁ = 1/2` for every order of the legs,
from the theorem of "The Sharp Five-Valent Gap at Common Spin One Half".
-/
import VolumeGap.HeronStark
import VolumeGap.Permute
import SharpHalfGap.Sharp

namespace VolumeGap

/-- The gap of the slice `j₁ = 1/2` with the smallest and the largest spin in the first pair. -/
lemma spin_half_gap_sorted {a b c M : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcM : c ≤ M) :
    GapAtLeast (gridMatrix 2 2 1 a M b c) 4.5579607 := by
  by_cases hne : gridMatrix 2 2 1 a M b c = 0
  · exact gapAtLeast_of_eq_zero (fun i j => by rw [hne]; rfl) _
  have hpar : (1 + a + M + b + c) % 2 = 0 := by
    by_contra hp
    apply hne
    ext p q
    have := mem_gridSite.1 p.2
    omega
  intro μ hμ h
  have h4 := (SharpHalfGap.sharp_gap_all ha hab hbc hcM hpar hne).1
  rw [← SharpHalfGap.sharpQ_two] at h4
  refine (SharpHalfGap.sharpQ_two_bounds.1.le.trans h4).trans ?_
  exact csInf_le ⟨0, by rintro _ ⟨ν, -, -, rfl⟩; exact abs_nonneg ν⟩ ⟨μ, hμ, h, rfl⟩

/-- The gap of the slice `j₁ = 1/2`, for positive outer spins in any order. -/
theorem spin_half_gap {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    GapAtLeast (gridMatrix 2 2 1 (a 0) (a 1) (a 2) (a 3)) 4.5579607 := by
  have hm : Monotone (a ∘ Tuple.sort a) := Tuple.monotone_sort a
  obtain ⟨π, h0, h1, h2, h3⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = 0 ∧ π 1 = 3 ∧ π 2 = 1 ∧ π 3 = 2 := by
    decide +kernel
  refine (gap_perm 1 a (π.trans (Tuple.sort a)) _).1 (spin_half_gap_sorted (ha _) ?_ ?_ ?_) <;>
    simp only [Equiv.trans_apply, h0, h1, h2, h3] <;> exact hm (by decide)

end VolumeGap
