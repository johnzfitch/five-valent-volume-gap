/-
"A Uniform Volume Gap at Equal Weights", the consequence for a vertex: together with the closing theorem
of "The Volume Gap at Five-Valent Vertices" it decides which five-valent vertices in general position
have a uniform gap.
-/
import UniformGap.Main
import VolumeGap.VertexLaws

namespace UniformGap

open Matrix VolumeGap

/-! ### FROZEN statement -/

/-- For five tangents in general position the operator of the vertex has a gap that is uniform in the
spins if and only if no reduced sign is `±4`. -/
theorem vertex_gap_iff {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v) :
    (∃ g : ℝ, 0 < g ∧ ∀ (a : Fin 5 → ℕ) (μ : ℂ), (∀ i, 1 ≤ a i) →
        IsInvEigenvalue a (volumeQ a (tangentSign v)) μ → μ ≠ 0 → g ≤ ‖μ‖) ↔
      ¬∃ k, |reducedSign (signOfVectors v) k| = 4 := by
  constructor
  · rintro ⟨g, hg, h⟩ h4
    obtain ⟨a, ha, μ, hμ, h0, hlt⟩ := vertex_gap_closes hv h4 hg
    exact absurd (h a μ ha hμ h0) (not_le.2 hlt)
  · intro h4
    obtain ⟨π, α, β, hαβ, h42, hW⟩ := normal_form v hv
    refine ⟨1 / 10 ^ 12, by positivity, fun a μ ha hμ h0 => ?_⟩
    obtain ⟨W, h1, h2⟩ := hW a
    rw [isInvEigenvalue_of_intertwine W h1 h2] at hμ
    have ha' : ∀ i, 1 ≤ (a ∘ π) i := fun i => ha _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hαβ
    rcases hαβ with h | h | h | h
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain ⟨ψ, -, hψ, he⟩ := hμ
      refine absurd ?_ h0
      have : normalForm ((0 : ℤ) : ℝ) ((0 : ℤ) : ℝ) (a ∘ π) = 0 := by simp [normalForm]
      rw [this, map_zero, LinearMap.zero_apply] at he
      exact (smul_eq_zero.1 he.symm).resolve_right hψ
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      have h5 := one_product_operator ha' (μ := μ) (by simpa using hμ) h0
      refine le_trans ?_ h5
      have : (1 : ℝ) ≤ √3 := Real.one_le_sqrt.2 (by norm_num)
      norm_num
      linarith
    · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      refine GapAtLeast.normalForm (α := 2) (β := 2) ?_ (by simpa using hμ) h0
      exact uniform_gap_matrix (ha' 0) (ha' 1) (ha' 2) (ha' 3) (ha' 4)
    · exact absurd (h42.1 h) h4

end UniformGap
