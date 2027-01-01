/-
The left end, part 3: Hilbert space facts. `Z` is a closed subspace of `E` with the projection `P`, and `A : E → Y` is bounded. If
`c ‖y‖ ≤ ‖P A* y‖` for all `y`, each `y` is `A z` for some `z ∈ Z` with `c ‖z‖ ≤ ‖y‖`.
-/
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

namespace PrescribedMean.LeftAbs

open ContinuousLinearMap Filter Topology

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [CompleteSpace Y]

theorem solve {A : E →L[ℝ] Y} {c : ℝ} (hc : 0 < c) (h : ∀ y, c * ‖y‖ ≤ ‖adjoint A y‖) (y : Y) : ∃ x, A x = y ∧ c * ‖x‖ ≤ ‖y‖ := by
  set B : Y →L[ℝ] Y := A ∘L adjoint A with hB
  have h1 : ∀ u, inner ℝ (B u) u = ‖adjoint A u‖ ^ 2 := fun u => by
    rw [hB, comp_apply, ← adjoint_inner_right, real_inner_self_eq_norm_sq]
  have h2 : ∀ u, c ^ 2 * ‖u‖ ≤ ‖B u‖ := fun u => by
    rcases (norm_nonneg u).eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact norm_nonneg _
    have h3 := (h1 u).symm.le.trans (real_inner_le_norm _ _)
    have h4 := pow_le_pow_left₀ (by positivity) (h u) 2
    nlinarith
  have h5 : B.ker = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro u hu
    have h6 := h2 u
    rw [show B u = 0 from hu, norm_zero] at h6
    exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right h6 (by positivity)) (norm_nonneg _))
  have h7 : IsClosed (B.range : Set Y) := by
    have : AntilipschitzWith (Real.toNNReal ((c ^ 2)⁻¹)) B := by
      refine ContinuousLinearMap.antilipschitz_of_bound _ fun u => ?_
      rw [Real.coe_toNNReal _ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity), mul_comm]
      exact h2 u
    exact this.isClosed_range B.uniformContinuous
  have h8 : B.range = ⊤ := by
    have : B.rangeᗮ = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro u hu
      have h9 := (Submodule.mem_orthogonal _ _).1 hu (B u) ⟨u, rfl⟩
      rw [h1] at h9
      have := h u
      rw [pow_eq_zero_iff two_ne_zero |>.1 h9] at this
      exact norm_eq_zero.1 (le_antisymm (nonpos_of_mul_nonpos_right this hc) (norm_nonneg _))
    have h10 := Submodule.topologicalClosure_eq_top_iff.2 this
    rwa [IsClosed.submodule_topologicalClosure_eq h7] at h10
  obtain ⟨u, hu⟩ : ∃ u, B u = y := by
    have : y ∈ B.range := h8 ▸ Submodule.mem_top
    exact this
  refine ⟨adjoint A u, hu, ?_⟩
  have h3 := (h1 u).symm.le.trans (real_inner_le_norm _ _)
  rw [hu] at h3
  rcases (norm_nonneg (adjoint A u)).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]; exact norm_nonneg _
  have h4 := h u
  have h6 : c * ‖adjoint A u‖ * ‖adjoint A u‖ ≤ ‖y‖ * ‖adjoint A u‖ := by nlinarith [norm_nonneg y]
  exact le_of_mul_le_mul_right h6 h0

/-- The same for the restriction of `A` to a closed subspace `Z`. -/
theorem solve_sub {A : E →L[ℝ] Y} (Z : Submodule ℝ E) [Z.HasOrthogonalProjection] [CompleteSpace Z] {c : ℝ} (hc : 0 < c)
    (h : ∀ y, c * ‖y‖ ≤ ‖Z.starProjection (adjoint A y)‖) (y : Y) : ∃ x ∈ Z, A x = y ∧ c * ‖x‖ ≤ ‖y‖ := by
  have h1 : ∀ y, adjoint (A ∘L Z.subtypeL) y = Z.orthogonalProjection (adjoint A y) := fun y => by
    rw [adjoint_comp, comp_apply, Submodule.adjoint_subtypeL]
  obtain ⟨x, hx, hx'⟩ := solve (A := A ∘L Z.subtypeL) hc (fun y => by rw [h1]; exact h y) y
  exact ⟨x, x.2, hx, hx'⟩

/-- A subspace is stable under strong limits of bounded sequences: if `x_k ∈ R` is bounded and `⟪x_k, y⟫ → ⟪x, y⟫` for all `y`, then `x ∈ R`. -/
theorem mem_of_weak {R : Submodule ℝ E} (hR : IsClosed (R : Set E)) {x : ℕ → E} {y : E} (hx : ∀ k, x k ∈ R)
    (h : ∀ z, Tendsto (fun k => inner ℝ (x k) z) atTop (𝓝 (inner ℝ y z))) : y ∈ R := by
  have : CompleteSpace R := hR.completeSpace_coe
  rw [← Submodule.orthogonal_orthogonal R, Submodule.mem_orthogonal]
  intro z hz
  rw [real_inner_comm]
  refine tendsto_nhds_unique (h z) ?_
  simp only [(Submodule.mem_orthogonal R z).1 hz _ (hx _)]
  exact tendsto_const_nhds

end PrescribedMean.LeftAbs
