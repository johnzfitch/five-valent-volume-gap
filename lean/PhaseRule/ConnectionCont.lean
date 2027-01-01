/-
Tools for `connection`: the quotient (coefficient) / (mean) is a continuous function of the parameters, and close to its unperturbed value.
-/
import PhaseRule.ConnectionStable
import PhaseRule.ConnectionSmall

namespace PhaseRule.Connection

open Complex Filter Topology Set

theorem continuous_mu : Continuous mu := by unfold mu; fun_prop

/-- Continuity of the quotient along a family of parameters. -/
theorem quot_continuousOn {q : ℝ → ℂ → ℂ → ℂ} {Coef : (ℂ → ℂ) → ℂ → Prop} {Z Λ s C : ℝ} (hS : SideBound q Coef Z Λ s C)
    (hun : ∀ f β β', Coef f β → Coef f β' → β = β') {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {J : Set ℝ} {E z β : ℝ → ℂ} {f g : ℝ → ℂ → ℂ}
    (hEc : ContinuousOn E J) (hzc : ContinuousOn z J) (hE : ∀ p ∈ J, ‖E p‖ ≤ Λ) (hz : ∀ p ∈ J, ‖z p‖ ≤ Z) (hf : ∀ p ∈ J, Sol (q ρ (E p)) (f p))
    (hg : ∀ p ∈ J, Sol (q ρ (E p)) (g p)) (hμ : ∀ p ∈ J, HasMultiplier (mu (z p)) (f p)) (hν : ∀ p ∈ J, HasMultiplier (mu (-z p)) (g p))
    (hne : ∀ p ∈ J, mu (z p) ≠ mu (-z p)) (hf0 : ∀ p ∈ J, (f p s, deriv (f p) s) ≠ 0) (hg0 : ∀ p ∈ J, (g p s, deriv (g p) s) ≠ 0)
    (hβ : ∀ p ∈ J, Coef (f p) (β p)) (hm : ∀ p ∈ J, mean (z p) (f p) s ≠ 0) : ContinuousOn (fun p => β p / mean (z p) (f p) s) J := by
  intro p₀ hp₀
  have key : ∀ p, ∃ a : ℂ, p ∈ J → ‖a * β p - β p₀‖ ≤ C * err ρ ρ (E p) (E p₀) (z p) (z p₀) (f p₀) s ∧
      ‖a * mean (z p) (f p) s - mean (z p₀) (f p₀) s‖ ≤ C * err ρ ρ (E p) (E p₀) (z p) (z p₀) (f p₀) s := by
    intro p
    by_cases hp : p ∈ J
    · obtain ⟨a, b, b₀, k1, k2, k3, k4⟩ := hS ρ ρ (E p) (E p₀) (z p) (z p₀) (f p) (g p) (f p₀) h0 h1 h0 h1 (hE p hp) (hE p₀ hp₀) (hz p hp) (hz p₀ hp₀) (hf p hp) (hg p hp)
        (hf p₀ hp₀) (hμ p hp) (hν p hp) (hμ p₀ hp₀) (hne p hp) (hf0 p hp) (hg0 p hp)
      rw [hun _ _ _ k1 (hβ p hp), hun _ _ _ k2 (hβ p₀ hp₀)] at k3
      exact ⟨a, fun _ => ⟨k3, k4⟩⟩
    · exact ⟨0, fun h => absurd h hp⟩
  choose a ha using key
  have herr : Tendsto (fun p => C * err ρ ρ (E p) (E p₀) (z p) (z p₀) (f p₀) s) (𝓝[J] p₀) (𝓝 0) := by
    have hmu : ContinuousWithinAt (fun p => ‖mu (z p) - mu (-z p)‖) J p₀ :=
      ((continuous_mu.continuousAt.comp_continuousWithinAt (hzc p₀ hp₀)).sub (continuous_mu.continuousAt.comp_continuousWithinAt (hzc p₀ hp₀).neg)).norm
    have h2 : ContinuousWithinAt (fun p => C * err ρ ρ (E p) (E p₀) (z p) (z p₀) (f p₀) s) J p₀ := by
      unfold err
      refine continuousWithinAt_const.mul (((ContinuousWithinAt.add (continuousWithinAt_const.add ((hEc p₀ hp₀).sub continuousWithinAt_const).norm)
        ((hzc p₀ hp₀).sub continuousWithinAt_const).norm).mul continuousWithinAt_const).div hmu ?_)
      exact norm_ne_zero_iff.2 (sub_ne_zero.2 (hne p₀ hp₀))
    have h3 := h2.tendsto
    simpa [err] using h3
  have l1 : Tendsto (fun p => a p * β p) (𝓝[J] p₀) (𝓝 (β p₀)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
    filter_upwards [self_mem_nhdsWithin] with p hp using (ha p hp).1
  have l2 : Tendsto (fun p => a p * mean (z p) (f p) s) (𝓝[J] p₀) (𝓝 (mean (z p₀) (f p₀) s)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ herr
    filter_upwards [self_mem_nhdsWithin] with p hp using (ha p hp).2
  refine (l1.div l2 (hm p₀ hp₀)).congr' ?_
  filter_upwards [l2.eventually_ne (hm p₀ hp₀)] with p hp
  exact mul_div_mul_left _ _ (left_ne_zero_of_mul hp)

/-- The relative error of the quotient. -/
theorem quot_close {a β β₀ M : ℂ} {θ A : ℝ} (h1 : ‖a * β - β₀‖ ≤ θ) (h2 : ‖a * M - 1‖ ≤ θ) (hβ₀ : β₀ ≠ 0) (hA : ‖β₀⁻¹‖ ≤ A) (hθ : θ ≤ 1 / 2) :
    M ≠ 0 ∧ ‖β / M / β₀ - 1‖ ≤ 2 * (θ * (A + 1)) := by
  have hθ0 : 0 ≤ θ := (norm_nonneg _).trans h1
  have h3 : 1 / 2 ≤ ‖a * M‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - a * M)
    rw [norm_one, norm_sub_rev 1, sub_sub_cancel] at this
    linarith
  have h4 : a * M ≠ 0 := fun h => by rw [h, norm_zero] at h3; linarith
  have ha := left_ne_zero_of_mul h4
  have hM := right_ne_zero_of_mul h4
  refine ⟨hM, ?_⟩
  have e : β / M / β₀ - 1 = ((a * β - β₀) * β₀⁻¹ - (a * M - 1)) / (a * M) := by field_simp; ring
  rw [e, norm_div, div_le_iff₀ (by linarith)]
  have h5 : ‖(a * β - β₀) * β₀⁻¹ - (a * M - 1)‖ ≤ θ * A + θ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ h2)
    rw [norm_mul]; gcongr
  have hA0 : 0 ≤ A := (norm_nonneg _).trans hA
  nlinarith [mul_nonneg hθ0 hA0]

theorem prod_close {x y : ℂ} {t : ℝ} (ht : t ≤ 1) (hx : ‖x - 1‖ ≤ t) (hy : ‖y - 1‖ ≤ t) : ‖x * y - 1‖ ≤ 3 * t := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hx
  rw [show x * y - 1 = (x - 1) * (y - 1) + (x - 1) + (y - 1) by ring]
  refine (norm_add₃_le).trans ?_
  rw [norm_mul]
  have : ‖x - 1‖ * ‖y - 1‖ ≤ t * t := by gcongr
  nlinarith

theorem div_close {x y : ℂ} {t : ℝ} (ht : t ≤ 1 / 2) (hx : ‖x - 1‖ ≤ t) (hy : ‖y - 1‖ ≤ t) : ‖x / y - 1‖ ≤ 4 * t := by
  have ht0 : 0 ≤ t := (norm_nonneg _).trans hx
  have h3 : 1 / 2 ≤ ‖y‖ := by
    have := norm_sub_norm_le (1 : ℂ) (1 - y)
    rw [norm_one, norm_sub_rev 1, sub_sub_cancel] at this
    linarith
  have h4 : y ≠ 0 := fun h => by rw [h, norm_zero] at h3; linarith
  rw [show x / y - 1 = ((x - 1) - (y - 1)) / y by field_simp; ring, norm_div, div_le_iff₀ (by linarith)]
  refine (norm_sub_le _ _).trans ?_
  nlinarith

/-- The quotient of four factors near one. -/
theorem four_close {x₁ x₂ x₃ x₄ : ℂ} {t : ℝ} (ht : t ≤ 1 / 6) (h1 : ‖x₁ - 1‖ ≤ t) (h2 : ‖x₂ - 1‖ ≤ t) (h3 : ‖x₃ - 1‖ ≤ t) (h4 : ‖x₄ - 1‖ ≤ t) :
    ‖x₁ * x₂ / (x₃ * x₄) - 1‖ ≤ 12 * t := by
  have := div_close (t := 3 * t) (by linarith) (prod_close (by linarith) h1 h2) (prod_close (by linarith) h3 h4)
  linarith

end PhaseRule.Connection
