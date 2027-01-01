/-
The lower bound of `form_limit`, part 10: a sequence of functions that is bounded and equicontinuous at each point up to an error that tends to
zero has a subsequence that converges at each point to a continuous function.
-/
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

namespace FreeEnd.Lower.Extract

open Filter Topology Set

theorem extract {X : Type*} [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X] [Nonempty X] {f : ℕ → X → ℝ}
    (hb : ∀ x, ∃ M : ℝ, ∀ᶠ k in atTop, |f k x| ≤ M)
    (he : ∀ x, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ᶠ k in atTop, ∀ y, dist y x < δ → |f k y - f k x| ≤ ε) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ g : X → ℝ, Continuous g ∧ ∀ x, Tendsto (fun k => f (ψ k) x) atTop (𝓝 (g x)) := by
  set d := TopologicalSpace.denseSeq X with hd
  choose M hM using fun n => hb (d n)
  have hM0 : ∀ n, 0 ≤ M n := fun n => by
    obtain ⟨k, hk⟩ := (hM n).exists
    exact (abs_nonneg _).trans hk
  set h : ℕ → ℕ → ℝ := fun k n => max (-M n) (min (f k (d n)) (M n)) with hh
  have hmem : ∀ k, h k ∈ univ.pi fun n => Icc (-M n) (M n) := fun k n _ =>
    ⟨le_max_left _ _, max_le (by linarith [hM0 n]) (min_le_right _ _)⟩
  obtain ⟨a, -, ψ, hψ, ha⟩ := (isCompact_univ_pi fun n => isCompact_Icc (a := -M n) (b := M n)).tendsto_subseq hmem
  have h1 : ∀ n, Tendsto (fun k => f (ψ k) (d n)) atTop (𝓝 (a n)) := fun n => by
    refine ((tendsto_pi_nhds.1 ha) n).congr' ?_
    filter_upwards [hψ.tendsto_atTop.eventually (hM n)] with k hk
    obtain ⟨h2, h3⟩ := abs_le.1 hk
    simp only [Function.comp, hh]
    rw [min_eq_left h3, max_eq_right h2]
  have h2 : ∀ x, ∃ y, Tendsto (fun k => f (ψ k) x) atTop (𝓝 y) := fun x => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨δ, hδ, h3⟩ := he x (ε / 5) (by positivity)
    obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x hδ
    rw [dist_comm] at hn
    have h4 := hψ.tendsto_atTop.eventually h3
    have h5 := (Metric.tendsto_atTop.1 (h1 n)) (ε / 5) (by positivity)
    obtain ⟨N₁, h5⟩ := h5
    obtain ⟨N₂, h4⟩ := eventually_atTop.1 h4
    refine ⟨max N₁ N₂, fun k hk => ?_⟩
    have a1 := h4 k ((le_max_right _ _).trans hk) _ hn
    have a2 := h4 (max N₁ N₂) (le_max_right _ _) _ hn
    have a3 := h5 k ((le_max_left _ _).trans hk)
    have a4 := h5 (max N₁ N₂) (le_max_left _ _)
    rw [Real.dist_eq] at a3 a4 ⊢
    rw [abs_le] at a1 a2
    rw [abs_lt] at a3 a4 ⊢
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  choose g hg using h2
  refine ⟨ψ, hψ, g, Metric.continuous_iff.2 fun x ε hε => ?_, hg⟩
  obtain ⟨δ, hδ, h3⟩ := he x (ε / 2) (by positivity)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  rw [Real.dist_eq]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto (Tendsto.abs (Tendsto.sub (hg y) (hg x))) ?_
  filter_upwards [hψ.tendsto_atTop.eventually h3] with k hk using hk y hy

end FreeEnd.Lower.Extract
