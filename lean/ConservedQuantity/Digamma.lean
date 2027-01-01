/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved`, `conserved.tex`), Theorem 1.4: for four equal outer spins the digamma sum has the value
`2 log M + 2 Re ψ((1 + r + ip) / 2)` on a fixed low level of `8T`. The definitions are in `ReadDefs.lean`.
-/
import ConservedQuantity.DigamMain

namespace ConservedQuantity

open Matrix VolumeGap Set Filter Topology

/-! ### FROZEN statement -/

/-- **Theorem 1.4**: for four equal outer spins `b / 2` the same vectors are eigenvectors of the digamma sum (7), with the value
`2 log M + 2 Re ψ((1 + r + ip) / 2) + O(M^{-η})`, `M = b + 1`. -/
theorem digamma_value {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : ThreePairings.IsRecordOf S 0 0 0 0 i r) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ b : ℕ in atTop, ∃ p, IsFrequency S 0 0 0 (b + 1) r p ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, ThreePairings.IsUnitEigen (ThreePairings.spins S 0 b) (s * ThreePairings.q S 0 b i) ψ →
        ∃ e : ℝ, toEuclideanLin (digammaSum (ThreePairings.spins S 0 b)) ψ = (e : ℂ) • ψ ∧
          |e - (2 * Real.log (b + 1) + 2 * (logDeriv Complex.Gamma ((1 + (r.1 / 2 : ℝ) + Complex.I * p) / 2)).re)| ≤ C * ((b : ℝ) + 1) ^ (-η) :=
  Digam.digamma_value hS hS2 hr

/-- The hypotheses of Theorem 1.4 are a case of `IsPatternOf`: four equal spins have the pattern `(0, 0, 0)`. -/
theorem equal_pattern {S : ℕ} (hS : 0 < S) (hS2 : Even S) : ThreePairings.IsPatternOf S 0 0 0 0 := by
  refine ⟨hS, by simpa using hS2, ?_, by simp, 1, ?_⟩
  · obtain ⟨k, hk⟩ := hS2; omega
  · simp [HalfStrip.HasPattern]

end ConservedQuantity
