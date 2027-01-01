/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved`, `conserved.tex`), Theorem 1.3: on a fixed low level of `8T` at large spins the
operator `Q` shows `r² - p²` and `T` shows `2rp`. The definitions are in `ReadDefs.lean`.
-/
import ConservedQuantity.ReadMain

namespace ConservedQuantity

open Matrix VolumeGap Set Filter Topology

/-! ### FROZEN statements -/

/-- **Theorem 1.3**: a unit eigenvector at a fixed positive level of `8T` with the record `(r, j)`, or at its negative, is an eigenvector of `Q` as well, and
`𝒬 + i𝒯` has the value `(r ± ip)² + O(M^{-1/4} (log M)⁴)`. -/
theorem reading {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : ThreePairings.IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ}
    (hr : ThreePairings.IsRecordOf S d m dn lam i r) : ∃ C : ℝ, ∀ᶠ b in atTop, ∃ p, IsFrequency S m dn lam (ThreePairings.bigM d b) r p ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, ThreePairings.IsUnitEigen (ThreePairings.spins S d b) (s * ThreePairings.q S d b i) ψ →
        ∃ x y : ℝ, toEuclideanLin (calQ (ThreePairings.spins S d b)) ψ = (x : ℂ) • ψ ∧ toEuclideanLin (calT (ThreePairings.spins S d b)) ψ = (y : ℂ) • ψ ∧
          ‖(x + Complex.I * y) - ((r.1 / 2 : ℝ) + Complex.I * (s * p : ℝ)) ^ 2‖ ≤
            C * ThreePairings.bigM d b ^ (-(1 / 4) : ℝ) * Real.log (ThreePairings.bigM d b) ^ 4 :=
  Read.reading_of_cluster hp hr

end ConservedQuantity
