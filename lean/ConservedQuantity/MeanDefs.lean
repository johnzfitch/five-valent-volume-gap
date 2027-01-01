/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved`, `conserved.tex`), Corollary 6.1: the definition of the limits `U(l)²`.
-/
import PairingMeasurements.Defs

namespace ConservedQuantity

open Matrix VolumeGap Set Filter Topology PairingMeasurements ThreePairings

open Classical in
/-- FROZEN. `2 log M` times the probability of `l₂₃ = l`. -/
noncomputable def pairShare (S b l : ℕ) (ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))) : ℝ :=
  2 * bigL 0 b * ‖act (pairFun (spins S 0 b) 1 2 fun x => if x = l then 1 else 0) ψ‖ ^ 2

end ConservedQuantity
