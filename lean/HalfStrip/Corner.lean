/-
The corners of the strip where both adjacent sides have zero traces: Lemma 3.1 of "Four Outer Spins at Fixed Differences" (`patterns.tex`) for
all integers `m`. Notes on the proof are in `CORNER.md`.
-/
import HalfStrip.BoundStates
import HalfStrip.LocalCut
import HalfStrip.LocalHardy
import HalfStrip.CornerMain

namespace HalfStrip

open MeasureTheory Set

/-! ### FROZEN statement -/

/-- **Lemma 3.1**, the corner `(0, 0)`: a pair of the domain is the sum of a graph limit of test functions with support in a given neighbourhood of
the corner and of a pair of the domain that vanishes near the corner. -/
theorem corner_closed (m : ℕ) {n lam c : ℝ} {closed : Prop} {q : H × H} (hq : InDomain m n lam c closed q) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m n lam c closed ∧ InDomain m n lam c closed q₂ ∧
      (∀ᵐ p ∂volume.restrict strip, ρ ≤ dist p (0, 0) → q₁.1 p = 0) ∧
      ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q₂.1 p = 0 :=
  Corner.corner_split m hq hρ

end HalfStrip
