/-
The Fourier multipliers for the density at infinity with a free wall: they act on the weighted spaces, uniformly in the wall parameter. The
proofs are in `FreeTailMul*.lean`.
-/
import HalfStrip.FreeTailMul

namespace HalfStrip.FreeTail

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff

/-! ### FROZEN statements: multipliers on the weighted spaces -/

/-- Bounded Lipschitz symbols act on `L²(⟨U⟩ dU)`. -/
theorem lipschitz_multiplier : ∃ C : ℝ, ∀ (a : ℝ → ℂ) (M : NNReal), (∀ ξ, ‖a ξ‖ ≤ M) → LipschitzWith M a → ∀ g u : ℝ → ℝ, IsMul a g u →
    ∫⁻ U, ENNReal.ofReal (bra U * u U ^ 2) ≤ ENNReal.ofReal (C * M ^ 2) * ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) :=
  Mul.lipschitz_multiplier

/-- The symbols of the flattening operator and of its outer part are Lipschitz, uniformly in `w`. -/
theorem flat_lipschitz (c : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ M : NNReal, ∀ w ∈ Icc 0 c,
    (∀ ξ, ‖flat δ w ξ‖ ≤ M) ∧ LipschitzWith M (flat δ w) ∧ LipschitzWith M (outer w (flat δ w)) :=
  Mul.flat_lipschitz c hδ

/-- The logarithmic means are bounded on `L²(⟨U⟩ dU)`, uniformly in `L` and `w`, for functions that vanish for `U < 1`. -/
theorem mean_bound (c : ℝ) : ∃ C : ℝ, ∀ w ∈ Icc 0 c, ∀ L : ℝ, 1 ≤ L → ∀ g u : ℝ → ℝ, (∀ᵐ U, U < 1 → g U = 0) → IsMul (meanSym L w) g u →
    ∫⁻ U, ENNReal.ofReal (bra U * u U ^ 2) ≤ ENNReal.ofReal C * ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) :=
  Mul.mean_bound c

end HalfStrip.FreeTail
