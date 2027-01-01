/-
"What the Three Pairings Measure" (`digammas.tex`): the limiting probabilities of the levels.
-/
import PairingMeasurements.BoxTotal

namespace PairingMeasurements

open MeasureTheory

/-- The limiting probability of the level `s` in the box, `2 |∫₀¹ sin (π (s + 1) t) e^{iθt} dt|²`. -/
noncomputable def boxProb (θ : ℝ) (s : ℕ) : ℝ := 2 * ‖∫ t in (0 : ℝ)..1, (Real.sin (Real.pi * (s + 1) * t) : ℂ) * Complex.exp (Complex.I * θ * t)‖ ^ 2

end PairingMeasurements
