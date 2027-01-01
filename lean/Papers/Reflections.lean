/-
"Two Reflections at Fixed Common Spin" (`uniform_gap/growth/patterns/every-common-spin/reflections.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import TwoReflections.Main

namespace Papers.Reflections

section

open TwoReflections
open HalfStrip PhaseRule Set Filter Topology

/-- **Theorem 1.1** (One phase for a fixed common spin): `q_i / (2M)` is the predicted level up to `O(M^{-η})`. -/
theorem theorem_1_1_fixed_spin_rule {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      |level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1)) -
          predictedLevel S m dn lam ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) i| ≤ C * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) ^ (-η) :=
  TwoReflections.fixed_spin_rule hS hn hpar hmn i

/-- **Theorem 1.1**: For large `M` the prediction of a record exists and is unique. -/
theorem theorem_1_1_prediction_unique {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    {q : ℕ × ℕ} (hq : IsFixedRecord S q) :
    ∀ᶠ M in atTop, ∃! y, IsPrediction S m dn lam M q y :=
  TwoReflections.prediction_unique hS hn hpar hmn hq

end

end Papers.Reflections
