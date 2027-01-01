/-
"Two Reflections at Fixed Common Spin" (`uniform_gap/growth/patterns/every-common-spin/reflections.tex`), Theorem 1.1: the phase rule at a fixed common spin
`J = S / 2`, while the four outer spins grow with fixed differences. The definitions are in `Defs.lean`.
-/
import TwoReflections.Defs
import TwoReflections.Prediction
import TwoReflections.CountMain

namespace TwoReflections

open HalfStrip PhaseRule Set Filter Topology

/-! ### FROZEN statements

For integral common spin the pairs are named so that `m ≤ n`. -/

/-- For large `M` the prediction of a record exists and is unique. -/
theorem prediction_unique {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    {q : ℕ × ℕ} (hq : IsFixedRecord S q) : ∀ᶠ M in atTop, ∃! y, IsPrediction S m dn lam M q y := by
  have _ := hS; have _ := hn; have _ := hpar; have _ := hmn; have _ := hq
  filter_upwards [Prediction.unique_root (triple m dn lam) (q.1 / 2) (J := S / 2) (by positivity) (Rule.target_pos (m := m) (dn := dn) (lam := lam) q)]
    with M hM
  obtain ⟨p, ⟨hp, h1⟩, hu⟩ := hM
  exact ⟨q.1 * p, ⟨p, hp, rfl, h1⟩, fun y ⟨p', hp', hy, h2⟩ => by rw [hy, hu p' ⟨hp', h2⟩]⟩

/-- **Theorem 1.1**: `q_i / (2M)` is the predicted level up to `O(M^{-η})`. -/
theorem fixed_spin_rule {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      |level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1)) -
          predictedLevel S m dn lam ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) i| ≤ C * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) ^ (-η) :=
  Count.fixed_spin_rule hS hn hpar hmn i

end TwoReflections
