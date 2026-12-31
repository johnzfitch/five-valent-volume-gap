/-
"A Uniform Volume Gap at Equal Weights", Section 6: Lemma 6.1 (an upper bound on the negative part) and Lemma 6.2
(a correction at the corner).
-/
import UniformGap.Diagonal
import UniformGap.Scales
import UniformGap.CornerCases

namespace UniformGap

open VolumeGap Finset

variable (c : Spins)

/-! ### FROZEN statements -/

variable {c}

/-- `1 ≤ χ ≤ 2 B^{1/4}`. -/
theorem chi_bounds (hc : c.Pairing) : 1 ≤ c.chi ∧ c.chi ≤ 2 * c.B ^ (1 / 4 : ℝ) :=
  chi_bounds_aux hc

/-- **Lemma 6.1.** -/
theorem near_cost (hc : c.Pairing) {i : ℤ × ℤ} (hi : i ∈ c.low)
    (hx : c.A / 2 ≤ ex i ∨ c.A / 8 ≤ ex i ∧ c.Q ≤ c.A + c.h) :
    c.N₀ i ≤ 5 * 10 ^ 4 * (1 + c.del i ^ 2 + c.U i * (c.del i + 1) +
      min (c.U i) (c.del i + 1) * c.V i) :=
  near_cost_aux hc hi hx

/-- **Lemma 6.2.** -/
theorem corner (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {α β : ℝ → ℝ} {b : ℤ × ℤ → ℝ} (hyp : c.CornerHyp α β b) : c.LowerTest (5 * 10 ^ 22) := by
  rcases lt_or_ge (2 * c.B) (min c.A c.Q) with hD | hD
  · exact corner_large hc hh hQ hyp hD
  rcases lt_or_ge c.h (c.A - √c.B / 128) with h1 | h1
  · exact corner_small_h hc hh hQ hyp hD h1
  · exact corner_near hc hh hQ hyp hD h1

end UniformGap
