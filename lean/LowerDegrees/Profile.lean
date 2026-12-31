/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 2: the hypotheses (5)-(8) on a scale and on the
transfer output, for a general even vertical weight, and the statements that connect them with the
theorems. This file is the interface between the parts of the proof.
-/
import LowerDegrees.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-! ### FROZEN definitions: the transfer for a general vertical weight `ν` -/

/-- `ν_s = ν ∏_{s < t ≤ C} (1 - y²/t²)` up to a constant, at the step `k`, `s = B + k`. -/
def restWeightV (ν : ℤ → ℚ) (b m k : ℕ) (y : ℤ) : ℚ :=
  ν y * ∏ j ∈ Ioc k m, (((b : ℚ) + 2 * j) ^ 2 - (y : ℚ) ^ 2)

/-- `β_j = M_{j+1}(s)/(s M_j(s))` for `ν_s`. -/
noncomputable def betaV (ν : ℤ → ℚ) (b m a k j : ℕ) : ℝ :=
  ratioOP (nodes a) (restWeightV ν b m k) j (b + 2 * k)

noncomputable def stepDV (ν : ℤ → ℚ) (b m a r k i : ℕ) : ℝ := √(stepA b k i * betaV ν b m a k (r + 1 - i))
noncomputable def stepEV (ν : ℤ → ℚ) (b m a r k i : ℕ) : ℝ :=
  √((1 - stepA b k i) * (1 - betaV ν b m a k (r + 1 - i)))

/-- The transfer of `SharpSlope/Defs.lean` with `ν` in place of the binomial weight. -/
noncomputable def transferV (ν : ℤ → ℚ) (b m a r : ℕ) : ℕ → ℕ → ℝ
  | 0 => fun i => if i = 0 then 1 else 0
  | k + 1 => fun i =>
      if i ≤ r then
        stepDV ν b m a r (k + 1) (i + 1) *
            stepZ (stepDV ν b m a r (k + 1)) (stepEV ν b m a r (k + 1)) (transferV ν b m a r k) i -
          if i + 1 ≤ r then stepEV ν b m a r (k + 1) (i + 1) *
            stepZ (stepDV ν b m a r (k + 1)) (stepEV ν b m a r (k + 1)) (transferV ν b m a r k) (i + 1)
          else 0
      else 0

/-- The vertical link `q_j` of multiplication by `2y/R`, `R = B + (m + 1)/2`. -/
noncomputable def linkV (ν : ℤ → ℚ) (b m a j : ℕ) : ℝ :=
  √((normOP (nodes a) ν j / normOP (nodes a) ν (j - 1) : ℚ) : ℝ) / (((b : ℝ) + m + 1) / 2)

/-- The hypotheses (5)-(8) with constants `K, c, ε`: the scale `N`, the links near the degree `r`, and the
transfer output `x r i` at the index `i` (the paper's `b_{i-1}` is `x r (i - 1)`). -/
structure Profile (ν : ℤ → ℚ) (b m a : ℕ) (N : ℕ → ℝ) (K c ε : ℝ) : Prop where
  one_le : ∀ r ≤ a, 1 ≤ K * N r
  sq_le : ∀ r ≤ a, N r ^ 2 ≤ K * b
  le_succ : ∀ r ≤ a, N r ≤ K * (r + 1)
  lipschitz : ∀ r ≤ a, ∀ r' ≤ a, |N r - N r'| ≤ K * |(r : ℝ) - r'|
  links : ∀ r ≤ a, ∀ j, 1 ≤ j → j ≤ a → |(j : ℝ) - r| ≤ c * N r → |1 - linkV ν b m a j| ≤ K / N r ^ 2
  near : ∀ r ≤ a, ∀ i ≤ r, ((i : ℝ) + 1) ≤ c * N r →
    |transferV ν b m a r m i - (m / √2) * ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ)| ≤
      K * ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ) * (((i : ℝ) + 1) / N r + 1 / ((i : ℝ) + 1))
  far : ∀ r ≤ a, ∀ i ≤ r, |transferV ν b m a r m i| ≤
      K * ((i : ℝ) + 1) ^ (-(3 / 2) : ℝ) * (1 + ((i : ℝ) + 1) / N r) ^ (-ε)
  represents : ∀ r ≤ a, ∀ y ∈ nodes a, orthoOP (nodes a) (fun s => rayW b m s * ν s) r y =
    ∑ i ∈ range (r + 1), √((b : ℝ) + 1) * transferV ν b m a r m i * orthoOP (nodes b) (rayW b m) i y *
      orthoOP (nodes a) ν (r - i) y

/-- The scale of the two endpoint measures: `N_r = 1/θ_r`,
`θ_j² = 1 - a²/R² + φ(κ_j)²/R²`, `φ(κ) = (κ² - nT)/(2κ)`, with `a = A + 1/2`, `n = D - A`, `T = D + A + 1` and
`κ_j = n + j` for `z₋`, `κ_j = T - j` for `z₊` (`top = true`). -/
noncomputable def endScale (b m a d : ℕ) (top : Bool) (j : ℕ) : ℝ :=
  let R : ℝ := ((b : ℝ) + m + 1) / 2
  let n : ℝ := ((d : ℝ) - a) / 2
  let T : ℝ := ((d : ℝ) + a) / 2 + 1
  let κ : ℝ := if top then T - j else n + j
  1 / √(1 - (((a : ℝ) + 1) / 2) ^ 2 / R ^ 2 + ((κ ^ 2 - n * T) / (2 * κ)) ^ 2 / R ^ 2)

end LowerDegrees
