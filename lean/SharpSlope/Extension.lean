/-
"The Sharp Slope on Every Fixed-Difference Ray", Sections 2 to 6: Lemma 2.1, the transfer, and
Theorem 1.3 (weighted extension) from the two interval checks.
-/
import SharpSlope.ExtWeighted

namespace SharpSlope

open Finset VolumeGap ThreeSpin

/-! ### FROZEN statements -/

/-- **Lemma 2.1.** `√(s² - a²) ≤ p_j(s) ≤ s` for `0 ≤ j ≤ N = 2A + 1` and `p_{j+1}(s) - p_j(s) ≥ -1` for
`j < N`, `a = A + 1/2`, `s = B + k`, divided by `s`. In doubled labels `2s = b + 2k`, `2a = a + 1`. -/
theorem vertical {a b m k : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (hkm : k ≤ m) :
    (∀ j ≤ a + 1, √(1 - ((a : ℝ) + 1) ^ 2 / ((b : ℝ) + 2 * k) ^ 2) ≤ stepP b m a k j ∧
      stepP b m a k j ≤ 1) ∧
    ∀ j < a + 1, -(2 / ((b : ℝ) + 2 * k)) ≤ stepP b m a k (j + 1) - stepP b m a k j := by
  exact vertical_aux (by omega) hkm

/-- Section 3.1: the transfer keeps the polynomial on the diagonal, so its result represents `F_r`. -/
theorem transfer_represents {a b m r : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hr : r ≤ a) : Represents b m a r (transfer b m a r m) := by
  have _ := hm
  exact represents_aux (by omega) hab hpar hr

/-- **Theorem 1.3 (weighted extension)**, from the two interval checks: `B ≥ 43/2`, `1 ≤ m < 2B`. -/
theorem weighted_extension (h1 : FirstStepCheck) (h2 : LaterStepsCheck) {a b m r : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hpar : a % 2 = b % 2) (hb : 43 ≤ b) (hm : 1 ≤ m) (hmb : m < b) (hr : r ≤ a) :
    ∃ x : ℕ → ℝ, Represents b m a r x ∧
      ((b : ℝ) + 1) * shellCost m r x ≤ ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m := by
  have _ := ha
  exact ⟨transfer b m a r m, transfer_represents hab hpar hm hr,
    weighted_aux h1 h2 (by omega) hb hm hmb hr⟩

/-- The two forms of the test agree. -/
theorem shellTestFull_of_represents {a b m r : ℕ} (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hr : r ≤ a) {x : ℕ → ℝ} (h : Represents b m a r x)
    (hc : ((b : ℝ) + 1) * shellCost m r x ≤ ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m) :
    ∃ t : ℕ → ℝ, ShellTestFull b m a r t := by
  have _ := hpar
  have _ := hm
  exact shellTest_aux hab hr h hc

end SharpSlope
