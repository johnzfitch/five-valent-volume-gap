/-
"The Cost of Lower Degrees in the Five-Spin Problem": the interface between the parts of the proof of Theorem 1.3, that is
the profiles (5)-(8) for the three vertical weights, and the extension that follows from them.
-/
import LowerDegrees.FirstTransfer
import LowerDegrees.FirstProfile
import LowerDegrees.EndsMain
import LowerDegrees.SimExtension

namespace LowerDegrees

open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-! ### FROZEN statements -/

/-- For the binomial weight the general transfer is that of "The Sharp Slope". -/
theorem transferV_rayZ (b m a r k i : ℕ) : transferV (rayZ a) b m a r k i = transfer b m a r k i := by
  exact transferV_rayZ' b m a r k i

/-- Section 2: (5)-(8) for the binomial weight with the scale of Theorem 1.2. -/
theorem profile_binomial {m : ℕ} (hm : 1 ≤ m) : ∃ K c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ a b : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → Profile (rayZ a) b m a (layerScale b m a) K c ε := by
  exact profile_binomial' hm

/-- Section 6: (5)-(8) for the two finite endpoint measures. -/
theorem profile_ends {m : ℕ} (hm : 1 ≤ m) : ∃ K c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (d - a) % 2 = 0 →
    Profile (rayW a ((d - a) / 2)) b m a (endScale b m a d false) K c ε ∧
      Profile (fun y => rayZ d y * rayZ a y) b m a (endScale b m a d true) K c ε := by
  exact profile_ends' hm

/-- Section 4: (5)-(8) imply the simultaneous extension, with a constant that depends only on `m` and on
the constants of the profile. -/
theorem extension_of_profile {m : ℕ} (hm : 1 ≤ m) {K c ε : ℝ} (hc : 0 < c) (hε : 0 < ε) :
    ∃ K' : ℝ, ∀ (a b : ℕ) (ν : ℤ → ℚ) (N : ℕ → ℝ), 1 ≤ a → a < b → (b - a) % 2 = 0 →
    (∀ y ∈ nodes a, 0 < ν y) → (∀ y ∈ nodes a, ν (-y) = ν y) → Profile ν b m a N K c ε →
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, (ν y : ℝ) * (g i f).eval (y : ℝ) ^ 2 ≤
        K' * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f →
        ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f := by
  exact extension_of_profile' hm hc hε

end LowerDegrees
