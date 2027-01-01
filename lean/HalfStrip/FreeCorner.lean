/-
The corner `(0, π)` for half-odd common spin, where the wall `t = π` is free: Lemma 4.1 of "Four Outer Spins at Fixed Differences"
(`patterns.tex`), "The free corner". Notes on the proof are in `FREECORNER.md`.
-/
import HalfStrip.Local
import HalfStrip.FreeCornerMain

namespace HalfStrip

open MeasureTheory Set

/-! ### FROZEN statement -/

/-- **Lemma 4.1**, the free corner, `n = h + 1/2`: a pair of the domain that vanishes near the corner `(0, 0)` is the sum of a graph limit of test
functions and of a pair of the domain that vanishes near both corners. -/
theorem corner_free (h : ℕ) {m lam c : ℝ} {q : H × H} (hq : InDomain m (h + 1 / 2) lam c False q)
    (h0 : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q.1 p = 0) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m (h + 1 / 2) lam c False ∧ InDomain m (h + 1 / 2) lam c False q₂ ∧
      ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₂.1 p = 0 := by
  exact FreeCorner.corner_free_aux hq h0

end HalfStrip
