/-
The density of the test functions at infinity when the wall `t = π` is free (half-odd common spin): from the statements in `HalfStrip/FreeTail.lean`
to the strip. The proof is described in `HalfStrip/FREETAIL.md`, Section 3.
-/
import HalfStrip.FreeTail
import HalfStrip.Tail
import HalfStrip.FreeTailStripEnd

namespace HalfStrip

open MeasureTheory Set

/-- **Proposition 5.1** of `patterns.tex` for half-odd common spin, and Proposition 3.2 of `strip.tex`: with a free wall at `t = π`, from some
`s₁` on, a pair of the domain with support in `s ≥ s₁` is a graph limit of test functions. No parity of `λ` is needed. -/
theorem tail_free {m n lam c : ℝ} (hc : 0 < c) : ∃ s₁ > 0, ∀ q : H × H, InDomain m n lam c False q →
    (∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q.1 p = 0) → q ∈ stripGraph m n lam c False := by
  have h0 : (1 : ℝ) < max (1 / c) 2 := lt_max_of_lt_right one_lt_two
  have ha := Real.arcosh_pos h0
  refine ⟨2 * Real.arcosh (max (1 / c) 2), by positivity, fun q hq hl => ?_⟩
  obtain ⟨f, k, h, h1, h2⟩ := FreeTail.Strip.tail_of_domain hc hq (by positivity) hl
  rw [mul_div_cancel_left₀ _ two_ne_zero] at h
  refine FreeTail.Strip.tail_mem hc ha ?_ h h1 h2
  rw [Real.cosh_arcosh h0.le]
  calc 1 = c * (1 / c) := by field_simp
    _ ≤ _ := by gcongr; exact le_max_left _ _

end HalfStrip
