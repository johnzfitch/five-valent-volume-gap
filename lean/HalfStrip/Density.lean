/-
The density of the test functions for the half-step family (`m = 0`, `n = 1/2`, free wall at `t = π`): the pieces of Lemma 3.1 and
Proposition 3.2 of "The Spectrum on the Half-Strip" (`strip.tex`).
-/
import HalfStrip.Local
import HalfStrip.FreeTailMain

namespace HalfStrip

open MeasureTheory Set

/-! ### FROZEN statement: the tail -/

/-- **Proposition 3.2** and Proposition 5.1 of `patterns.tex`: from some `s₁` on, a pair of the domain with support in `s ≥ s₁` is a graph
limit of test functions. For all patterns at once. -/
theorem tail_density {m n lam c : ℝ} {closed : Prop} (hc : 0 < c) : ∃ s₁ > 0, ∀ q : H × H, InDomain m n lam c closed q →
    (∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q.1 p = 0) → q ∈ stripGraph m n lam c closed := by
  by_cases hcl : closed
  · exact ⟨1, one_pos, fun q hq hl => tail_closed hc hcl hq one_pos hl⟩
  · obtain rfl : closed = False := eq_false hcl
    exact tail_free hc

/-- The density for the half-step family. -/
theorem half_density {lam c : ℝ} (hc : 0 < c) {q : H × H} (hq : InDomain 0 (1 / 2) lam c False q) :
    q ∈ stripGraph 0 (1 / 2) lam c False := by
  obtain ⟨s₁, hs, ht⟩ := tail_density (m := 0) (n := 1 / 2) (lam := lam) (closed := False) hc
  obtain ⟨q₁, q₂, rfl, h1, h2, ⟨s₀, h3⟩, h4⟩ := half_split hc hq hs
  exact add_mem (half_local hc h1 h3) (ht q₂ h2 h4)

end HalfStrip
