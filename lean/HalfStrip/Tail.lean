/-
Density of the test functions at infinity, for pairs of the domain that vanish near `s = 0`. The proofs are described in `HalfStrip/TAIL.md`.
-/
import HalfStrip.TailClosed

namespace HalfStrip

open MeasureTheory Set Filter Topology

variable {m n lam c : ℝ} {closed : Prop}

/-! ### FROZEN statements -/

/-- A pair of the domain with support in a bounded band `s₁ ≤ s ≤ s₀`, `s₁ > 0`, is a graph limit of test functions. -/
theorem band_density (hc : 0 < c) {q : H × H} (hq : InDomain m n lam c closed q) {s₁ s₀ : ℝ} (h1 : 0 < s₁)
    (hl : ∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q.1 p = 0) (hr : ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q.1 p = 0) :
    q ∈ stripGraph m n lam c closed := by
  have _ := hc
  exact Tail.band hq h1 hl hr

/-- A pair of the domain with support in `s ≥ s₁ > 0` is a graph limit of test functions if the integrals of `F_t²` over the unit bands
`R ≤ s ≤ R + 1` stay bounded for a sequence `R → ∞`. Here `F_t(s, t) = ½ ∫₀^s (G - V F)(x, t) dx`. -/
theorem good_density (hc : 0 < c) {q : H × H} (hq : InDomain m n lam c closed q) {s₁ : ℝ} (h1 : 0 < s₁)
    (hl : ∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q.1 p = 0) {C : ℝ} {R : ℕ → ℝ} (hR : Tendsto R atTop atTop)
    (hb : ∀ k, ∫ p in Ioo (R k) (R k + 1) ×ˢ Ioo 0 Real.pi,
      (∫ x in (0 : ℝ)..p.1, (q.2 (x, p.2) - potential m n lam c (x, p.2) * q.1 (x, p.2))) ^ 2 ≤ C) :
    q ∈ stripGraph m n lam c closed := by
  have _ := hc
  exact Tail.good hq h1 hl hR hb

/-- **Proposition 5.1** of `patterns.tex` for integral common spin: with zero traces at both walls, a pair of the domain with support in
`s ≥ s₁ > 0` is a graph limit of test functions. -/
theorem tail_closed (hc : 0 < c) (hcl : closed) {q : H × H} (hq : InDomain m n lam c closed q) {s₁ : ℝ} (h1 : 0 < s₁)
    (hl : ∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q.1 p = 0) : q ∈ stripGraph m n lam c closed := by
  have _ := hc
  exact Tail.closed_main hq hcl h1 hl

end HalfStrip
