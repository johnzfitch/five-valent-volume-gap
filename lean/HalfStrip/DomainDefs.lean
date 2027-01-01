/-
The domain of the strip operator, between the finite operators and the closure of the test functions: definitions for Lemma 2.1, Lemmas 3.1
and 4.1 and Proposition 5.1 of "Four Outer Spins at Fixed Differences" (`patterns.tex`) and for Lemmas 2.1, 3.1 and Proposition 3.2 of
"The Spectrum on the Half-Strip" (`strip.tex`). The statements are in `HalfStrip/Domain.lean`.
-/
import HalfStrip.Cells

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

/-! ### FROZEN definitions -/

/-- The pairs `(F, G)` that Lemma 2.1 (`cells`) finds as limits: `F` is continuous on the closed strip, has the zero traces of the test
functions, is `O(r^α)` at both corners, and is the double primitive of `(G - V F) / 2`. -/
def InDomain (m n lam c : ℝ) (closed : Prop) (q : H × H) : Prop :=
  ∃ F : ℝ × ℝ → ℝ, ContinuousOn F closedStrip ∧ q.1 =ᵐ[volume.restrict strip] F ∧
    (∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) ∧ (∀ s, 0 ≤ s → F (s, 0) = 0) ∧ (closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0) ∧
    (∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ p ∈ closedStrip, (dist p (0, 0) ≤ 1 → |F p| ≤ C * dist p (0, 0) ^ α) ∧
      (dist p (0, Real.pi) ≤ 1 → |F p| ≤ C * dist p (0, Real.pi) ^ α)) ∧
    ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi →
      IntegrableOn (fun p => q.2 p - potential m n lam c p * F p) (Ioc 0 s ×ˢ Ioc 0 t) ∧
        F (s, t) = 1 / 2 * ∫ p in Ioc 0 s ×ˢ Ioc 0 t, (q.2 p - potential m n lam c p * F p)

/-- A sequence of spins of one pattern with `a → ∞` and `c_a → c`. -/
structure Grids (m dn : ℕ) (lam : ℤ) (c : ℝ) (S : ℕ → ℕ) (o : ℕ → Fin 4 → ℕ) : Prop where
  family : ∀ k, IsFamily m dn lam (S k) (o k 0) (o k 1) (o k 2) (o k 3)
  large : Tendsto (fun k => pairSum (o k 0) (o k 1)) atTop atTop
  ratio : Tendsto (fun k => HalfStrip.ratio (S k) (o k 0) (o k 1)) atTop (𝓝 c)

end HalfStrip
