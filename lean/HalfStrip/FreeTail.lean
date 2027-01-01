/-
The density of the test functions at infinity when the wall `t = π` is free (half-odd common spin): flattened tails exist, and their outer part
extends to the whole band. The proof is described in `HalfStrip/FREETAIL.md`, and is in `FreeTailFlat*.lean` and `FreeTailOuter*.lean`.
-/
import HalfStrip.FreeTailFlat
import HalfStrip.FreeTailOuter

namespace HalfStrip.FreeTail

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff

/-! ### FROZEN statements: tails -/

/-- Flattened tails exist, with a norm that does not increase, and they converge to the tail as `δ → 0`. -/
theorem exists_flattened {c lam U₀ : ℝ} (hc : 0 < c) (hU : 1 ≤ U₀) {f k : ℝ × ℝ → ℝ} (h : IsTail c lam U₀ f k) :
    ∃ fd kd : ℝ → ℝ × ℝ → ℝ, Measurable (Function.uncurry fd) ∧ Measurable (Function.uncurry kd) ∧
      (∀ δ > 0, IsFlattened c lam U₀ δ f k (fd δ) (kd δ)) ∧
      Tendsto (fun δ => ∫⁻ p in band c, ENNReal.ofReal ((fd δ p - f p) ^ 2 / (bra p.1 * wall c p.2))) (𝓝[>] 0) (𝓝 0) :=
  Flat.exists_flattened hc hU h

/-- The outer part of a flattened tail: a function `g` on the whole band `|v| < c`, zero at `v = -c`, with the derivative `e = g_v`, which solves the
equation with the outer part `l` of the forcing. The rest `fδ - g` has zero trace also at `v = c`. -/
theorem exists_outer {c lam U₀ δ : ℝ} (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) {f k fδ kδ : ℝ × ℝ → ℝ} (h : IsTail c lam U₀ f k)
    (h' : IsFlattened c lam U₀ δ f k fδ kδ) : ∃ g e l : ℝ × ℝ → ℝ, Measurable g ∧ Measurable e ∧ Measurable l ∧
      ContinuousOn g (univ ×ˢ Icc (-c) c) ∧
      (∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (outer (wall c v) (flat δ (wall c v))) (fun U => k (U, v)) (fun U => l (U, v))) ∧
      (∀ U, ∀ v ∈ Icc (-c) c, IntegrableOn (fun x => e (U, x)) (Ioo (-c) v) ∧ g (U, v) = ∫ x in Ioo (-c) v, e (U, x)) ∧
      (∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ U₁ U₂, U₁ ≤ U₂ → IntegrableOn (fun U => l (U, v)) (Ioc U₁ U₂) ∧
        e (U₂, v) - e (U₁, v) = 1 / 4 * ∫ U in Ioc U₁ U₂, (l (U, v) + U * v * g (U, v) - lam * g (U, v))) ∧
      ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 / wall c p.2) < ⊤ ∧
      ∫⁻ p in band c, ENNReal.ofReal (l p ^ 2 * (bra p.1 * wall c p.2)) < ⊤ ∧
      ∫⁻ p in band c, ENNReal.ofReal (e p ^ 2 * wall c p.2 / bra p.1) < ⊤ ∧
      ∀ U, g (U, c) = fδ (U, c) :=
  Outer.exists_outer hc hU hδ h h'

end HalfStrip.FreeTail
