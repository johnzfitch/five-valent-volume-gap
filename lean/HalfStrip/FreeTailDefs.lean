/-
The density of the test functions at infinity when the wall `t = π` is free (half-odd common spin): definitions in the variables
`U = c cosh s`, `v = -c cos t`. The proof is described in `HalfStrip/FREETAIL.md`.
-/
import Mathlib

namespace HalfStrip.FreeTail

open MeasureTheory Set Filter Topology FourierTransform
open scoped ContDiff

/-! ### FROZEN definitions -/

/-- `w = √(c² - v²)`. -/
noncomputable def wall (c v : ℝ) : ℝ := √(c ^ 2 - v ^ 2)

/-- `⟨U⟩ = √(1 + U²)`. -/
noncomputable def bra (U : ℝ) : ℝ := √(1 + U ^ 2)

/-- The strip `|v| < c` in the plane of `(U, v)`. -/
def band (c : ℝ) : Set (ℝ × ℝ) := univ ×ˢ Ioo (-c) c

/-- A tail with free wall `v = c`: `f` vanishes for `U ≤ U₀` and for `v = -c` and solves `4 f_{Uv} - U v f + λ f = k`, in integrated form, with
`f ∈ L²(dU dv / (⟨U⟩ w))` and `k ∈ L²(⟨U⟩ w dU dv)`. -/
structure IsTail (c lam U₀ : ℝ) (f k : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn f (univ ×ˢ Icc (-c) c)
  meas : Measurable f
  meas' : Measurable k
  left : ∀ p : ℝ × ℝ, p.1 ≤ U₀ → f p = 0 ∧ k p = 0
  prim : ∀ U v, U₀ ≤ U → v ∈ Icc (-c) c →
    f (U, v) = 1 / 4 * ∫ p in Ioc U₀ U ×ˢ Ioo (-c) v, (k p + p.1 * p.2 * f p - lam * f p)
  normf : ∫⁻ p in band c, ENNReal.ofReal (f p ^ 2 / (bra p.1 * wall c p.2)) < ⊤
  normk : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤

/-- `ζ = √(w² - 16π²ξ²)` with `Re ζ ≥ 0`, continued from the half-plane of causal functions: `ζ = i sgn ξ √(16π²ξ² - w²)` outside. It is the symbol of
`√(w² + 4 ∂_U²)` for the Fourier transform `∫ e^{-2πiUξ} f(U) dU`. -/
noncomputable def zeta (w ξ : ℝ) : ℂ :=
  if |4 * Real.pi * ξ| ≤ w then (√(w ^ 2 - (4 * Real.pi * ξ) ^ 2) : ℂ)
  else Complex.I * (SignType.sign ξ : ℝ) * (√((4 * Real.pi * ξ) ^ 2 - w ^ 2) : ℂ)

/-- The symbol `(ζ / (δ + ζ))³` of the flattening operator. -/
noncomputable def flat (δ w ξ : ℝ) : ℂ := (zeta w ξ / (δ + zeta w ξ)) ^ 3

/-- The part of a symbol outside the critical frequencies `|4πξ| = w`. -/
noncomputable def outer (w : ℝ) (a : ℝ → ℂ) (ξ : ℝ) : ℂ := if w < |4 * Real.pi * ξ| then a ξ else 0

/-- `u` is the image of `g` under the Fourier multiplier with the symbol `a`; both are real functions in `L²(ℝ)`. -/
def IsMul (a : ℝ → ℂ) (g u : ℝ → ℝ) : Prop :=
  ∃ A B : Lp ℂ 2 (volume : Measure ℝ), (A =ᵐ[volume] fun U => (g U : ℂ)) ∧ (B =ᵐ[volume] fun U => (u U : ℂ)) ∧
    (𝓕 B : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ => a ξ * (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) ξ

/-- The logarithmic mean of `1 - (ζ/(δ+ζ))³` over `e^{-L} < δ < 1`. -/
noncomputable def meanSym (L w ξ : ℝ) : ℂ := (1 / L : ℝ) * ∫ δ in Real.exp (-L)..1, (1 - flat δ w ξ) / δ

/-- The flattened tail: it is again a tail; at almost every `v` its forcing has the symbol `(ζ/(δ+ζ))³`, and `f` is transformed in the dual sense. -/
def IsFlattened (c lam U₀ δ : ℝ) (f k fδ kδ : ℝ × ℝ → ℝ) : Prop :=
  IsTail c lam U₀ fδ kδ ∧ ∀ᵐ v ∂volume.restrict (Ioo (-c) c),
    IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => kδ (U, v)) ∧
      ∀ ψ φ : ℝ → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → IsMul (fun ξ => starRingEnd ℂ (flat δ (wall c v) ξ)) ψ φ →
        ∫ U, fδ (U, v) * ψ U = ∫ U, f (U, v) * φ U

end HalfStrip.FreeTail
