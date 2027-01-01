/-
"Which Wave at Zero?" (`masses.tex`), Sections 1 and 2: the standing waves of the two ends of a long strip, their phases and the deficit at zero energy.
"All the Waves of One End" (`transform.tex`) uses the same waves.

Conventions: `n` is given by `dn = 2n`, the shift `k` by `λ = 2k`, an angular frequency `r` by `R = 2r`. At both ends the free cylinder extends to `y = +∞`.
-/
import PrescribedMean.Defs
import FreeEnd.Defs
import ConservedQuantity.Defs

namespace ZeroWaves

open MeasureTheory Set Filter Topology PrescribedMean
open scoped ContDiff

/-! ### FROZEN definitions: the two ends -/

/-- The left end with the two differences `m`, `dn = 2n`, and the right end with the shift `λ = 2k`. -/
inductive End
  | left (m dn : ℕ)
  | right (lam : ℤ)

namespace End

/-- For integral common spin the pairs are named so that `m ≤ n`. -/
def Adm : End → Prop
  | left m dn => Even dn → 2 * m ≤ dn
  | right _ => True

/-- The radial interval. -/
def rad : End → Set ℝ
  | left _ _ => Ioi 0
  | right _ => univ

/-- The potential. -/
noncomputable def pot : End → ℝ × ℝ → ℝ
  | left m dn => leftV m dn
  | right lam => rightV lam

/-- The graph of the closed operator `H`. -/
noncomputable def graph : (E : End) → Submodule ℝ (Cyl E.rad × Cyl E.rad)
  | left m dn => leftGraph m dn
  | right lam => rightGraph lam

/-- The common spin is integral. -/
def Integral : End → Prop
  | left _ dn => Even dn
  | right lam => Even lam

/-- The free frequencies. -/
def Free : End → ℕ → Prop
  | left m dn => FreeEnd.leftFree m dn
  | right lam => FreeEnd.rightFree lam

/-- The angular frequencies `r = R / 2`: positive integers for integral common spin, positive half-odd numbers otherwise. -/
def Freq (E : End) (R : ℕ) : Prop := 0 < R ∧ (Even R ↔ E.Integral)

/-- `T(z)` at the left end and `g(z)` at the right end, display (3). -/
noncomputable def amp : End → ℂ → ℂ
  | left m dn => fun z => 2 ^ (-z) * Complex.Gamma (1 + z) / (Complex.Gamma ((1 + z + m + dn / 2) / 2) * Complex.Gamma ((1 + z + m - dn / 2) / 2))
  | right lam => fun z => 2 ^ z * Complex.Gamma (1 + z) / Complex.Gamma ((1 + z + lam / 2) / 2)

/-- `e^{2iθ}` for the phase `θ = ± π/2 + arg (T(κ) / T(-κ))`, `κ = r + iσ / (2r)`. -/
noncomputable def phaseFactor (E : End) (R : ℕ) (σ : ℝ) : ℂ :=
  let q := E.amp (R / 2 + σ / R * Complex.I) / E.amp (-(R / 2 + σ / R * Complex.I));
  -(q / (starRingEnd ℂ) q)

end End

/-! ### FROZEN definitions: the waves -/

/-- The free wave `P^r_σ = (sin (py + θ) e_r, cos (py + θ) g_r)`, `p = σ / (2r)`. -/
noncomputable def freeWave (R : ℕ) (σ θ : ℝ) : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ) :=
  (fun p => Real.sin (σ / R * p.1 + θ) * (√(2 / Real.pi) * Real.sin (R / 2 * p.2)), fun p => Real.cos (σ / R * p.1 + θ) * (√(2 / Real.pi) * Real.cos (R / 2 * p.2)))

/-- The derivative in the angle. -/
noncomputable def dt (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun t => F (p.1, t)) p.2

/-- The square of the norm of a pair in `H¹(0, π)` at the radius `y`. -/
noncomputable def sobolev (D : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (y : ℝ) : ℝ :=
  ∫ t in Ioo 0 Real.pi, D.1 (y, t) ^ 2 + dt D.1 (y, t) ^ 2 + D.2 (y, t) ^ 2 + dt D.2 (y, t) ^ 2

/-- `U = (F, G)` solves `H F = σ G`, `H* G = σ F` on the physical end: the equations hold inside, and every smooth radial cutoff of `U` is in the graphs of `H` and `H*`. -/
structure IsPairSolution (E : End) (σ : ℝ) (U : (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) : Prop where
  smooth : ContDiffOn ℝ ∞ U.1 (E.rad ×ˢ Icc 0 Real.pi) ∧ ContDiffOn ℝ ∞ U.2 (E.rad ×ˢ Icc 0 Real.pi)
  equation : ∀ p ∈ cyl E.rad, endOp E.pot U.1 p = σ * U.2 p ∧ endOp E.pot U.2 p = σ * U.1 p
  cutoff : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → (∃ a ∈ E.rad, ∃ b, ∀ y, (y ≤ a → χ y = 1) ∧ (b ≤ y → χ y = 0)) →
    (∃ q ∈ E.graph, q.1 =ᵐ[volume.restrict (cyl E.rad)] (fun p => χ p.1 * U.1 p) ∧
      q.2 =ᵐ[volume.restrict (cyl E.rad)] fun p => σ * (χ p.1 * U.2 p) + 2 * deriv χ p.1 * dt U.1 p) ∧
    ∃ h k : Cyl E.rad, h =ᵐ[volume.restrict (cyl E.rad)] (fun p => χ p.1 * U.2 p) ∧
      k =ᵐ[volume.restrict (cyl E.rad)] (fun p => σ * (χ p.1 * U.1 p) + 2 * deriv χ p.1 * dt U.2 p) ∧ ∀ x ∈ E.graph, inner ℝ x.2 h = inner ℝ x.1 k

/-- `U R σ` is the standing wave `U^r_σ` with the phase `θ R σ`, for every frequency and every real energy: a solution with the normalisation (5) at `y = ∞`, analytic in the energy;
the estimate at `y = ∞` holds locally uniformly with each number of derivatives in the energy. -/
structure IsWaveFamily (E : End) (U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)) (θ : ℕ → ℝ → ℝ) : Prop where
  phase_analytic : ∀ R, E.Freq R → AnalyticOnNhd ℝ (θ R) univ
  phase : ∀ R, E.Freq R → ∀ σ ≠ 0, Complex.exp (2 * θ R σ * Complex.I) = E.phaseFactor R σ
  solution : ∀ R, E.Freq R → ∀ σ, IsPairSolution E σ (U R σ)
  analytic : ∀ R, E.Freq R → ∀ p ∈ E.rad ×ˢ Icc 0 Real.pi, AnalyticOnNhd ℝ (fun σ => (U R σ).1 p) univ ∧ AnalyticOnNhd ℝ (fun σ => (U R σ).2 p) univ
  norm : ∀ R, E.Freq R → ∀ (N : ℕ) (S : ℝ), ∃ C, ∀ σ ∈ Icc (-S) S, ∀ y ≥ 1,
    sobolev (fun p => iteratedDeriv N (fun s => (U R s).1 p - (freeWave R s (θ R s)).1 p) σ, fun p => iteratedDeriv N (fun s => (U R s).2 p - (freeWave R s (θ R s)).2 p) σ) y
      ≤ C * Real.exp (-y)

/-! ### FROZEN definitions: the deficit at zero energy -/

open Classical in
/-- `ψ`, with its finite part at the poles `0, -1, -2, …`. -/
noncomputable def psiFin (x : ℝ) : ℝ := if ∃ N : ℕ, x = -N then ConservedQuantity.psi (1 - x) else ConservedQuantity.psi x

/-- `G(r, d) = ½ (ψ((1 + r + d) / 2) + ψ((1 - r + d) / 2))`. -/
noncomputable def meanPsi (r d : ℝ) : ℝ := (psiFin ((1 + r + d) / 2) + psiFin ((1 - r + d) / 2)) / 2

/-- The deficit `M_E(r)`, display (7). -/
noncomputable def End.deficit (E : End) (r : ℝ) : ℝ :=
  (match E with
    | left m dn => meanPsi r (dn / 2 - m) + meanPsi r (dn / 2 + m) + 2 * Real.log 2
    | right lam => meanPsi r |(lam : ℝ) / 2| - 2 * Real.log 2) - (ConservedQuantity.psi r + ConservedQuantity.psi (1 + r))

end ZeroWaves
