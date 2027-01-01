/-
"Which Angular Means Can a Zero Mode Have?" and the last part of the paper on the wave transform
(`uniform_gap/growth/patterns`, `boundary.tex` and `transform.tex`): the two ends of a long strip, their zero modes, and the angular mean.

Conventions: `n` is given by `dn = 2n`; the common spin is integral if and only if `dn` is even, and then the wall `t = π` is closed. The papers work over `ℂ`; the
operators are real, so the statements over `ℝ` are equivalent.
-/
import HalfStrip.Defs

namespace PrescribedMean

open MeasureTheory Set
open scoped ContDiff ENNReal

/-! ### FROZEN definitions: the two ends -/

/-- The cylinder `I × (0, π)` over a set `I` of radial coordinates. -/
def cyl (I : Set ℝ) : Set (ℝ × ℝ) := I ×ˢ Ioo 0 Real.pi

/-- `L²(I × (0, π), ds dt)`, with real functions. -/
abbrev Cyl (I : Set ℝ) : Type := Lp ℝ 2 ((volume : Measure (ℝ × ℝ)).restrict (cyl I))

/-- `L²(K)` for a set `K` of radial coordinates. -/
abbrev Rad (K : Set ℝ) : Type := Lp ℝ 2 ((volume : Measure ℝ).restrict K)

/-- `H F = 2 F_{st} + V F`. -/
noncomputable def endOp (V : ℝ × ℝ → ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 2 * deriv (fun s => deriv (fun t => F (s, t)) p.2) p.1 + V p * F p

/-- The graph of the closure of `H` on the test functions `P`. -/
noncomputable def endGraph (I : Set ℝ) (V : ℝ × ℝ → ℝ) (P : (ℝ × ℝ → ℝ) → Prop) : Submodule ℝ (Cyl I × Cyl I) :=
  (Submodule.span ℝ {q | ∃ F, P F ∧ q.1 =ᵐ[volume.restrict (cyl I)] F ∧ q.2 =ᵐ[volume.restrict (cyl I)] endOp V F}).topologicalClosure

/-- The potential of the left end is that of the strip for `c = 0`. -/
noncomputable def leftV (m dn : ℕ) : ℝ × ℝ → ℝ := HalfStrip.potential m (dn / 2) 0 0

/-- The potential of the right end, `-u sin t (λ + u cos t) / 2` with `u = e^{-s} / 2`. -/
noncomputable def rightV (lam : ℤ) (p : ℝ × ℝ) : ℝ :=
  -(1 / 2) * (Real.exp (-p.1) / 2) * Real.sin p.2 * (lam + Real.exp (-p.1) / 2 * Real.cos p.2)

/-- The test functions of the right end: smooth up to the walls, with bounded radial support, zero at `t = 0`, and at `t = π` if this wall is closed. -/
def IsRightCore (closed : Prop) (F : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ F ∧ (∃ S, ∀ s, ∀ t ∈ Icc 0 Real.pi, S ≤ |s| → F (s, t) = 0) ∧ (∀ s, F (s, 0) = 0) ∧ (closed → ∀ s, F (s, Real.pi) = 0)

/-- The graph at the left end, over `(0, ∞)`. -/
noncomputable def leftGraph (m dn : ℕ) : Submodule ℝ (Cyl (Ioi 0) × Cyl (Ioi 0)) := endGraph (Ioi 0) (leftV m dn) (HalfStrip.IsCore (Even dn))

/-- The graph at the right end, over `ℝ`; the shift `λ` has the parity of `dn`. -/
noncomputable def rightGraph (lam : ℤ) : Submodule ℝ (Cyl univ × Cyl univ) := endGraph univ (rightV lam) (IsRightCore (Even lam))

/-! ### FROZEN definitions: zero modes, their mean, and the cost -/

variable {I : Set ℝ}

/-- The zero modes: the kernel of `H*`, the vectors orthogonal to the range of `H`. -/
noncomputable def zeroModes (G : Submodule ℝ (Cyl I × Cyl I)) : Submodule ℝ (Cyl I) := (G.map (LinearMap.snd ℝ (Cyl I) (Cyl I)))ᗮ

/-- `h` is the angular mean of `Z` on `K`: `h(s) = ∫ Z(s, t) dt / √π` for almost every `s ∈ K`. -/
def IsMean (K : Set ℝ) (Z : Cyl I) (h : Rad K) : Prop :=
  h =ᵐ[volume.restrict K] fun s => (∫ t in Ioo 0 Real.pi, (Z : ℝ × ℝ → ℝ) (s, t)) / √Real.pi

/-- The means on `K` that occur: the range of `T_K`. -/
def means (G : Submodule ℝ (Cyl I × Cyl I)) (K : Set ℝ) : Set (Rad K) := {h | ∃ Z ∈ zeroModes G, IsMean K Z h}

/-- The least norm of a zero mode with the mean `h` on `K`, infinite if there is none. -/
noncomputable def leastNorm (G : Submodule ℝ (Cyl I × Cyl I)) (K : Set ℝ) (h : Rad K) : ℝ≥0∞ := ⨅ Z ∈ {Z | Z ∈ zeroModes G ∧ IsMean K Z h}, ‖Z‖ₑ

/-- The cost `C(K)`: the supremum of the least norms over the unit vectors of `L²(K)`. -/
noncomputable def cost (G : Submodule ℝ (Cyl I × Cyl I)) (K : Set ℝ) : ℝ≥0∞ := ⨆ h ∈ {h : Rad K | ‖h‖ = 1}, leastNorm G K h

/-- `h` is represented by a function that is analytic on `(0, ∞)` and, near `z = e^{-s} = 0`, by a power series `g(z)` without constant term. -/
def IsObstruction (h : Rad (Ioi 0)) (g : ℝ → ℝ) : Prop :=
  AnalyticAt ℝ g 0 ∧ g 0 = 0 ∧ ∃ f : ℝ → ℝ, h =ᵐ[volume.restrict (Ioi 0)] f ∧ (∀ s > 0, AnalyticAt ℝ f s) ∧ ∀ᶠ s in Filter.atTop, f s = g (Real.exp (-s))

end PrescribedMean
