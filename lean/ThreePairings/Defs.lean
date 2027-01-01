/-
"The Three Pairings on One State" (`uniform_gap/growth/patterns`, `pairings.tex`): the frozen definitions of the main statements.
-/
import ConservedQuantity.Main
import TwoReflections.Defs

namespace ThreePairings

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory

/-! ### FROZEN definitions -/

/-- The five doubled spins. -/
def spins (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) : Fin 5 → ℕ := ![S, b + d 0, b + d 1, b + d 2, b + d 3]

/-- `M = 2B + 1`, where `B` is the second smallest outer spin. -/
def bigM (d : Fin 4 → ℕ) (b : ℕ) : ℝ := HalfStrip.secondSmallest (b + d 0) (b + d 1) (b + d 2) (b + d 3) + 1

/-- The six pairs of outer spins: `23, 34, 45, 52`, then `24, 35`. -/
def pairOf : Fin 6 → Fin 5 × Fin 5 := ![(1, 2), (2, 3), (3, 4), (4, 1), (1, 3), (2, 4)]

/-- The six observables as functions of the spin `l` of the pair: `X = log (1 + l) / L` for the first four pairs, and
`Z = log (1 + j_a + j_b - l) / L` for the last two, `L = log M`. -/
noncomputable def observable (a : Fin 5 → ℕ) (M : ℝ) (k : Fin 6) (l : ℝ) : ℝ :=
  if (k : ℕ) < 4 then Real.log (1 + l) / Real.log M else Real.log (1 + ((a (pairOf k).1 : ℝ) + a (pairOf k).2) / 2 - l) / Real.log M

/-- The substitution: `t` for `23` and `45`, `1 - t` for `34` and `52`, `|2t - 1|` for `24` and `35`. -/
noncomputable def law (k : Fin 6) (t : ℝ) : ℝ := ![t, 1 - t, t, 1 - t, |2 * t - 1|, |2 * t - 1|] k

/-- An ordered product of functions of the six observables. -/
noncomputable def word (a : Fin 5 → ℕ) (M : ℝ) (w : List (Fin 6 × (ℝ → ℂ))) : Op a :=
  (w.map fun x => pairFun a (pairOf x.1).1 (pairOf x.1).2 fun l => x.2 (observable a M x.1 l)).prod

/-- The function `w(t)` of an ordered product. -/
noncomputable def wordLaw (w : List (Fin 6 × (ℝ → ℂ))) (t : ℝ) : ℂ := (w.map fun x => x.2 (law x.1 t)).prod

/-- The functions that are allowed: continuous functions, and indicators of intervals. -/
def Allowed (w : List (Fin 6 × (ℝ → ℂ))) : Prop := ∀ x ∈ w, Continuous x.2 ∨ ∃ A : Set ℝ, A.OrdConnected ∧ x.2 = A.indicator 1

/-- The operator `w(X₂₃)`. -/
noncomputable def lawOp (a : Fin 5 → ℕ) (M : ℝ) (w : List (Fin 6 × (ℝ → ℂ))) : Op a := pairFun a 1 2 fun l => wordLaw w (observable a M 0 l)

/-- `ψ` is a unit vector of the invariant space with `8 T ψ = q ψ`. -/
def IsUnitEigen (a : Fin 5 → ℕ) (q : ℝ) (ψ : EuclideanSpace ℂ (SpinIndex a)) : Prop :=
  ψ ∈ invariantSpace a ∧ ‖ψ‖ = 1 ∧ (8 : ℂ) • toEuclideanLin (opT a) ψ = (q : ℂ) • ψ

/-- The positive levels `q₁ ≤ q₂ ≤ …` of `8T`; the index starts at `0`. -/
noncomputable def q (S : ℕ) (d : Fin 4 → ℕ) (b i : ℕ) : ℝ := HalfStrip.level (gridMatrix 2 2 S (b + d 0) (b + d 1) (b + d 2) (b + d 3)) i

/-- The pattern `(m, dn, λ)` of the outer spins, in some order in which the first pair has equal residues; for integral common spin `m ≤ n`. -/
def IsPatternOf (S : ℕ) (d : Fin 4 → ℕ) (m dn : ℕ) (lam : ℤ) : Prop :=
  0 < S ∧ Even (S + d 0 + d 1 + d 2 + d 3) ∧ dn % 2 = S % 2 ∧ (Even dn → 2 * m ≤ dn) ∧
    ∃ π : Equiv.Perm (Fin 4), HalfStrip.HasPattern m dn lam (d (π 0)) (d (π 1)) (d (π 2)) (d (π 3))

/-- `(R, j)` is the record of the positive level with the index `i`: its prediction is the predicted level with this index for all large spins. -/
def IsRecordOf (S : ℕ) (d : Fin 4 → ℕ) (m dn : ℕ) (lam : ℤ) (i : ℕ) (r : ℕ × ℕ) : Prop :=
  TwoReflections.IsFixedRecord S r ∧ ∀ᶠ b in atTop, TwoReflections.IsPrediction S m dn lam (bigM d b) r (TwoReflections.predictedLevel S m dn lam (bigM d b) i)

end ThreePairings
