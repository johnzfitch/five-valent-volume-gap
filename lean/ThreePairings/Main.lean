/-
"The Three Pairings on One State" (`uniform_gap/growth/patterns`, `pairings.tex`): Theorem 1.1, the simple levels, and the last corollary.

The common spin is `S / 2`, and the outer spins are `(b + d₀) / 2, …, (b + d₃) / 2` with fixed `d` and `b → ∞`. The spins `j₁, …, j₅` have the indices `0, …, 4`.
-/
import ThreePairings.WordLow
import ThreePairings.WaveMain

namespace ThreePairings

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory

/-! ### FROZEN statements -/

/-- **Theorem 1.1**: on an eigenvector at a fixed positive index, or at its negative, every ordered product of functions of the six observables acts as the function `w` of
the single observable `X₂₃`, which is uniformly distributed on `[0, 1]`. -/
theorem one_variable {S : ℕ} (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) {w : List (Fin 6 × (ℝ → ℂ))} (hw : Allowed w)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, IsUnitEigen (spins S d b) (s * q S d b i) ψ →
      ‖toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) ψ‖ < ε ∧
        ‖inner ℂ ψ (toEuclideanLin (word (spins S d b) (bigM d b) w) ψ) - ∫ t in (0 : ℝ)..1, wordLaw w t‖ < ε := by
  exact Word.one_variable_of d i (Wave.uniform_all hS d hd i) hw hε

/-- Every fixed initial segment of the positive spectrum is simple for large spins. -/
theorem levels_simple {S : ℕ} (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) :
    ∀ᶠ b in atTop, 0 < q S d b i ∧ q S d b i < q S d b (i + 1) := by
  exact simple_levels hS d hd i

/-- The last corollary, second part: the convergence is uniform on the vectors orthogonal to the kernel of `T` with `‖8 T ψ‖ ≤ C (M / L) ‖ψ‖`, for continuous functions. -/
theorem uniform_low {S : ℕ} (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {w : List (Fin 6 × (ℝ → ℂ))} (hw : ∀ x ∈ w, Continuous x.2) (C : ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ ∈ invariantSpace (spins S d b),
      (∀ φ ∈ invariantSpace (spins S d b), toEuclideanLin (opT (spins S d b)) φ = 0 → inner ℂ φ ψ = 0) →
        ‖(8 : ℂ) • toEuclideanLin (opT (spins S d b)) ψ‖ ≤ C * (bigM d b / Real.log (bigM d b)) * ‖ψ‖ →
          ‖toEuclideanLin (word (spins S d b) (bigM d b) w - lawOp (spins S d b) (bigM d b) w) ψ‖ ≤ ε * ‖ψ‖ := by
  exact Word.uniform_low_of d (Wave.uniform_all hS d hd) (Wave.levels_grow hS d hd) hw C hε

/-- The last corollary, first part: for a suitable choice of the phases of the eigenvectors, the same for all products `w`, the off-diagonal elements between two signed levels tend to
`∫₀¹ w(t) cos (π (g - g') t) dt` if the records have the same frequency, and to zero otherwise. Here `g = ± (j + 1 - δ_r / 2)`, with the sign of the eigenvalue. -/
theorem off_diagonal {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) :
    ∃ Ψ : ℕ → ℤˣ → (b : ℕ) → EuclideanSpace ℂ (SpinIndex (spins S d b)), (∀ (i : ℕ) (s : ℤˣ), ∀ᶠ b in atTop, IsUnitEigen (spins S d b) (((s : ℤ) : ℝ) * q S d b i) (Ψ i s b)) ∧
      ∀ (i i' : ℕ) (s s' : ℤˣ) (r r' : ℕ × ℕ), IsRecordOf S d m dn lam i r → IsRecordOf S d m dn lam i' r' → ∀ w, Allowed w →
        Tendsto (fun b => inner ℂ (Ψ i s b) (toEuclideanLin (word (spins S d b) (bigM d b) w) (Ψ i' s' b))) atTop
          (𝓝 (if r.1 = r'.1 then ∫ t in (0 : ℝ)..1, wordLaw w t *
            Real.cos (Real.pi * (((s : ℤ) : ℝ) * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2) - ((s' : ℤ) : ℝ) * (r'.2 + 1 - PhaseRule.delta m dn lam r'.1 / 2)) * t) else 0)) := by
  exact Wave.off_diagonal_of (Wave.sum_laws hp.1) hp

end ThreePairings
