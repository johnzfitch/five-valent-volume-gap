/-
"The Three Pairings on One State" (`pairings.tex`): the uniform laws in every order (`uniform_all`) and the off-diagonal elements for all ordered products (`off_all`).
Both rest on the sum law of `WaveSum.lean`.
-/
import ThreePairings.WavePhase
import ThreePairings.WaveSum
import ThreePairings.WaveGrow
import PairingMeasurements.StateZero

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity Set Filter Topology MeasureTheory ThreePairings.Word PhaseRule

variable {S m dn : ℕ} {lam : ℤ} {d : Fin 4 → ℕ}

/-- The last corollary, first part, from the sum law. -/
theorem off_diagonal_of (hs : SumLaws S) (hp : IsPatternOf S d m dn lam) :
    ∃ Ψ : ℕ → ℤˣ → (b : ℕ) → EuclideanSpace ℂ (SpinIndex (spins S d b)), (∀ (i : ℕ) (s : ℤˣ), ∀ᶠ b in atTop, IsUnitEigen (spins S d b) (((s : ℤ) : ℝ) * q S d b i) (Ψ i s b)) ∧
      ∀ (i i' : ℕ) (s s' : ℤˣ) (r r' : ℕ × ℕ), IsRecordOf S d m dn lam i r → IsRecordOf S d m dn lam i' r' → ∀ w, Allowed w →
        Tendsto (fun b => inner ℂ (Ψ i s b) (toEuclideanLin (word (spins S d b) (bigM d b) w) (Ψ i' s' b))) atTop
          (𝓝 (if r.1 = r'.1 then ∫ t in (0 : ℝ)..1, wordLaw w t *
            Real.cos (Real.pi * (((s : ℤ) : ℝ) * (r.2 + 1 - PhaseRule.delta m dn lam r.1 / 2) - ((s' : ℤ) : ℝ) * (r'.2 + 1 - PhaseRule.delta m dn lam r'.1 / 2)) * t) else 0)) := by
  obtain ⟨Ψ, h1, h2⟩ := all_off hs hp
  let κ : ℤˣ → ℕ := fun s => if s = 1 then 0 else 1
  have hκ : ∀ s : ℤˣ, ((s : ℤ) : ℝ) = (-1) ^ κ s := fun s => by
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp [κ]
  refine ⟨fun i s => Ψ i (κ s), fun i s => ?_, fun i i' s s' r r' g g' w hw => ?_⟩
  · rw [hκ]; exact h1 i (κ s)
  · have h3 := off_word (all_uniform hs hp) h1 h2 i i' (κ s) (κ s') g g' hw
    convert h3 using 2
    unfold lr lf gg
    rw [hκ, hκ]
    split_ifs
    · rw [Complex.ofReal_one, one_mul]
    · rw [Complex.ofReal_zero, zero_mul]

/-- The first order of `D` on the states at the fixed levels, for every order of the outer spins. -/
theorem d_zero (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : DOrder S d i :=
  PairingMeasurements.StateSite.d_zero_state hS d hd i

/-- The sum law at the fixed levels, from `d_zero`. -/
theorem sum_laws (hS : 0 < S) : SumLaws S := fun d hd i => sum_of_order (d_zero hS d hd i)

theorem uniform_all (hS : 0 < S) (d : Fin 4 → ℕ) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (i : ℕ) : UniformOn S d (levelSet S d i) := by
  obtain ⟨m, dn, lam, hp⟩ := exists_isPattern hS d hd
  exact all_uniform (sum_laws hS) hp i

end ThreePairings.Wave
