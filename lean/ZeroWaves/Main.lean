/-
"Which Wave at Zero?" (`uniform_gap/growth/patterns/waves/masses.tex`), Theorems 1.1 and 1.2.
-/
import ZeroWaves.WaveZero

namespace ZeroWaves

open MeasureTheory Set Filter Topology PrescribedMean

/-! ### FROZEN statements -/

variable {E : End} {U : ℕ → ℝ → (ℝ × ℝ → ℝ) × (ℝ × ℝ → ℝ)} {θ : ℕ → ℝ → ℝ}

/-- **Theorem 1.1**, first part: the standing waves exist. -/
theorem exists_waves (hE : E.Adm) : ∃ U θ, IsWaveFamily E U θ := by
  obtain ⟨θ, -, h⟩ := Exist.family hE
  exact ⟨_, θ, h⟩

/-- **Theorem 1.1**, second part: the overlaps at two energies, and at equal energies the mass through `Y`, which is `Y + 2r θ'(σ) + o(1)`. -/
theorem overlaps (hE : E.Adm) (hU : IsWaveFamily E U θ) {R L : ℕ} (hR : E.Freq R) (hL : E.Freq L) (σ τ : ℝ) :
    (∀ Y, IntegrableOn (fun p => (U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p) (cyl (E.rad ∩ Iio Y))) ∧
      Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ((U R σ).1 p * (U L τ).1 p + (U R σ).2 p * (U L τ).2 p)) -
          ∫ p in cyl (Ioo 0 Y), ((freeWave R σ (θ R σ)).1 p * (freeWave L τ (θ L τ)).1 p + (freeWave R σ (θ R σ)).2 p * (freeWave L τ (θ L τ)).2 p)) atTop
        (𝓝 (if R = L then if σ = τ then R * deriv (θ R) σ else R * Real.sin (θ R σ - θ R τ) / (σ - τ) else 0)) :=
  Overlap.overlaps hE hU hR hL σ τ

/-- **Theorem 1.2**: at zero energy the wave is pure source at a free frequency and pure adjoint at every other frequency; in the second case its mass is the least among
all solutions that differ from it by a square-integrable function, and the excess is `‖Z‖²`. The deficits are those of display (7). -/
theorem wave_at_zero (hE : E.Adm) (hU : IsWaveFamily E U θ) {R : ℕ} (hR : E.Freq R) :
    (E.Free R → ∀ p ∈ cyl E.rad, (U R 0).2 p = 0) ∧ (¬ E.Free R → ∀ p ∈ cyl E.rad, (U R 0).1 p = 0) ∧
      Tendsto (fun Y => Y - ∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).1 p ^ 2 + (U R 0).2 p ^ 2)) atTop (𝓝 (E.deficit (R / 2))) ∧
      ∀ Z ∈ zeroModes E.graph, ¬ E.Free R →
        Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ((U R 0).2 p + (Z : ℝ × ℝ → ℝ) p) ^ 2) - Y) atTop (𝓝 (‖Z‖ ^ 2 - E.deficit (R / 2))) :=
  Zero.wave_at_zero hE hU hR

end ZeroWaves
