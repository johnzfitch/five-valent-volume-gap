/-
"Which Wave at Zero?" (`masses.tex`), Theorem 1.1, first part: the constructed waves are a wave family.
-/
import ZeroWaves.WaveClose

namespace ZeroWaves.Exist

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser

/-- The constructed family. -/
theorem family {E : End} (hE : E.Adm) : ∃ θ : ℕ → ℝ → ℝ, (∀ R, E.Freq R → Good.Ph E R (θ R)) ∧
    IsWaveFamily E (fun R σ => (Fs (pa E) R (θ R) l0 σ, Gs (pa E) R (θ R) l0 σ)) θ := by
  have h : ∀ R, ∃ θ : ℝ → ℝ, E.Freq R → Good.Ph E R θ := fun R => by
    by_cases hR : E.Freq R
    · obtain ⟨θ, hθ⟩ := Good.exists_ph hE hR
      exact ⟨θ, fun _ => hθ⟩
    · exact ⟨0, fun h => absurd h hR⟩
  choose θ hθ using h
  refine ⟨θ, hθ, fun R hR σ _ => (hθ R hR).good.hol.analyticAt σ, fun R hR σ hσ => (hθ R hR).phase σ hσ, fun R hR σ => Close.solution (hθ R hR) hR σ,
    fun R hR p hp => ⟨fun σ _ => (Est.analytic (hθ R hR).good .base hp.1 p.2 σ).1, fun σ _ => (Est.analytic (hθ R hR).good .base hp.1 p.2 σ).2⟩,
    fun R hR N S => Est.norm (hθ R hR).good N S⟩

end ZeroWaves.Exist
