/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Theorem 1.1, from its two halves.
-/
import LevelCrossing.TwoBranches

namespace LevelCrossing.Final

open Filter Topology Set Copy

/-- The theorem, if the third level is above `0.479` in the small interval for the length. -/
theorem crossing_of_third (h3 : ∀ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, 0.479 < lev 2 L) : ∃ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368,
    lev 0 L = lev 1 L ∧ lev 0 L ∈ Ioo (0.32192678339705 : ℝ) 0.32192678339706 ∧ 0.479 < lev 2 L ∧
      ∃ (f g : ℝ → ℝ) (f' g' : ℝ), HasDerivAt f f' L ∧ HasDerivAt g g' L ∧ f' ∈ Ioo (-0.036 : ℝ) (-0.029) ∧ g' ∈ Ioo (-0.026 : ℝ) (-0.019) ∧
        (∀ᶠ x in 𝓝[<] L, lev 0 x = g x ∧ lev 1 x = f x ∧ g x < f x) ∧ ∀ᶠ x in 𝓝[>] L, lev 0 x = f x ∧ lev 1 x = g x ∧ f x < g x := by
  obtain ⟨L, hL, f, g, f', g', hf, hg, b1, b2, hfg, hv, e1, e2⟩ := Loc.two_branches
  have h := h3 L hL
  obtain ⟨l0, l1, c1, c2⟩ := Assemble.crossing_of_halves hf hg hfg (lt_of_lt_of_le b1.2 (by norm_num) |>.trans b2.1)
    ((hv.2.trans (by norm_num)).trans h) e1 e2
  exact ⟨L, hL, l0.trans l1.symm, l0 ▸ hv, h, f, g, f', g', hf, hg, b1, b2, c1, c2⟩

end LevelCrossing.Final
