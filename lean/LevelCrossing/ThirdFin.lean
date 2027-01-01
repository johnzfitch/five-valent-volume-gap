/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the third level from the exact systems of the two ends and the distance of their angles.
-/
import LevelCrossing.ThirdJoin
import LevelCrossing.ThirdTop
import PhaseRule.Connection

namespace LevelCrossing.ThirdFin

open Set Complex PhaseRule PhaseRule.Connection ThirdPot ThirdBasis ThirdMode ThirdEnd

/-- The exponent `κ = r + ip` with `2rp = σ`. -/
noncomputable def kap (σ : ℝ) (j : ℕ) : ℂ := fr j + (σ / (2 * fr j) : ℝ) * I

/-- The angle of the wave from the left end. -/
noncomputable def thL (σ : ℝ) (j : ℕ) : ℝ := arg (Tz 0 (3 / 2) (kap σ j) / Tz 0 (3 / 2) (-kap σ j))

/-- The angle of the wave from the right end. -/
noncomputable def thR (L σ : ℝ) (j : ℕ) : ℝ := -(σ / (2 * fr j) * L) + arg (gz (-1 / 2) (-kap σ j) / gz (-1 / 2) (kap σ j))

/-- The range of the cut operator's singular value. -/
def Range (L σ : ℝ) : Prop := 11.3525 ≤ L ∧ 5.33 ≤ σ * L ∧ σ * L ≤ 5.57

/-- The first piece: the exact system of the left end. -/
def LeftPiece : Prop := ∀ L σ : ℝ, Range L σ → Traces potL σ LeftEnd (Ioo (jun L - 1 / 100) (jun L)) (thL σ)

/-- The second piece: the exact system of the right end. -/
def RightPiece : Prop := ∀ L σ : ℝ, Range L σ → Traces (potR L) σ RightEnd (Ioo (jun L) (jun L + 1 / 100)) (thR L σ)

/-- The third piece: the distance of the angles. -/
def AnglePiece : Prop := ∀ L σ : ℝ, Range L σ → ∀ j, 1 / 4 ≤ fr j * |Real.sin (thL σ j - thR L σ j)|

/-- **The third level from the three pieces.** -/
theorem third_of_pieces (h1 : LeftPiece) (h2 : RightPiece) (h3 : AnglePiece) : ∀ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, 0.479 < Copy.lev 2 L := by
  refine ThirdTop.third_of_curve fun L hL h => ?_
  obtain ⟨σ, s1, s2, F, G, hc⟩ := exists_cut hL h
  have hR : Range L σ := ⟨hL, s1, s2⟩
  have hσ : 0 ≤ σ := by
    by_contra h4
    nlinarith [not_le.1 h4]
  exact ThirdJoin.no_pair hL hσ (by norm_num) (by unfold jun; linarith) (h1 L σ hR) (h2 L σ hR) (h3 L σ hR) hc

end LevelCrossing.ThirdFin
