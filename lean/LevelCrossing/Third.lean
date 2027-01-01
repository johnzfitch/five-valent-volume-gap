/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: only two levels lie below `0.479` in the small interval for the length. This follows from three pieces
(`LevelCrossing/ThirdFin.lean`): the exact systems of the two ends (`ThirdLeftK.lean`, `ThirdRightK.lean`) and the distance of their angles (`ThirdAngle.lean`).
`LevelCrossing/CROSSING.md` describes the proof.
-/
import LevelCrossing.Final
import LevelCrossing.ThirdAngle
import LevelCrossing.ThirdLeftK
import LevelCrossing.ThirdRightK

namespace LevelCrossing.Third

open Set Copy

/-- The third level is above `0.479`. -/
theorem third_level : ∀ L ∈ Ioo (11.35253539877367 : ℝ) 11.35253539877368, 0.479 < lev 2 L :=
  ThirdFin.third_of_pieces ThirdLeftK.left_piece ThirdRightK.right_piece ThirdAngle.angle_piece

end LevelCrossing.Third
