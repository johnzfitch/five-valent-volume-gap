/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: the runs with the whole bidisc of parameters.
The numbers were computed with exact integers by a script; the kernel repeats the whole computation.
-/
import LevelCrossing.Param

namespace LevelCrossing.Loc

open Ball ThreeSpin.Sh

set_option maxRecDepth 100000 in
theorem wide1 : fN (2 ^ 60) (fun W => quotE W 26 0 44 ⟨42181452542284797, 92789077871843023, 9007199254740994⟩ ⟨13534937682678, 0, 1099511627778⟩
    (tst 0 0 0 0 (10 * 2 ^ 60) (1200 * 2 ^ 60))) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem wide2 : fN (2 ^ 60) (fun W => quotE W 26 0 44 ⟨645202139786753865, 92789077871843023, 9007199254740994⟩ ⟨13534937682678, 0, 1099511627778⟩
    (tst 0 0 0 0 (33 * 2 ^ 60) (150 * 2 ^ 60))) = true := by
  decide +kernel

end LevelCrossing.Loc
