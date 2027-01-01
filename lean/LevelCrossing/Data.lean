/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: the values and slopes of the four functions at the approximate crossing.
The numbers were computed with exact integers by a script; the kernel repeats the whole computation.
-/
import LevelCrossing.Wide
import LevelCrossing.Run1c
import LevelCrossing.Run1x
import LevelCrossing.Run1y
import LevelCrossing.Run2c
import LevelCrossing.Run2x
import LevelCrossing.Run2y

namespace LevelCrossing.Loc

open Ball ThreeSpin.Sh Bi Complex

set_option exponentiation.threshold 400

/-- the centre: `E` for the two branches, and `ρ` -/
noncomputable def e1 : ℝ × ℝ :=
  (85925136362679902308404141229755053021455163847784997758201794368805835752852441634704183135945116798342817 / 2 ^ 360,
    189014689835846411754959541036041936129489055780201494832583257497650738442087396504947435304850598461793778 / 2 ^ 360)
noncomputable def e2 : ℝ × ℝ :=
  (1314299970753609731853090306378360529275137159239710108719237777774783432871447467411758232948656088459820401 / 2 ^ 360,
    189014689835846411754959541036041936129489055780201494832583257497650738442087396504947435304850598461793778 / 2 ^ 360)
noncomputable def rc : ℝ × ℝ :=
  (27571154997061619725852013047810569415658958219473013514989861955989501207800714604640592159951981523833 / 2 ^ 360, 0)

noncomputable def c11 : ℂ :=
  ⟨(0 : ℤ) / 2 ^ 360,
    (12370792163494268360256728967114126314082004649597488311516308686979183341180229547045817493966114749140697088 : ℤ) / 2 ^ 360⟩
noncomputable def a11 : ℂ := ⟨-8800116843047397199 / 2 ^ 64, 5665946092665298022 / 2 ^ 64⟩
noncomputable def b11 : ℂ := ⟨-385101370889900 / 2 ^ 64, 82649657303346 / 2 ^ 64⟩
noncomputable def c12 : ℂ :=
  ⟨(0 : ℤ) / 2 ^ 360,
    (15726054071317203004753798607112912494339766440249668110006333095650570525921266529122720849123815339109384192 : ℤ) / 2 ^ 360⟩
noncomputable def a12 : ℂ := ⟨-7077233977948528902 / 2 ^ 64, 4780326877497310620 / 2 ^ 64⟩
noncomputable def b12 : ℂ := ⟨17526014443755173 / 2 ^ 64, -27631984573493853 / 2 ^ 64⟩
noncomputable def c21 : ℂ :=
  ⟨(0 : ℤ) / 2 ^ 360,
    (-42953008337821809142323069959700441593990127096309073518195316217439525532177165228278768603065791787070128128 : ℤ) / 2 ^ 360⟩
noncomputable def a21 : ℂ := ⟨33808057029310534500 / 2 ^ 64, -2418757205743137517 / 2 ^ 64⟩
noncomputable def b21 : ℂ := ⟨-861556369053129 / 2 ^ 64, 290996420956206 / 2 ^ 64⟩
noncomputable def c22 : ℂ :=
  ⟨(0 : ℤ) / 2 ^ 360,
    (1232030106550557752652283853611639404532697862983132976141875382297259791356109784034551512377028188999516160 : ℤ) / 2 ^ 360⟩
noncomputable def a22 : ℂ := ⟨917112276847522697 / 2 ^ 64, -65613489570101978 / 2 ^ 64⟩
noncomputable def b22 : ℂ := ⟨-23359064028139 / 2 ^ 64, 7720467414775 / 2 ^ 64⟩

theorem hr1 : 0.00001 ≤ rc.1 := by norm_num [rc]

theorem h1 : 0.031 ≤ e1.1 := by norm_num [e1]
theorem w1 : (∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Ok ((e1.1 + e1.2 * I) + x / 2 ^ 7) (rc.1 + y / 2 ^ 20)) ∧ Sep (sc g1 e1 rc) (10 : ℕ) ∧ Sep (sc g2 e1 rc) (1200 : ℕ) :=
  wide h1 hr1 (by norm_num [e1, abs_le]) (by norm_num [e1, abs_le]) (by norm_num [rc, abs_le]) wide1

theorem k11 : Cert (sc g1 e1 rc) 10 (1 / 2 ^ 100) (1 / 2 ^ 42) c11 a11 b11 := by
  have h0 := (point (x := 0) (y := 0) h1 hr1 (by norm_num) (by norm_num) (by norm_num [e1]) (by norm_num [e1]) (by norm_num [rc]) run1c).1
  have hx := (point (x := 1 / 2 ^ 56) (y := 0) h1 hr1 (by norm_num [abs_le]) (by norm_num) (by norm_num [e1]) (by norm_num [e1]) (by norm_num [rc]) run1x).1
  have hy := (point (x := 0) (y := 1 / 2 ^ 56) h1 hr1 (by norm_num) (by norm_num [abs_le]) (by norm_num [e1]) (by norm_num [e1]) (by norm_num [rc]) run1y).1
  push_cast at h0 hx hy
  refine cert_of (ε := 1 / 2 ^ 100) (τ := 2 / 2 ^ 120) (by simpa using w1.2.1) (by rw [c11]; push_cast; refine h0.trans ?_; norm_num) (by refine hx.trans ?_; norm_num)
    (by refine hy.trans ?_; norm_num) (slope_le ?_) (slope_le ?_)
    (by norm_num)
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]

theorem k12 : Cert (sc g2 e1 rc) 1200 (1 / 2 ^ 88) (1 / 2 ^ 30) c12 a12 b12 := by
  have h0 := (point (x := 0) (y := 0) h1 hr1 (by norm_num) (by norm_num) (by norm_num [e1]) (by norm_num [e1]) (by norm_num [rc]) run1c).2
  have hx := (point (x := 1 / 2 ^ 56) (y := 0) h1 hr1 (by norm_num [abs_le]) (by norm_num) (by norm_num [e1]) (by norm_num [e1]) (by norm_num [rc]) run1x).2
  have hy := (point (x := 0) (y := 1 / 2 ^ 56) h1 hr1 (by norm_num) (by norm_num [abs_le]) (by norm_num [e1]) (by norm_num [e1]) (by norm_num [rc]) run1y).2
  push_cast at h0 hx hy
  refine cert_of (ε := 1 / 2 ^ 88) (τ := 2 / 2 ^ 120) (by simpa using w1.2.2) (by rw [c12]; push_cast; refine h0.trans ?_; norm_num) (by refine hx.trans ?_; norm_num)
    (by refine hy.trans ?_; norm_num) (slope_le ?_) (slope_le ?_)
    (by norm_num)
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]

theorem h2 : 0.031 ≤ e2.1 := by norm_num [e2]
theorem w2 : (∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Ok ((e2.1 + e2.2 * I) + x / 2 ^ 7) (rc.1 + y / 2 ^ 20)) ∧ Sep (sc g1 e2 rc) (33 : ℕ) ∧ Sep (sc g2 e2 rc) (150 : ℕ) :=
  wide h2 hr1 (by norm_num [e2, abs_le]) (by norm_num [e2, abs_le]) (by norm_num [rc, abs_le]) wide2

theorem k21 : Cert (sc g1 e2 rc) 33 (1 / 2 ^ 100) (1 / 2 ^ 41) c21 a21 b21 := by
  have h0 := (point (x := 0) (y := 0) h2 hr1 (by norm_num) (by norm_num) (by norm_num [e2]) (by norm_num [e2]) (by norm_num [rc]) run2c).1
  have hx := (point (x := 1 / 2 ^ 56) (y := 0) h2 hr1 (by norm_num [abs_le]) (by norm_num) (by norm_num [e2]) (by norm_num [e2]) (by norm_num [rc]) run2x).1
  have hy := (point (x := 0) (y := 1 / 2 ^ 56) h2 hr1 (by norm_num) (by norm_num [abs_le]) (by norm_num [e2]) (by norm_num [e2]) (by norm_num [rc]) run2y).1
  push_cast at h0 hx hy
  refine cert_of (ε := 1 / 2 ^ 100) (τ := 2 / 2 ^ 120) (by simpa using w2.2.1) (by rw [c21]; push_cast; refine h0.trans ?_; norm_num) (by refine hx.trans ?_; norm_num)
    (by refine hy.trans ?_; norm_num) (slope_le ?_) (slope_le ?_)
    (by norm_num)
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]

theorem k22 : Cert (sc g2 e2 rc) 150 (1 / 2 ^ 100) (1 / 2 ^ 39) c22 a22 b22 := by
  have h0 := (point (x := 0) (y := 0) h2 hr1 (by norm_num) (by norm_num) (by norm_num [e2]) (by norm_num [e2]) (by norm_num [rc]) run2c).2
  have hx := (point (x := 1 / 2 ^ 56) (y := 0) h2 hr1 (by norm_num [abs_le]) (by norm_num) (by norm_num [e2]) (by norm_num [e2]) (by norm_num [rc]) run2x).2
  have hy := (point (x := 0) (y := 1 / 2 ^ 56) h2 hr1 (by norm_num) (by norm_num [abs_le]) (by norm_num [e2]) (by norm_num [e2]) (by norm_num [rc]) run2y).2
  push_cast at h0 hx hy
  refine cert_of (ε := 1 / 2 ^ 100) (τ := 2 / 2 ^ 120) (by simpa using w2.2.2) (by rw [c22]; push_cast; refine h0.trans ?_; norm_num) (by refine hx.trans ?_; norm_num)
    (by refine hy.trans ?_; norm_num) (slope_le ?_) (slope_le ?_)
    (by norm_num)
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]
  · norm_num [abs_le, abs_of_nonneg, abs_of_nonpos]

end LevelCrossing.Loc
