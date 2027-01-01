/-
"Two Reflections at Fixed Common Spin", the quasi-mode on the right: a function of `t` as a function of the row, `y = 1 / cosh t`; its expansion in `y`.
-/
import TwoReflections.GlueNeeds
import Mathlib.Analysis.SpecialFunctions.Arcosh

namespace TwoReflections.Mode

open Set Real

/-- `tanh t` as a function of `y = 1 / cosh t`. -/
noncomputable def tn (y : ℝ) : ℝ := √(1 - y ^ 2)

/-- `t` as a function of `y = 1 / cosh t`; zero for `y ≥ 1`. -/
noncomputable def arc (y : ℝ) : ℝ := arcosh (max 1 (1 / y))

lemma tn_sq {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : tn y ^ 2 = 1 - y ^ 2 := sq_sqrt (by nlinarith)
lemma tn_nonneg (y : ℝ) : 0 ≤ tn y := sqrt_nonneg _
lemma tn_pos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : 0 < tn y := sqrt_pos.2 (by nlinarith)
lemma tn_le_one (y : ℝ) : tn y ≤ 1 := sqrt_le_one.2 (by nlinarith [sq_nonneg y])

lemma arc_nonneg (y : ℝ) : 0 ≤ arc y := arcosh_nonneg (le_max_left _ _)

lemma arc_eq {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : arc y = arcosh (1 / y) := by
  rw [arc, max_eq_right ((le_div_iff₀ h0).2 (by linarith))]

lemma arc_of_ge {y : ℝ} (h0 : 0 < y) (h1 : 1 ≤ y) : arc y = 0 := by
  rw [arc, max_eq_left ((div_le_one h0).2 h1), arcosh_zero]

lemma arc_pos {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : 0 < arc y := by
  rw [arc_eq h0 h1.le]; exact arcosh_pos ((lt_div_iff₀ h0).2 (by linarith))

lemma cosh_arc {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : cosh (arc y) = 1 / y := by
  rw [arc_eq h0 h1, cosh_arcosh ((le_div_iff₀ h0).2 (by linarith))]

lemma sqrt_aux {y : ℝ} (h0 : 0 < y) : √((1 / y) ^ 2 - 1) = tn y / y := by
  rw [tn, show (1 / y) ^ 2 - 1 = (1 - y ^ 2) / y ^ 2 by field_simp, sqrt_div' _ (by positivity), sqrt_sq h0.le]

lemma sinh_arc {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : sinh (arc y) = tn y / y := by
  rw [arc_eq h0 h1, sinh_arcosh ((le_div_iff₀ h0).2 (by linarith)), sqrt_aux h0]

lemma tanh_arc {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : tanh (arc y) = tn y := by
  rw [tanh_eq_sinh_div_cosh, sinh_arc h0 h1, cosh_arc h0 h1]
  field_simp

/-- Near the cap `t` is at most a constant times `tanh t`. -/
lemma arc_le {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : arc y ≤ tn y / y := by
  rw [← sinh_arc h0 h1]; exact self_le_sinh_iff.2 (arc_nonneg y)

/-- `e^{-t/2} ≤ y^{1/2}`. -/
lemma exp_arc {y : ℝ} (h0 : 0 < y) (h1 : y ≤ 1) : rexp (-arc y / 2) ≤ √y := by
  have h2 : rexp (-arc y) ≤ y := by
    rw [exp_neg]
    refine inv_le_of_inv_le₀ h0 ?_
    rw [← one_div, ← cosh_arc h0 h1, cosh_eq]
    have := exp_le_exp.2 (show -arc y ≤ arc y by linarith [arc_nonneg y])
    linarith
  refine le_sqrt_of_sq_le ?_
  rw [← exp_nat_mul]
  convert h2 using 2
  push_cast; ring

lemma hasDerivAt_arc {y : ℝ} (h0 : 0 < y) (h1 : y < 1) : HasDerivAt arc (-(1 / (y * tn y))) y := by
  have hT := tn_pos h0 h1
  have h2 : HasDerivAt (fun y : ℝ => 1 / y) (-(1 / y ^ 2)) y := by
    simpa [one_div] using hasDerivAt_inv h0.ne'
  have h3 := (hasDerivAt_arcosh (x := 1 / y) (mem_Ioi.2 ((lt_div_iff₀ h0).2 (by linarith)))).comp y h2
  rw [sqrt_aux h0] at h3
  have h4 : HasDerivAt (arcosh ∘ fun y : ℝ => 1 / y) (-(1 / (y * tn y))) y := by
    convert h3 using 1
    field_simp
  refine h4.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds h0 h1] with z hz
  exact arc_eq hz.1 hz.2.le

lemma hasDerivAt_rate {y : ℝ} (h0 : 0 < y) (h1 : y < 1) :
    HasDerivAt (fun y => -(1 / (y * tn y))) ((1 - 2 * y ^ 2) / (y ^ 2 * tn y ^ 3)) y := by
  have hT := tn_pos h0 h1
  have h2 : HasDerivAt tn (-y / tn y) y := by
    have h3 : HasDerivAt (fun y : ℝ => 1 - y ^ 2) (-(2 * y)) y := by simpa using (hasDerivAt_pow 2 y).const_sub 1
    have h4 : HasDerivAt tn (-(2 * y) / (2 * tn y)) y := h3.sqrt (by nlinarith)
    convert h4 using 1
    field_simp
  have h5 := (((hasDerivAt_id y).mul h2).inv (mul_pos h0 hT).ne').neg
  have h6 := tn_sq h0 h1.le
  have h7 : HasDerivAt (fun y => -(1 / (y * tn y))) (-(-(1 * tn y + y * (-y / tn y)) / (y * tn y) ^ 2)) y := by
    simp only [one_div]
    exact h5
  convert h7 using 1
  rw [div_eq_iff (by positivity)]
  field_simp
  linear_combination (-1 : ℝ) * h6

section Taylor

variable {a a' a'' : ℝ → ℂ} {K : ℝ}

/-- The expansion on an interval on which the second derivative is bounded. -/
lemma taylor {f f' f'' : ℝ → ℂ} {y h B : ℝ} (hh : 0 ≤ h) (h1 : ∀ z ∈ Icc (y - h) (y + h), HasDerivAt f (f' z) z)
    (h2 : ∀ z ∈ Icc (y - h) (y + h), HasDerivAt f' (f'' z) z) (h3 : ∀ z ∈ Icc (y - h) (y + h), ‖f'' z‖ ≤ B) {z : ℝ} (hz : z ∈ Icc (y - h) (y + h)) :
    ‖f z - f y - (z - y) • f' y‖ ≤ B * h ^ 2 := by
  have hy : y ∈ Icc (y - h) (y + h) := ⟨by linarith, by linarith⟩
  have hB : 0 ≤ B := (norm_nonneg _).trans (h3 y hy)
  have hc : Convex ℝ (Icc (y - h) (y + h)) := convex_Icc _ _
  have habs : ∀ z ∈ Icc (y - h) (y + h), ‖z - y‖ ≤ h := fun z hz => abs_le.2 ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have h4 : ∀ z ∈ Icc (y - h) (y + h), ‖f' z - f' y‖ ≤ B * h := fun z hz =>
    (hc.norm_image_sub_le_of_norm_hasDerivWithin_le (fun x hx => (h2 x hx).hasDerivWithinAt) h3 hy hz).trans
      (mul_le_mul_of_nonneg_left (habs z hz) hB)
  have h5 : ∀ x ∈ Icc (y - h) (y + h), HasDerivWithinAt (fun x => f x - x • f' y) (f' x - f' y) (Icc (y - h) (y + h)) x := fun x hx => by
    have h6 : HasDerivAt (fun x : ℝ => x • f' y) ((1 : ℝ) • f' y) x := (hasDerivAt_id x).smul_const _
    rw [one_smul] at h6
    exact ((h1 x hx).sub h6).hasDerivWithinAt
  have h6 := hc.norm_image_sub_le_of_norm_hasDerivWithin_le h5 h4 hy hz
  have h7 : f z - f y - (z - y) • f' y = f z - z • f' y - (f y - y • f' y) := by rw [sub_smul]; ring
  rw [h7]
  refine h6.trans ((mul_le_mul_of_nonneg_left (habs z hz) (by positivity)).trans_eq (by ring))

/-- The value one half step away from the row `N = y M`, `h = 1 / (2 M)`. -/
theorem arc_taylor (hK : 0 ≤ K) (h1 : ∀ t > 0, HasDerivAt a (a' t) t) (h2 : ∀ t > 0, HasDerivAt a' (a'' t) t) (b1 : ∀ t > 0, ‖a' t‖ ≤ K)
    (b2 : ∀ t > 0, ‖a'' t‖ ≤ K) {y h : ℝ} (hh : 0 < h) (hy : 2 * h ≤ y) (hy1 : y < 1) (hT : 8 * h ≤ tn y ^ 2) {z : ℝ} (hz : z ∈ Icc (y - h) (y + h)) :
    ‖a (arc z) - a (arc y) - ((y - z) / (y * tn y)) • a' (arc y)‖ ≤ 64 * K / (y ^ 2 * tn y ^ 3) * h ^ 2 := by
  have h0 : 0 < y := by linarith
  have hT0 := tn_pos h0 hy1
  have hT2 := tn_sq h0 hy1.le
  have hz' : ∀ z ∈ Icc (y - h) (y + h), y / 2 ≤ z ∧ z < 1 ∧ tn y / 2 ≤ tn z := fun z hz => by
    have h3 : y / 2 ≤ z := by linarith [hz.1]
    have h4 : z < 1 := by nlinarith [hz.2]
    refine ⟨h3, h4, ?_⟩
    rw [tn, tn, ← sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num), ← sqrt_div' _ (by norm_num)]
    refine sqrt_le_sqrt ?_
    have h5 : z ^ 2 ≤ (y + h) ^ 2 := pow_le_pow_left₀ (by linarith) hz.2 2
    nlinarith
  have hpos : ∀ z ∈ Icc (y - h) (y + h), 0 < z := fun z hz => by linarith [(hz' z hz).1]
  have key := taylor (f := fun z => a (arc z)) (f' := fun z => (-(1 / (z * tn z))) • a' (arc z))
    (f'' := fun z => (-(1 / (z * tn z))) • ((-(1 / (z * tn z))) • a'' (arc z)) + ((1 - 2 * z ^ 2) / (z ^ 2 * tn z ^ 3)) • a' (arc z))
    (B := 64 * K / (y ^ 2 * tn y ^ 3)) (y := y) hh.le (fun z hz => ?_) (fun z hz => ?_) (fun z hz => ?_) hz
  · convert key using 2
    rw [smul_smul]
    congr 2
    ring
  · exact (h1 _ (arc_pos (hpos z hz) (hz' z hz).2.1)).scomp z (hasDerivAt_arc (hpos z hz) (hz' z hz).2.1)
  · exact (hasDerivAt_rate (hpos z hz) (hz' z hz).2.1).smul
      ((h2 _ (arc_pos (hpos z hz) (hz' z hz).2.1)).scomp z (hasDerivAt_arc (hpos z hz) (hz' z hz).2.1))
  · obtain ⟨h3, h4, h5⟩ := hz' z hz
    have hz0 := hpos z hz
    have hTz := tn_pos hz0 h4
    have hpz := arc_pos hz0 h4
    have h6 : ‖(-(1 / (z * tn z))) • ((-(1 / (z * tn z))) • a'' (arc z))‖ ≤ 1 / (z ^ 2 * tn z ^ 3) * K := by
      rw [smul_smul, norm_smul, neg_mul_neg]
      refine mul_le_mul ?_ (b2 _ hpz) (norm_nonneg _) (by positivity)
      rw [Real.norm_of_nonneg (by positivity), div_mul_div_comm, one_mul]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : tn z ^ 3 ≤ tn z ^ 2 := pow_le_pow_of_le_one hTz.le (tn_le_one z) (by norm_num)
      nlinarith [sq_nonneg z, pow_pos hz0 2]
    have h7 : ‖((1 - 2 * z ^ 2) / (z ^ 2 * tn z ^ 3)) • a' (arc z)‖ ≤ 1 / (z ^ 2 * tn z ^ 3) * K := by
      rw [norm_smul]
      refine mul_le_mul ?_ (b1 _ hpz) (norm_nonneg _) (by positivity)
      rw [norm_div, Real.norm_of_nonneg (show 0 ≤ z ^ 2 * tn z ^ 3 by positivity)]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> nlinarith
    refine (norm_add_le _ _).trans ((add_le_add h6 h7).trans ?_)
    have h8 : (y / 2) ^ 2 * (tn y / 2) ^ 3 ≤ z ^ 2 * tn z ^ 3 :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) h3 2) (pow_le_pow_left₀ (by positivity) h5 3) (by positivity) (by positivity)
    have h9 := one_div_le_one_div_of_le (show 0 < (y / 2) ^ 2 * (tn y / 2) ^ 3 by positivity) h8
    calc _ = 2 * K * (1 / (z ^ 2 * tn z ^ 3)) := by ring
      _ ≤ 2 * K * (1 / ((y / 2) ^ 2 * (tn y / 2) ^ 3)) := by gcongr
      _ = _ := by field_simp; ring

end Taylor

end TwoReflections.Mode
