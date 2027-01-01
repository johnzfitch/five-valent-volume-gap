/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the solutions of the left end, Gauss's functions, as series in `e^(-w)`.
-/
import LevelCrossing.ThirdIdent
import LevelCrossing.ThirdCorner
import PhaseRule.ConnectionGaussSing

namespace LevelCrossing.ThirdLeft

open Complex Filter Topology Set PhaseRule PhaseRule.Connection PhaseRule.LinearTest ThirdSer ThirdIdent

/-- The coefficients of the equation of the left end. -/
noncomputable def vL (n : ℕ) : ℝ := -(1 / 4) * n + 2 * ((-1) ^ n * n)

theorem vL_le (n : ℕ) : |vL n| ≤ 9 / 4 * n := by
  have hn := n.cast_nonneg (α := ℝ)
  unfold vL
  rcases neg_one_pow_eq_or ℝ n with h | h <;> rw [h, abs_le] <;> constructor <;> linarith

theorem sum_ten (d : ℕ) : 81 * ∑ i ∈ Finset.range d, ((d : ℝ) - i) * 10 ^ i = 10 * 10 ^ d - 9 * d - 10 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have h1 : ∑ i ∈ Finset.range d, (((d + 1 : ℕ) : ℝ) - i) * 10 ^ i = ∑ i ∈ Finset.range d, ((d : ℝ) - i) * 10 ^ i + ∑ i ∈ Finset.range d, (10 : ℝ) ^ i := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by push_cast; ring
    have h2 := geom_sum_eq (x := (10 : ℝ)) (by norm_num) d
    rw [h1, h2, mul_add, mul_add, ih]; push_cast; ring

theorem sized_L : Sized vL 10 := by
  refine ⟨by norm_num, by simp [vL], fun d => (vL_le d).trans ?_, fun d hd => ?_⟩
  · have h1 : (d : ℝ) ≤ 10 ^ d := by exact_mod_cast (Nat.lt_pow_self (n := d) (by norm_num : 1 < 10)).le
    linarith [d.cast_nonneg (α := ℝ)]
  · have h1 : ∑ i ∈ Finset.range d, |vL (d - i)| * 10 ^ i ≤ 9 / 4 * ∑ i ∈ Finset.range d, ((d : ℝ) - i) * 10 ^ i := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi => ?_
      have h2 := vL_le (d - i)
      rw [Nat.cast_sub (Finset.mem_range.1 hi).le] at h2
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 (by positivity)
    have h3 := sum_ten d
    refine h1.trans ?_
    rcases hd.eq_or_lt with h | h
    · subst h; norm_num
    · have h4 : (2 : ℝ) ≤ d := by exact_mod_cast h
      have h5 : (0 : ℝ) < 10 ^ d := by positivity
      nlinarith

theorem psum_L {q : ℂ} (hq : ‖q‖ < 1) : psum (fun n => (vL n : ℂ)) q = -(1 / 4) * (q / (1 - q) ^ 2) + 2 * (-q / (1 + q) ^ 2) := by
  have h1 := (hasSum_coe_mul_geometric_of_norm_lt_one hq).mul_left (-(1 / 4) : ℂ)
  have h2 := (hasSum_coe_mul_geometric_of_norm_lt_one (r := -q) (by rwa [norm_neg])).mul_left (2 : ℂ)
  rw [sub_neg_eq_add] at h2
  refine ((h1.add h2).congr_fun fun n => ?_).tsum_eq
  unfold vL
  rw [neg_pow q n]; push_cast; ring

theorem low_ten {w : ℂ} (hw : w ∈ Low 10) : 2 < (-w).re := by
  rw [low_iff (by norm_num)] at hw
  have h1 : (2 : ℝ) < Real.log 10 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have h3 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_one_lt_d9, Real.exp_one_gt_d9]
  rw [neg_re]; linarith

theorem coeff_L (z : ℂ) {w : ℂ} (hw : w ∈ Low 10) : qL (0 : ℕ) (3 / 2) (-1) 0 (z ^ 2 / 4) (-w) = z ^ 2 / 4 + psum (fun n => (vL n : ℂ)) (exp w) := by
  have h1 : ‖exp w‖ < 1 := lt_trans hw (by norm_num)
  have h2 : 1 - exp w ≠ 0 := fun h => by rw [← sub_eq_zero.1 h, norm_one] at h1; exact lt_irrefl _ h1
  have h3 : 1 + exp w ≠ 0 := fun h => by rw [show exp w = -1 by linear_combination h, norm_neg, norm_one] at h1; exact lt_irrefl _ h1
  have h0 := exp_ne_zero w
  have c1 : cosh (-w) - 1 = (1 - exp w) ^ 2 / (2 * exp w) := by rw [cosh_neg, cosh, exp_neg]; field_simp; ring
  have c2 : cosh (-w) + 1 = (1 + exp w) ^ 2 / (2 * exp w) := by rw [cosh_neg, cosh, exp_neg]; field_simp; ring
  rw [psum_L h1]
  unfold qL coeff
  rw [c1, c2]
  push_cast
  field_simp
  ring

/-- A reflected solution. -/
theorem refl_sol {Ω Ω' : Set ℂ} {q f : ℂ → ℂ} (h : Sol Ω q f) (h1 : IsOpen Ω) (h2 : IsOpen Ω') (h3 : ∀ w ∈ Ω', -w ∈ Ω) :
    Sol Ω' (fun w => q (-w)) (fun w => f (-w)) ∧ ∀ w ∈ Ω', deriv (fun w => f (-w)) w = -deriv f (-w) := by
  have d1 : ∀ w ∈ Ω', HasDerivAt (fun w => f (-w)) (-deriv f (-w)) w := fun w hw =>
    ((h.hasDerivAt h1 (h3 w hw)).comp w (hasDerivAt_neg w)).congr_deriv (by ring)
  refine ⟨Sol.of_hasDerivAt h2 d1 fun w hw => ?_, fun w hw => (d1 w hw).deriv⟩
  exact (((h.hasDerivAt' h1 (h3 w hw)).comp w (hasDerivAt_neg w)).neg).congr_deriv (by ring)

theorem sol_RH {z : ℂ} (hz : z.im ≠ 0) : LinearTest.Sol Rp (qL (0 : ℕ) (3 / 2) (-1) 0 (z ^ 2 / 4)) (fl 0 (3 / 2) (-1) z) := by
  have h := (fl_spec 0 (3 / 2) (-1) hz).1
  exact ⟨h.1, h.2⟩

theorem fl_eq {z : ℂ} (hf : Far z) (hz : z.im ≠ 0) : EqOn (fun w => fl 0 (3 / 2) (-1) z (-w)) (sol vL z) (Low 10) := by
  have hR : ∀ w ∈ Low 10, -w ∈ Rp := fun w hw => by have := low_ten hw; show 0 < (-w).re; linarith
  have hm := fl_mult 0 (3 / 2) (-1) hz
  refine ident sized_L hf hz (((refl_sol (sol_RH hz) isOpen_Rp isOpen_Low hR).1).congr_coeff fun w hw => coeff_L z hw) (fun w hw => ?_) ?_
  · have h1 := hm (-(w + 2 * Real.pi * I)) (hR _ (low_period hw))
    rw [show -(w + 2 * Real.pi * I) + 2 * Real.pi * I = -w by ring] at h1
    rw [h1, ← mul_assoc, mu, ← exp_add, show (Real.pi * I * z + Real.pi * I * -z : ℂ) = 0 by ring, exp_zero, one_mul]
  · have hu := tendsto_u
    have c1 : ContinuousAt (fun q : ℂ => (1 + q) ^ (-z - (0 : ℕ) - 1 / 2 : ℂ) * (1 - q) ^ ((0 : ℕ) + 1 / 2 : ℂ) * psum (gco 0 (3 / 2) z) (4 * q / (1 + q) ^ 2)) 0 := by
      have s1 : (1 + 0 : ℂ) ∈ slitPlane := by simp
      have s2 : (1 - 0 : ℂ) ∈ slitPlane := by simp
      have a1 : ContinuousAt (fun q : ℂ => (1 + q) ^ (-z - (0 : ℕ) - 1 / 2 : ℂ)) 0 := ContinuousAt.cpow (f := fun q : ℂ => 1 + q) (by fun_prop) continuousAt_const s1
      have a2 : ContinuousAt (fun q : ℂ => (1 - q) ^ ((0 : ℕ) + 1 / 2 : ℂ)) 0 := ContinuousAt.cpow (f := fun q : ℂ => 1 - q) (by fun_prop) continuousAt_const s2
      have a3 : ContinuousAt (fun q : ℂ => 4 * q / (1 + q) ^ 2) 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by simp)
      have a4 : ContinuousAt (psum (gco 0 (3 / 2) z)) (4 * 0 / (1 + 0) ^ 2) := ((gco_conv 0 (3 / 2) z).hasDerivAt (by simp)).continuousAt
      exact (a1.mul a2).mul (ContinuousAt.comp (g := psum (gco 0 (3 / 2) z)) a4 a3)
    have h1 := c1.tendsto.comp hu
    have h5 : psum (gco 0 (3 / 2) z) 0 = 1 := by simp [psum_zero, gco, gaussCoeff]
    simp only [add_zero, sub_zero, one_cpow, mul_zero, zero_div, one_mul, h5] at h1
    refine h1.congr' ?_
    filter_upwards [to_low (show (0 : ℝ) < 10 by norm_num)] with x hx
    have h2 : -((-x : ℝ) : ℂ) ∈ H2 := low_ten hx
    rw [(fl_spec 0 (3 / 2) (-1) hz).2 h2]
    unfold gs pf uu
    rw [neg_neg, Function.comp_apply]
    have h3 := cancel z x
    have h4 : exp (-(z / 2) * -((-x : ℝ) : ℂ)) = exp (z / 2 * ((-x : ℝ) : ℂ)) := by congr 1; ring
    rw [h4]
    generalize (1 + exp ((-x : ℝ) : ℂ)) ^ (-z - (0 : ℕ) - 1 / 2 : ℂ) = A
    generalize (1 - exp ((-x : ℝ) : ℂ)) ^ ((0 : ℕ) + 1 / 2 : ℂ) = B
    linear_combination -(A * B * psum (gco 0 (3 / 2) z) (4 * exp ((-x : ℝ) : ℂ) / (1 + exp ((-x : ℝ) : ℂ)) ^ 2)) * h3

end LevelCrossing.ThirdLeft
