/-
The left end, part 29: the potential in the variable `z = e^{-s}` as an analytic function with values in the continuous functions of `t`, and the operators
on these functions that occur in the equation of a pair.
-/
import PrescribedMean.LeftOde
import PrescribedMean.LeftDom
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Units

namespace PrescribedMean.LeftPotAna

open MeasureTheory Set Filter Topology LeftDom

/-- The continuous functions on `[0, π]`. -/
abbrev Ct : Type := C(Icc (0 : ℝ) Real.pi, ℝ)

noncomputable def cs : Ct := ⟨fun t => Real.cos t, by fun_prop⟩

noncomputable def sn : Ct := ⟨fun t => Real.sin t, by fun_prop⟩

/-- `1 + z² - 2 ε z cos t`. -/
noncomputable def dz (ε z : ℝ) : Ct := (1 + z ^ 2) • (1 : Ct) - (2 * ε * z) • cs

theorem dz_apply (ε z : ℝ) (t : Icc (0 : ℝ) Real.pi) : dz ε z t = 1 + z ^ 2 - 2 * ε * z * Real.cos t := by
  simp [dz, cs]

theorem dz_pos {ε z : ℝ} (hε : |ε| = 1) (hz : |z| < 1) (t : Icc (0 : ℝ) Real.pi) : 0 < dz ε z t := by
  rw [dz_apply]
  have h1 : |ε * z * Real.cos t| ≤ |z| := by
    rw [abs_mul, abs_mul, hε, one_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have h2 := (abs_le.1 h1).2
  have h3 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
  nlinarith [sq_pos_of_pos (sub_pos.2 hz)]

theorem dz_unit {ε z : ℝ} (hε : |ε| = 1) (hz : |z| < 1) : IsUnit (dz ε z ^ 2) :=
  ((ContinuousMap.isUnit_iff_forall_ne_zero _).2 fun t => (dz_pos hε hz t).ne').pow 2

theorem csm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : ℝ) {f : ℝ → E} {z : ℝ} (hf : AnalyticAt ℝ f z) : AnalyticAt ℝ (fun z => c • f z) z :=
  (analyticAt_const (v := c)).smul hf

theorem dz_ana (ε z : ℝ) : AnalyticAt ℝ (dz ε) z := by
  have h1 : AnalyticAt ℝ (fun z : ℝ => 1 + z ^ 2) z := analyticAt_const.add (analyticAt_id.pow 2)
  have h2 : AnalyticAt ℝ (fun z : ℝ => 2 * ε * z) z := analyticAt_const.mul analyticAt_id
  exact (h1.smul analyticAt_const).sub (h2.smul analyticAt_const)

theorem inv_ana {ε z : ℝ} (hε : |ε| = 1) (hz : |z| < 1) : AnalyticAt ℝ (fun z => Ring.inverse (dz ε z ^ 2)) z := by
  obtain ⟨U, hU⟩ := dz_unit hε hz
  have h4 : AnalyticAt ℝ Ring.inverse (dz ε z ^ 2) := by rw [← hU]; exact analyticAt_inverse U
  have h5 : AnalyticAt ℝ (fun z => dz ε z ^ 2) z := (dz_ana ε z).pow 2
  exact AnalyticAt.comp_of_eq h4 h5 rfl

theorem inv_apply {ε z : ℝ} (hε : |ε| = 1) (hz : |z| < 1) (t : Icc (0 : ℝ) Real.pi) : Ring.inverse (dz ε z ^ 2) t = 1 / dz ε z t ^ 2 := by
  have h1 := congrArg (fun f : Ct => f t) (Ring.inverse_mul_cancel _ (dz_unit hε hz))
  simp only [ContinuousMap.mul_apply, ContinuousMap.pow_apply, ContinuousMap.one_apply] at h1
  rw [eq_div_iff (pow_pos (dz_pos hε hz t) 2).ne']; exact h1

/-- `V / z` as a function of `z`. -/
noncomputable def wz (m n z : ℝ) : Ct :=
  (1 - z ^ 2) • (sn * ((1 - 4 * m ^ 2) • Ring.inverse (dz 1 z ^ 2) + (4 * n ^ 2 - 1) • Ring.inverse (dz (-1) z ^ 2)))

theorem wz_ana (m n : ℝ) {z : ℝ} (hz : |z| < 1) : AnalyticAt ℝ (wz m n) z := by
  have h1 : AnalyticAt ℝ (fun z : ℝ => 1 - z ^ 2) z := analyticAt_const.sub (analyticAt_id.pow 2)
  have a1 : AnalyticAt ℝ (fun z : ℝ => (1 - 4 * m ^ 2) • Ring.inverse (dz 1 z ^ 2)) z := csm _ (inv_ana (by exact abs_one) hz)
  have a2 : AnalyticAt ℝ (fun z : ℝ => (4 * n ^ 2 - 1) • Ring.inverse (dz (-1) z ^ 2)) z := csm _ (inv_ana (by rw [abs_neg, abs_one]) hz)
  exact h1.smul (analyticAt_const.mul (a1.add a2))

theorem exp_lt {s : ℝ} (hs : 0 < s) : |Real.exp (-s)| < 1 := by rw [abs_of_pos (Real.exp_pos _)]; exact (Real.exp_lt_exp.2 (by linarith : -s < 0)).trans_eq Real.exp_zero

theorem wz_apply (m n : ℝ) {s : ℝ} (hs : 0 < s) (t : Icc (0 : ℝ) Real.pi) : Real.exp (-s) * wz m n (Real.exp (-s)) t = V m n (s, t) := by
  have hz := exp_lt hs
  set z := Real.exp (-s) with hzd
  have hz0 : 0 < z := Real.exp_pos _
  have h1 := dz_pos (ε := 1) abs_one hz t
  have h2 := dz_pos (ε := -1) (by rw [abs_neg, abs_one]) hz t
  have e : Real.exp s = z⁻¹ := by rw [hzd, Real.exp_neg, inv_inv]
  simp only [wz, ContinuousMap.smul_apply, ContinuousMap.mul_apply, ContinuousMap.add_apply, inv_apply (ε := 1) abs_one hz, inv_apply (ε := -1) (by rw [abs_neg, abs_one]) hz,
    smul_eq_mul, V, HalfStrip.potential]
  have c1 : Real.cosh s - Real.cos t = dz 1 z t / (2 * z) := by rw [Real.cosh_eq, e, ← hzd, dz_apply]; field_simp
  have c2 : Real.cosh s + Real.cos t = dz (-1) z t / (2 * z) := by rw [Real.cosh_eq, e, ← hzd, dz_apply]; field_simp; ring
  have c3 : Real.sinh s = (1 - z ^ 2) / (2 * z) := by rw [Real.sinh_eq, e, ← hzd]; field_simp
  rw [c1, c2, c3, show sn t = Real.sin t from rfl]
  field_simp; ring

/-! ### The integrals -/

/-- The integral from `0` to `t`. -/
noncomputable def it (v : Ct) (t : ℝ) : ℝ := ∫ x in (0 : ℝ)..t, IccExtend Real.pi_pos.le v x

theorem ext_cont (v : Ct) : Continuous (IccExtend Real.pi_pos.le v) := v.continuous.Icc_extend'

theorem it_cont (v : Ct) : Continuous (it v) := intervalIntegral.continuous_primitive (fun a b => (ext_cont v).intervalIntegrable a b) 0

theorem it_bd (v : Ct) {t : ℝ} (ht : t ∈ Icc 0 Real.pi) : |it v t| ≤ Real.pi * ‖v‖ := by
  have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t) (C := ‖v‖) (f := IccExtend Real.pi_pos.le v) fun x _ => v.norm_coe_le_norm _
  rw [sub_zero, abs_of_nonneg ht.1, Real.norm_eq_abs, mul_comm] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _))

theorem it_add (v w : Ct) (t : ℝ) : it (v + w) t = it v t + it w t :=
  intervalIntegral.integral_add ((ext_cont v).intervalIntegrable _ _) ((ext_cont w).intervalIntegrable _ _)

theorem it_smul (c : ℝ) (v : Ct) (t : ℝ) : it (c • v) t = c * it v t := intervalIntegral.integral_const_mul _ _

/-- The integral over `[0, π]`. -/
noncomputable def i0 : Ct →L[ℝ] ℝ :=
  LinearMap.mkContinuous ⟨⟨fun v => it v Real.pi, fun v w => it_add v w _⟩, fun c v => it_smul c v _⟩ Real.pi fun v => it_bd v pi_mem

theorem i0_apply (v : Ct) : i0 v = it v Real.pi := rfl

/-- The primitive minus the linear function with the same end values. -/
noncomputable def sg : Ct →L[ℝ] Ct :=
  LinearMap.mkContinuous ⟨⟨fun v => ⟨fun t => it v t - t / Real.pi * it v Real.pi, by have := it_cont v; fun_prop⟩, fun v w => by
      ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.add_apply, it_add]; ring⟩, fun c v => by
      ext t; simp only [ContinuousMap.coe_mk, ContinuousMap.smul_apply, it_smul, RingHom.id_apply, smul_eq_mul]; ring⟩ (2 * Real.pi) fun v => by
    have hpi := Real.pi_pos
    refine (ContinuousMap.norm_le _ (by positivity)).2 fun t => ?_
    change |it v t - t / Real.pi * it v Real.pi| ≤ _
    have h1 := it_bd v t.2
    have h2 := it_bd v pi_mem
    have h3 : |(t : ℝ) / Real.pi| ≤ 1 := by rw [abs_of_nonneg (div_nonneg t.2.1 hpi.le), div_le_one hpi]; exact t.2.2
    calc _ ≤ |it v t| + |(t : ℝ) / Real.pi| * |it v Real.pi| := by rw [← abs_mul]; exact abs_sub _ _
      _ ≤ Real.pi * ‖v‖ + 1 * (Real.pi * ‖v‖) := add_le_add h1 (mul_le_mul h3 h2 (abs_nonneg _) zero_le_one)
      _ = _ := by ring

theorem sg_apply (v : Ct) (t : Icc (0 : ℝ) Real.pi) : sg v t = it v t - t / Real.pi * it v Real.pi := rfl

/-- The coefficient of the equation. -/
noncomputable def bz (m n z : ℝ) : Ct →L[ℝ] Ct := (1 / 2 : ℝ) • (sg ∘L ContinuousLinearMap.mul ℝ Ct (wz m n z))

theorem comp_ana {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A] (S : A →L[ℝ] A) {f : ℝ → A} {z : ℝ} (hf : AnalyticAt ℝ f z) :
    AnalyticAt ℝ (fun z => S ∘L ContinuousLinearMap.mul ℝ A (f z)) z := by
  have h1 : AnalyticAt ℝ (fun z => ContinuousLinearMap.mul ℝ A (f z)) z := ((ContinuousLinearMap.mul ℝ A).analyticAt _).comp hf
  exact ((ContinuousLinearMap.compL ℝ A A A S).analyticAt _).comp h1

theorem bz_ana (m n : ℝ) {z : ℝ} (hz : |z| < 1) : AnalyticAt ℝ (bz m n) z :=
  csm (1 / 2) (comp_ana sg (wz_ana m n hz))

theorem bz_apply (m n z : ℝ) (v : Ct) : bz m n z v = (1 / 2 : ℝ) • sg (wz m n z * v) := rfl

end PrescribedMean.LeftPotAna
