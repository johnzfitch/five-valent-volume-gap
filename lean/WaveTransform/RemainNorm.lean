/-
Theorem 8.1, part 4: the norm of `K_Y`; from the quadratic form of `B_Y` to the two limits of the statement.
-/
import WaveTransform.RemainLimit

namespace WaveTransform.RLim

open Set Filter Topology MeasureTheory PrescribedMean RKer RRank

variable {d : ℝ}

theorem min_int {c : ℝ} (hc : 0 < c) {x : ℝ} (hx : 0 < x) : ∫ x' in Ioi (0 : ℝ), Real.exp (-(c * x')) * min x x' = (1 - Real.exp (-(c * x))) / c ^ 2 := by
  have hu : Ioi (0 : ℝ) = Ioc 0 x ∪ Ioi x := (Ioc_union_Ioi_eq_Ioi hx.le).symm
  have i1 : IntegrableOn (fun x' => Real.exp (-(c * x')) * min x x') (Ioc 0 x) := (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  have e2 : EqOn (fun x' => Real.exp (-(c * x')) * min x x') (fun x' => Real.exp (-(c * x')) * x) (Ioi x) := fun x' h => by simp only [min_eq_left (le_of_lt (mem_Ioi.1 h))]
  have i2 : IntegrableOn (fun x' => Real.exp (-(c * x')) * min x x') (Ioi x) := IntegrableOn.congr_fun ((int_exp_on hc x).mul_const x) e2.symm measurableSet_Ioi
  rw [hu, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi i1 i2, setIntegral_congr_fun measurableSet_Ioi e2, integral_mul_const, int_exp hc]
  have e1 : ∫ x' in Ioc 0 x, Real.exp (-(c * x')) * min x x' = ∫ x' in (0 : ℝ)..x, Real.exp (-(c * x')) * x' := by
    rw [intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun x' h => by simp only [min_eq_right h.2]
  have hd : ∀ x' ∈ uIcc 0 x, HasDerivAt (fun x' => -(x' / c + 1 / c ^ 2) * Real.exp (-(c * x'))) (Real.exp (-(c * x')) * x') x' := fun x' _ => by
    have h1 : HasDerivAt (fun x' => Real.exp (-(c * x'))) (Real.exp (-(c * x')) * (-c)) x' := by
      have := ((hasDerivAt_id x').const_mul c).neg.exp; simpa using this
    have h2 : HasDerivAt (fun x' : ℝ => -(x' / c + 1 / c ^ 2)) (-(1 / c)) x' := (((hasDerivAt_id x').div_const c).add_const _).neg
    refine (h2.mul h1).congr_deriv ?_
    field_simp; ring
  rw [e1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun x' => Real.exp (-(c * x')) * x').intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero, zero_div]
  field_simp; ring

theorem ev_Sm (hd : 0 < d) : inner ℝ (ev hd) (Sm hd (ev hd)) = 1 / (16 * d ^ 3) := by
  have hi := quad_int hd (f := fun x x' => min x x') (by fun_prop) (C := 1) (fun x hx x' hx' => by
    rw [abs_of_pos (lt_min hx hx')]; linarith [min_le_left x x']) (ev hd) (ev hd)
  rw [inner_Sm, integral_prod _ hi]
  have h2 : (0 : ℝ) < 2 * d := by linarith
  have e : ∀ᵐ x ∂mu, ∫ x', Real.exp (-(d * x)) * ev hd x * (Real.exp (-(d * x')) * ev hd x') * min x x' ∂mu = (Real.exp (-(2 * d * x)) - Real.exp (-(4 * d * x))) / (2 * d) ^ 2 := by
    filter_upwards [ev_ae hd, ae_restrict_mem measurableSet_Ioi] with x hx h0
    have : ∫ x', Real.exp (-(d * x)) * ev hd x * (Real.exp (-(d * x')) * ev hd x') * min x x' ∂mu = Real.exp (-(2 * d * x)) * ∫ x' in Ioi (0 : ℝ), Real.exp (-(2 * d * x')) * min x x' := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ev_ae hd] with x' hx'
      rw [hx, hx', ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← mul_assoc, ← Real.exp_add]; congr 2; ring
    rw [this, min_int h2 h0, mul_div_assoc', mul_sub, ← Real.exp_add, mul_one]; congr 4; ring
  rw [integral_congr_ae e, integral_div, integral_sub (int_exp_on h2 0) (int_exp_on (by linarith) 0), int_exp h2, int_exp (by linarith)]
  simp only [mul_zero, neg_zero, Real.exp_zero]; field_simp; ring

theorem KY_norm (hd : 0 < d) (M : ℝ) : Tendsto (fun Y => 2 * d * ‖KY hd M Y‖ - (Y + 1 / (4 * d) - M)) atTop (𝓝 0) := by
  have he := ev_sq hd
  have h0 : ev hd ≠ 0 := fun h => by
    rw [h, norm_zero] at he
    have : 0 < 1 / (2 * d) := by positivity
    linarith [he]
  have := (rank_one (ev hd) h0 (Sm hd) (Sm_symm hd) (KY hd M) (M := M) (KY_apply hd M)).const_mul (2 * d)
  rw [mul_zero] at this
  refine this.congr fun Y => ?_
  rw [he, ev_Sm]; field_simp; ring

/-- The two limits, from the quadratic forms on a dense set. -/
theorem limits (hd : 0 < d) {A : ℝ} (hA : A ≠ 0) (M : ℝ) (B : ℝ → X →L[ℝ] X) {Y₀ : ℝ} (hB : ∀ Y ≥ Y₀, (B Y : X →ₗ[ℝ] X).IsSymmetric) {D : Set X} (hD : Dense D) {ε : ℝ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (h : ∀ Y ≥ Y₀, ∀ h ∈ D, |Real.exp (2 * d * Y) * inner ℝ h (B Y h) - A ^ 2 / (8 * d ^ 2) * inner ℝ h (KY hd M Y h)| ≤ ε Y * ‖h‖ ^ 2) :
    Tendsto (fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y‖) atTop (𝓝 0) ∧
      Tendsto (fun Y => Real.exp (2 * d * Y) * ‖B Y‖ * (16 * d ^ 3 / A ^ 2) - (Y + 1 / (4 * d) - M)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun Y => norm_nonneg _) (g := fun Y => |ε Y|) ?_ (by simpa using hε.abs)
    filter_upwards [eventually_ge_atTop Y₀] with Y hY
    refine norm_le_form (fun x y => ?_) (abs_nonneg _) fun x => ?_
    · change inner ℝ ((Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y) x) y = inner ℝ x ((Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y) y)
      have e1 : inner ℝ (B Y x) y = inner ℝ x (B Y y) := hB Y hY x y
      have e2 : inner ℝ (KY hd M Y x) y = inner ℝ x (KY hd M Y y) := by
        rw [KY_apply, KY_apply, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Sm_symm, real_inner_comm (ev hd) x]
        simp only [conj_trivial]; ring
      simp only [sub_apply, smul_apply, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, e1, e2, conj_trivial]
    · have hc : IsClosed {x : X | |inner ℝ ((Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y) x) x| ≤ |ε Y| * ‖x‖ ^ 2} :=
        isClosed_le (by fun_prop) (by fun_prop)
      have hs : D ⊆ {x : X | |inner ℝ ((Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y) x) x| ≤ |ε Y| * ‖x‖ ^ 2} := fun x hx => by
        have := h Y hY x hx
        change |inner ℝ ((Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y) x) x| ≤ |ε Y| * ‖x‖ ^ 2
        rw [real_inner_comm]
        simp only [sub_apply, smul_apply, inner_sub_right, inner_smul_right]
        exact this.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
      exact (hc.closure_subset_iff.2 hs) (hD x)
  refine ⟨h1, ?_⟩
  have h2 := KY_norm hd M
  have h3 : Tendsto (fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y‖ * (16 * d ^ 3 / A ^ 2)) atTop (𝓝 0) := by simpa using h1.mul_const (16 * d ^ 3 / A ^ 2)
  have h4 := squeeze_zero_norm (a := fun Y => ‖Real.exp (2 * d * Y) • B Y - (A ^ 2 / (8 * d ^ 2)) • KY hd M Y‖ * (16 * d ^ 3 / A ^ 2))
    (f := fun Y => Real.exp (2 * d * Y) * ‖B Y‖ * (16 * d ^ 3 / A ^ 2) - 2 * d * ‖KY hd M Y‖) (fun Y => ?_) h3
  · have := h4.add h2
    rw [add_zero] at this
    exact this.congr fun Y => by ring
  · have hp : 0 < 16 * d ^ 3 / A ^ 2 := by positivity
    have e : Real.exp (2 * d * Y) * ‖B Y‖ * (16 * d ^ 3 / A ^ 2) - 2 * d * ‖KY hd M Y‖ = (‖Real.exp (2 * d * Y) • B Y‖ - ‖(A ^ 2 / (8 * d ^ 2)) • KY hd M Y‖) * (16 * d ^ 3 / A ^ 2) := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity : 0 ≤ A ^ 2 / (8 * d ^ 2))]; field_simp; ring
    rw [e, norm_mul, Real.norm_of_nonneg hp.le]
    exact mul_le_mul_of_nonneg_right (abs_norm_sub_norm_le _ _) hp.le

end WaveTransform.RLim
