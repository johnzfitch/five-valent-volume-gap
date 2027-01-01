/-
Tools for `connection`: the unperturbed solution on the right, `e^{zw/2} e^{-v/2} ₁F₁((1 + z + k) / 2; 1 + z; v)`, `v = e^w / 4`.
-/
import PhaseRule.ConnectionModel

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- `v = e^w / 4`. -/
noncomputable def vv (w : ℂ) : ℂ := exp w / 4

/-- The factor in front of the series. -/
noncomputable def pk (z w : ℂ) : ℂ := exp (z / 2 * w) * exp (-vv w / 2)

/-- The unperturbed solution. -/
noncomputable def ks (k : ℝ) (z w : ℂ) : ℂ := pk z w * psum (kco k z) (vv w)

/-- Its derivative divided by the factor. -/
noncomputable def ks' (k : ℝ) (z w : ℂ) : ℂ := (z / 2 - vv w / 2) * psum (kco k z) (vv w) + vv w * psum (dco (kco k z)) (vv w)

theorem hasDerivAt_vv (w : ℂ) : HasDerivAt vv (vv w) w := (hasDerivAt_exp w).div_const 4

theorem hasDerivAt_pk (z w : ℂ) : HasDerivAt (pk z) (pk z w * (z / 2 - vv w / 2)) w := by
  have e0 : HasDerivAt (fun w => exp (z / 2 * w)) (exp (z / 2 * w) * (z / 2)) w := by simpa using ((hasDerivAt_id w).const_mul (z / 2)).cexp
  refine (e0.fun_mul (((hasDerivAt_vv w).fun_neg.div_const 2).cexp)).congr_deriv ?_
  unfold pk; ring

theorem kco_conv (k : ℝ) (z : ℂ) (R : ℝ) : Conv (kco k z) R := by
  have h : Tendsto (fun n : ℕ => (((1 + z + k) / 2 + n) / ((1 + z) + n) * (1 / (1 + n)) : ℂ)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 / (1 + n) : ℂ)) atTop (𝓝 0) := by
      simpa [add_comm] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
    simpa using (tendsto_quot ((1 + z + k) / 2) (1 + z)).mul h1
  exact conv_of_ratio (kummerCoeff_succ _ _) h (by simp) (Or.inl (by simp))

theorem kco_rec (k : ℝ) {z : ℂ} (hz : z.im ≠ 0) (j : ℕ) : ((1 + z) + j) * (j + 1) * kco k z (j + 1) = ((1 + z + k) / 2 + j) * kco k z j := by
  have h1 := ne_neg hz j
  have h2 : (1 + j : ℂ) ≠ 0 := by exact_mod_cast (by omega : 1 + j ≠ 0)
  unfold kco
  rw [kummerCoeff_succ]
  field_simp
  ring

theorem lt_big (u : ℂ) : ‖u‖ < ‖u‖ + 1 := lt_add_one _

theorem hasDerivAt_ks (k : ℝ) (z w : ℂ) : HasDerivAt (ks k z) (pk z w * ks' k z w) w := by
  have hY := ((kco_conv k z _).hasDerivAt (lt_big (vv w))).comp w (hasDerivAt_vv w)
  refine ((hasDerivAt_pk z w).mul hY).congr_deriv ?_
  simp only [ks', Function.comp]; ring

theorem ks_ode (m n lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) (w : ℂ) :
    HasDerivAt (fun w => pk z w * ks' (lam / 2) z w) (qR m n lam 0 (z ^ 2 / 4) w * ks (lam / 2) z w) w := by
  have hc := kco_conv (lam / 2) z (‖vv w‖ + 1)
  have hY := (hc.hasDerivAt (lt_big _)).comp w (hasDerivAt_vv w)
  have hY' := (hc.dco.hasDerivAt (lt_big _)).comp w (hasDerivAt_vv w)
  have hl : HasDerivAt (fun w => z / 2 - vv w / 2) (-(vv w / 2)) w := ((hasDerivAt_vv w).div_const 2).const_sub _
  have h3 := (hasDerivAt_pk z w).mul ((hl.mul hY).add ((hasDerivAt_vv w).mul hY'))
  refine h3.congr_deriv ?_
  have hode := kummer_ode hc (kco_rec (lam / 2) hz) (lt_big _)
  simp only [Pi.add_apply, Pi.mul_apply, Function.comp, ks, qR, rr_zero]
  have e : exp w = 4 * vv w := by unfold vv; ring
  rw [e]
  generalize psum (kco (lam / 2) z) (vv w) = Y at *
  generalize psum (dco (kco (lam / 2) z)) (vv w) = Y' at *
  generalize psum (dco (dco (kco (lam / 2) z))) (vv w) = Y'' at *
  generalize pk z w = P
  generalize vv w = v at *
  push_cast at hode ⊢
  linear_combination P * v * hode

/-- The growing coefficient. -/
noncomputable def gz (k : ℝ) (z : ℂ) : ℂ := exp (z * Real.log 2) * (Gamma (1 + z) / Gamma ((1 + z + k) / 2))

theorem ks_grows (lam : ℝ) {z : ℂ} (hz : z.im ≠ 0) : GrowsLike lam 1 (ks (lam / 2) z) (gz (lam / 2) z) := by
  set k := lam / 2 with hk
  have hC : ∀ n : ℕ, 1 + z ≠ -n := fun n h => ne_neg hz n (by rw [h]; ring)
  have h1 := kummer_growth (A := (1 + z + k) / 2) hC
  have h2 : Tendsto (fun x : ℝ => Real.exp x / 4) atTop atTop := Real.tendsto_exp_atTop.atTop_div_const (by norm_num)
  refine ((h1.comp h2).const_mul (exp (z * Real.log 2))).congr fun x => ?_
  have hv : 0 < Real.exp x / 4 := by positivity
  have hlog : Real.log (Real.exp x / 4) = x - 2 * Real.log 2 := by
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; ring
  have hvv : vv x = ((Real.exp x / 4 : ℝ) : ℂ) := by unfold vv; push_cast; rfl
  simp only [Function.comp, ks]
  rw [hvv, ← hk, one_mul, Real.rpow_def_of_pos hv, hlog, cpow_def_of_ne_zero (by exact_mod_cast hv.ne'), ← ofReal_log hv.le, hlog, pk, hvv]
  change _ = _ * psum (kco k z) _ / _
  change exp _ * (_ * _ * psum (kco k z) _) = _
  generalize psum (kco k z) _ = Y
  rw [← Real.exp_add, ofReal_exp, ofReal_exp, eq_div_iff (exp_ne_zero _)]
  have e : ∀ a b c d f g : ℂ, a + (b + c) + d = f + g → exp a * (exp b * exp c * Y) * exp d = exp f * exp g * Y := fun a b c d f g h => by
    rw [← exp_add f g, ← h, exp_add, exp_add, exp_add]; ring
  refine e _ _ _ _ _ _ ?_
  push_cast
  ring

/-- The unperturbed family on the right. -/
theorem right_model (m : ℕ) (n lam : ℝ) : RightModel m n lam (ks (lam / 2)) (gz (lam / 2)) := by
  set k := lam / 2 with hk
  refine ⟨fun z hz => ?_, fun s Z hs => ?_⟩
  · have hd : deriv (ks k z) = fun w => pk z w * ks' k z w := funext fun w => (hasDerivAt_ks k z w).deriv
    have hsol : Sol (qR m n lam 0 (z ^ 2 / 4)) (ks k z) :=
      ⟨fun w _ => (hasDerivAt_ks k z w).differentiableAt.differentiableWithinAt, fun w _ => by rw [hd]; exact (ks_ode m n lam hz w).deriv⟩
    refine ⟨hsol, fun w _ => ?_, fun s hs => ?_, ks_grows lam hz⟩
    · have e1 : vv (w + 2 * Real.pi * I) = vv w := by unfold vv; rw [exp_periodic]
      unfold ks pk
      rw [e1, mul_add, exp_add, mu, show z / 2 * (2 * Real.pi * I) = Real.pi * I * z by ring]
      ring
    · set H : ℂ → ℂ := fun v => exp (-v / 2) * psum (kco k z) v with hH
      have hHd : DifferentiableOn ℂ H (Metric.ball 0 (Real.exp s / 4 + 1)) := fun v hv => by
        have h1 := ((kco_conv k z _).hasDerivAt (mem_ball_zero_iff.1 hv)).differentiableAt
        exact ((by fun_prop : DifferentiableAt ℂ (fun v : ℂ => exp (-v / 2)) v).mul h1).differentiableWithinAt
      have h2 := circ hHd (r := Real.exp s / 4) (by positivity) (lt_add_one _)
      have h3 : H 0 = 1 := by simp [hH, psum_zero, kco, kummerCoeff]
      rw [h3] at h2
      rw [← h2]
      unfold mean
      congr 1
      refine intervalIntegral.integral_congr fun t _ => ?_
      have e1 : vv (pt s t) = ((Real.exp s / 4 : ℝ) : ℂ) * exp (t * I) := by unfold vv pt; rw [exp_add]; push_cast; ring
      simp only [ks, pk, hH]
      rw [← e1, ← mul_assoc, ← mul_assoc, ← exp_add, show -(z / 2) * pt s t + z / 2 * pt s t = 0 by ring, exp_zero, one_mul]
  · set Z' := max Z 0
    obtain ⟨K, J, hK, hb⟩ := kco_bound k (le_max_right Z 0)
    have hK0 : 0 ≤ K := by linarith
    set t := Real.exp s / 4 with ht
    have ht0 : 0 ≤ t := by positivity
    have hv : vv s = (t : ℂ) := by unfold vv; rw [ht]; push_cast; rfl
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) Z').exists_bound_of_continuousOn (f := fun z => pk z s) (by unfold pk; fun_prop)
    have hs1 : Summable fun j : ℕ => K ^ j / j.factorial * t ^ j := by
      refine (Real.summable_pow_div_factorial (K * t)).congr fun j => ?_
      rw [mul_pow]; ring
    have hs2 : Summable fun j : ℕ => ((j : ℝ) + 1) * (K ^ (j + 1) / (j + 1).factorial) * t ^ j := by
      refine (hs1.mul_left K).congr fun j => ?_
      rw [Nat.factorial_succ]; push_cast; field_simp; ring
    set S₁ := ∑' j : ℕ, K ^ j / j.factorial * t ^ j
    set S₂ := ∑' j : ℕ, ((j : ℝ) + 1) * (K ^ (j + 1) / (j + 1).factorial) * t ^ j
    have hS1 : 0 ≤ S₁ := tsum_nonneg fun j => by positivity
    have hS2 : 0 ≤ S₂ := tsum_nonneg fun j => by positivity
    set M' := max M 0
    have hM0 : 0 ≤ M' := le_max_right _ _
    have hZ' : 0 ≤ Z' := le_max_right _ _
    refine ⟨M' * (S₁ + ((Z' + t) * S₁ + t * S₂)), J, by positivity, fun z hz him h1 => ?_⟩
    have hz' : ‖z‖ ≤ Z' := hz.trans (le_max_left _ _)
    obtain ⟨b1, b2⟩ := psum_bound (hb z hz' him h1) ht0 hs1 hs2 (u := vv s) (by rw [hv, Complex.norm_of_nonneg ht0])
    have hp : ‖pk z s‖ ≤ M' := (hM z (by simpa using hz')).trans (le_max_left _ _)
    set Y := |z.im|⁻¹ ^ J
    have hY : 0 ≤ Y := by positivity
    have hl : ‖z / 2 - vv s / 2‖ ≤ Z' + t := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_two, hv, Complex.norm_of_nonneg ht0]
      linarith [norm_nonneg z]
    refine dat_le ?_ ?_
    · rw [ks, norm_mul]
      calc _ ≤ M' * (S₁ * Y) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ M' * ((Z' + t) * S₁ + t * S₂) * Y := by positivity
          nlinarith
    · rw [(hasDerivAt_ks k z s).deriv, norm_mul]
      have h3 : ‖ks' k z s‖ ≤ (Z' + t) * (S₁ * Y) + t * (S₂ * Y) := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul]
        have h4 : ‖vv s‖ ≤ t := by rw [hv, Complex.norm_of_nonneg ht0]
        gcongr
      calc _ ≤ M' * ((Z' + t) * (S₁ * Y) + t * (S₂ * Y)) := by gcongr
        _ ≤ _ := by
          have : 0 ≤ M' * S₁ * Y := by positivity
          nlinarith

end PhaseRule.Connection
