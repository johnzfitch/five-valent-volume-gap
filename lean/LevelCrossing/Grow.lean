/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 3.1: the coefficients of the solutions `U`, `V` at the corner and at infinity.
-/
import LevelCrossing.Pair
import PhaseRule.ConnectionAssemble
import PhaseRule.LinearTest

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser Filter Topology

theorem cf_coeff (E : ℂ) (ρ : ℝ) (w : ℂ) : coeff 1 (1 / 2) 3 ρ w + E = cf E ρ w := by
  rw [coeff, cf]; push_cast; ring

/-- The growing coefficients: `U` has a nonzero one, and `V / U` gives the ratio. -/
theorem grows {E : ℂ} {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ ≤ 1) {U V : ℂ → ℂ} (hU : Sol P0 (cf E ρ) U) (hV : Sol P0 (cf E ρ) V) (hW : wr U V 2 ≠ 0)
    {L : ℂ} (hL : Tendsto (fun x : ℝ => V x / U x) atTop (𝓝 L)) (hne : ∀ᶠ x : ℝ in atTop, U x ≠ 0) :
    ∃ β : ℂ, β ≠ 0 ∧ GrowsLike 3 ρ U β ∧ GrowsLike 3 ρ V (L * β) := by
  have hq : ∀ {f}, Sol P0 (cf E ρ) f → Sol RH (qL 1 (1 / 2) 3 ρ E) f := fun hf => LinearTest.Sol.congr_coeff hf fun w _ => (cf_coeff E ρ w).symm
  have hgrow : ∀ f, Sol P0 (cf E ρ) f → ∃ γ, GrowsLike 3 ρ f γ := fun f hf => by
    obtain ⟨M, hM, hr⟩ := qR_bounds 1 (1 / 2) 3 ‖E‖
    obtain ⟨x, C, -, -, hst⟩ := right_stable 3 hM
    have hr' := (hr ρ E h0.le h1 le_rfl).1
    have hf' := to_right h0 h1 (hq hf)
    obtain ⟨β, -, hb, -⟩ := hst _ _ _ _ 0 le_rfl hr' hr' (by simp) hf' hf'
    have h2 := grows_shift hb
    rw [Real.log_div one_ne_zero h0.ne', Real.log_one, zero_sub, neg_neg, Real.exp_log h0] at h2
    exact ⟨β, h2⟩
  obtain ⟨β, hβ⟩ := hgrow U hU
  have hV' : GrowsLike 3 ρ V (L * β) := by
    refine (hL.mul hβ).congr' ?_
    filter_upwards [hne] with x hx
    rw [← mul_div_assoc, div_mul_cancel₀ _ hx]
  refine ⟨β, fun hb => hW ?_, hβ, hV'⟩
  rw [hb] at hβ hV'
  rw [mul_zero] at hV'
  -- both solutions would be multiples of the decaying one
  have elog : exp (Real.log ρ : ℂ) = ρ := by rw [← ofReal_exp, Real.exp_log h0]
  have k1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [elog]; simp
  have k2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, elog, exp_pi_mul_I]; push_cast; ring
  have k3 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
  have k4 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp
  obtain ⟨X, hX, tX⟩ := exists_tail (m := 1) (n := 1 / 2) (lam := 3) (E := E) (k := 3 / 2) k3 k1 (by norm_num) (by ring)
  obtain ⟨Y, hY, tY⟩ := exists_tail (m := 1) (n := 1 / 2) (lam := 3) (E := E) (k := -(3 / 2)) k4 k2 (by norm_num) (by ring)
  have hsub : LinearTest.Hp ⊆ P0 := fun w (hw : 1 < w.re) => show 0 < w.re by linarith
  have hq2 : ∀ {f}, Sol P0 (cf E ρ) f → Sol LinearTest.Hp (fun w => coeff 1 (1 / 2) 3 ρ w + E) f := fun hf =>
    (hf.mono hsub).congr_coeff fun w _ => (cf_coeff E ρ w).symm
  have hS : ∀ w : ℂ, w.im = 0 → w ∈ {w : ℂ | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} ∩ {w : ℂ | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} :=
    fun w hw => by
      have := Real.pi_pos
      constructor <;> simp [hw, this.le, abs_of_pos this]
  obtain ⟨x, hx⟩ := prop_of_grows_zero h0 k1 k2 k3 k4 hX hY tX tY hS (hq2 hU) hβ
  obtain ⟨y, hy⟩ := prop_of_grows_zero h0 k1 k2 k3 k4 hX hY tX tY hS (hq2 hV) hV'
  have h2 : (2 : ℂ) ∈ LinearTest.Hp := by simp [LinearTest.Hp]
  have hd := (hX.hasDerivAt isOpen_Hp h2).differentiableAt
  rw [wr, deriv_eqOn isOpen_Hp hx h2, deriv_eqOn isOpen_Hp hy h2, hx h2, hy h2]
  simp only [deriv_const_mul x hd, deriv_const_mul y hd]
  ring

theorem pw_real {x : ℝ} (hx : 0 < x) : pw x = ((Real.sinh (x / 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
  have h : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.2 (by linarith)
  have h1 : sinh ((x : ℂ) / 2) = (Real.sinh (x / 2) : ℝ) := by push_cast; rfl
  rw [pw, h1, ← ofReal_log h.le, Real.rpow_def_of_pos h, mul_comm (Real.log _)]
  push_cast; rfl

theorem sinh_ratio : Tendsto (fun x : ℝ => Real.sinh (x / 2) / x) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have h : HasDerivAt (fun x : ℝ => Real.sinh (x / 2)) (1 / 2) 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).div_const 2).sinh
  refine ((hasDerivAt_iff_tendsto_slope.1 h).mono_left (nhdsWithin_mono _ fun x (hx : 0 < x) => ne_of_gt hx)).congr fun x => ?_
  rw [slope_def_field]; simp

theorem sinh_zero : Tendsto (fun x : ℝ => Real.sinh (x / 2)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun x : ℝ => Real.sinh (x / 2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    exact Real.sinh_pos_iff.2 (by linarith)

/-- The factor of the singular solution. -/
theorem lim_sing : Tendsto (fun x : ℝ => Real.sinh (x / 2) ^ (3 / 2 : ℝ) * (1 / Real.sinh (x / 2) ^ 2) / x ^ (-(1 / 2) : ℝ)) (𝓝[>] 0) (𝓝 √2) := by
  have h := sinh_ratio.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (by norm_num))
  rw [show (1 / 2 : ℝ) ^ (-(1 / 2) : ℝ) = √2 by rw [Real.sqrt_eq_rpow, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have h0 : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.2 (by linarith)
  have e : Real.sinh (x / 2) ^ (3 / 2 : ℝ) = Real.sinh (x / 2) ^ (-(1 / 2) : ℝ) * Real.sinh (x / 2) ^ 2 := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add h0]; norm_num
  rw [Real.div_rpow h0.le hx.le, e, mul_assoc, mul_one_div_cancel (pow_ne_zero 2 h0.ne'), mul_one]

/-- The other terms are small, also with the logarithm. -/
theorem lim_reg {g : ℂ → ℂ} (hg : ContinuousAt g 0) (α β : ℂ) : Tendsto (fun x : ℝ =>
    ((Real.sinh (x / 2) ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ((α + β * log (sinh ((x : ℂ) / 2))) * g (sinh ((x : ℂ) / 2) ^ 2)) / ((x ^ (-(1 / 2) : ℝ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun s : ℝ => s ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) (3 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => Real.log s * s ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := tendsto_log_mul_rpow_nhdsGT_zero (by norm_num)
  have h3 : Tendsto (fun s : ℝ => α * ((s ^ (3 / 2 : ℝ) : ℝ) : ℂ) + β * ((Real.log s * s ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (((continuous_ofReal.tendsto (0 : ℝ)).comp h1).const_mul α).add (((continuous_ofReal.tendsto (0 : ℝ)).comp h2).const_mul β)
    simpa using this
  have h4 : Tendsto (fun x : ℝ => sinh ((x : ℂ) / 2) ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun x : ℝ => sinh ((x : ℂ) / 2) ^ 2 := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h5 : Tendsto (fun x : ℝ => ((x ^ (1 / 2 : ℝ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const (0 : ℝ) (1 / 2 : ℝ) (Or.inr (by norm_num))).tendsto
    rw [Real.zero_rpow (by norm_num)] at this
    simpa [Function.comp_def] using (continuous_ofReal.tendsto (0 : ℝ)).comp (this.mono_left nhdsWithin_le_nhds)
  have h6 := ((h3.comp sinh_zero).mul (hg.tendsto.comp h4)).mul h5
  rw [mul_zero] at h6
  refine h6.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  have h : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.2 (by linarith)
  have e1 : sinh ((x : ℂ) / 2) = (Real.sinh (x / 2) : ℝ) := by push_cast; rfl
  simp only [Function.comp]
  rw [e1, ← ofReal_log h.le, Real.rpow_neg hx.le, ofReal_inv, div_inv_eq_mul]
  push_cast; ring

/-- The singular coefficients of `V` and `U`. -/
theorem singular {E ρ : ℂ} (ha : ‖pA E ρ‖ ≤ 1) (hD : ‖pD ρ‖ ≤ 1) (hH : ‖pH ρ‖ ≤ 1) {U V : ℂ → ℂ}
    (eU : Set.EqOn U (fun w => pw w * fU (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10)))
    (eV : Set.EqOn V (fun w => pw w * fV (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10))) (x : ℂ) :
    SingularAt 1 (fun w => -(√2 / 2 : ℝ) * (V w + x * U w)) 1 := by
  set a := pA E ρ
  set d := pD ρ
  set k := pH ρ
  have g1 : ContinuousAt (psum (uc a d k)) 0 := ((conv_uc ha hD hH).hasDerivAt (by simp)).continuousAt
  have g2 : ContinuousAt (psum (vc a d k)) 0 := ((conv_vc ha hD hH).hasDerivAt (by simp)).continuousAt
  have l1 := (continuous_ofReal.tendsto _).comp lim_sing
  have l2 := lim_reg g2 1 0
  have l3 := lim_reg g1 (x - 2 * a * (Real.log 2 / 2 : ℝ)) (-(2 * a))
  have l4 := ((l1.neg.add l2).add l3).const_mul (-(√2 / 2 : ℝ) : ℂ)
  have e : (-(√2 / 2 : ℝ) : ℂ) * (-(√2 : ℝ) + 0 + 0) = 1 := by
    have : (√2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h : ((√2 : ℝ) : ℂ) * (√2 : ℝ) = 2 := by exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this
    push_cast; linear_combination h / 2
  rw [e] at l4
  unfold SingularAt
  refine l4.congr' ?_
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with y (hy : 0 < y) hy1
  have hm : (y : ℂ) ∈ Bx (7 / 5) 0 (1 / 10) := ⟨by simpa, by simp; linarith, by simp, by simp⟩
  have h : 0 < Real.sinh (y / 2) := Real.sinh_pos_iff.2 (by linarith)
  have e1 : sinh ((y : ℂ) / 2) = (Real.sinh (y / 2) : ℝ) := by push_cast; rfl
  rw [eU hm, eV hm]
  simp only [Function.comp, one_ne_zero, ite_false, one_mul, Nat.cast_one, show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, fV, fU, lg, pw_real hy]
  rw [e1]
  push_cast
  ring

end LevelCrossing.Loc
