/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the solutions at infinity for the limit equation of the right end, with the coefficient
`v²/4 + k v/2 + E`, `v = ρ e^w / 4`. The proofs are those of `PhaseRule/LinearTestTail.lean` and `PhaseRule/LinearTestInf.lean`.
-/
import PhaseRule.LinearTestInf

namespace LevelCrossing.ThirdInf

open Complex Filter Topology Set ComplexConjugate HalfStrip PhaseRule PhaseRule.LinearTest

variable {lam ρ : ℝ} {E : ℂ}

/-- The coefficient of the limit equation. -/
noncomputable def cR (lam ρ : ℝ) (w : ℂ) : ℂ := (ρ * exp w) ^ 2 / 64 + (lam / 2) * (ρ * exp w) / 8

theorem differentiableOn_cR (lam ρ : ℝ) (E : ℂ) : DifferentiableOn ℂ (fun w => cR lam ρ w + E) Rp := by
  unfold cR; exact Differentiable.differentiableOn (by fun_prop)

theorem cR_period (w : ℂ) : cR lam ρ (w + 2 * Real.pi * I) = cR lam ρ w := by unfold cR; rw [exp_periodic]

/-- The bounded part of the coefficient, a constant here. -/
noncomputable def rst (lam ρ : ℝ) (E w : ℂ) : ℂ := cR lam ρ w + E - ((ρ * exp w) ^ 2 / 64 + (lam / 2) * (ρ * exp w) / 8)

theorem rst_bound (lam ρ : ℝ) (E : ℂ) : ∃ M, ∀ w ∈ Hp, ‖rst lam ρ E w‖ ≤ M := ⟨‖E‖, fun w _ => by unfold rst cR; rw [add_sub_cancel_left]⟩

theorem differentiableOn_rst : DifferentiableOn ℂ (rst lam ρ E) Hp := by unfold rst cR; exact Differentiable.differentiableOn (by fun_prop)

theorem exists_tail {k ε : ℝ} {s : ℂ} (hs : s.re = Real.log ρ) (he : exp s = ε * ρ) (hε : ε ^ 2 = 1) (hk : k * ε = lam / 2) :
    ∃ U, Sol Hp (fun w => cR lam ρ w + E) U ∧ Tail ρ ε {w | |(w + s).im| ≤ Real.pi} U fun w => outFactor k (w + s) := by
  obtain ⟨M, hM⟩ := rst_bound lam ρ E
  have hsh : ∀ w : ℂ, 1 + Real.log ρ < w.re ↔ w - s ∈ Hp := fun w => by
    simp only [Hp, mem_ofPred_eq, sub_re, hs]; constructor <;> intro h <;> linarith
  have hq : IsRest (1 + Real.log ρ) M fun w => rst lam ρ E (w - s) := by
    refine ⟨fun w hw => ?_, fun w hw => hM _ ((hsh w).1 hw)⟩
    exact DifferentiableWithinAt.comp (t := Hp) w (differentiableOn_rst _ ((hsh w).1 hw)) (by fun_prop) fun z hz => (hsh z).1 hz
  obtain ⟨U, hU, -⟩ := recessive_exists k hq
  obtain ⟨C, X, hX, hb⟩ := recessive_bound k (1 + Real.log ρ) M
  have hb := hb _ U hq hU
  have hin : ∀ w ∈ Hp, 1 + Real.log ρ < (w + s).re := fun w hw => (hsh _).2 (by rwa [add_sub_cancel_right])
  have hex : ∀ w, exp (w + s) = ε * (ρ * exp w) := fun w => by rw [exp_add, he]; ring
  have hεC : (ε : ℂ) ^ 2 = 1 := by exact_mod_cast hε
  have hkC : (k : ℂ) * ε = lam / 2 := by exact_mod_cast hk
  have hder : ∀ w, deriv (fun w => U (w + s)) w = deriv U (w + s) := fun w => deriv_comp_add_const ..
  refine ⟨fun w => U (w + s), ⟨fun w hw => ?_, fun w hw => ?_⟩, |C| * (1 + Real.exp (-Real.log ρ)), X - Real.log ρ, by positivity, fun w hw hwX => ?_⟩
  · exact DifferentiableWithinAt.comp (t := {w : ℂ | 1 + Real.log ρ < w.re}) w (hU.1 _ (hin w hw)) (by fun_prop) hin
  · rw [show deriv (fun w => U (w + s)) = fun w => deriv U (w + s) from funext hder, deriv_comp_add_const, hU.2.1 _ (hin w hw), hex]
    simp only [add_sub_cancel_right, rst]
    linear_combination ((ρ : ℂ) * exp w) ^ 2 / 64 * U (w + s) * hεC + (ρ : ℂ) * exp w / 8 * U (w + s) * hkC
  · have hre : (w + s).re = w.re + Real.log ρ := by rw [add_re, hs]
    obtain ⟨h1, h2⟩ := hb (w + s) (by rw [hre]; linarith) hw
    rw [hder]
    rw [hex] at h2
    rw [hre, neg_add, Real.exp_add] at h1
    have p1 := Real.exp_pos (-w.re)
    have p2 := Real.exp_pos (-Real.log ρ)
    constructor
    · refine h1.trans ?_
      calc C * (Real.exp (-w.re) * Real.exp (-Real.log ρ)) ≤ |C| * (Real.exp (-w.re) * (1 + Real.exp (-Real.log ρ))) :=
            mul_le_mul (le_abs_self C) (by gcongr; linarith) (by positivity) (abs_nonneg C)
        _ = _ := by ring
    · rw [mul_div_assoc] at h2
      exact h2.trans ((le_abs_self C).trans (le_mul_of_one_le_right (abs_nonneg C) (by linarith)))

/-- A solution without a growing part is a multiple of the decaying one. -/
theorem prop_of_grows_zero (hρ : 0 < ρ) {s s' : ℂ} (h1 : exp s = ((1 : ℝ) : ℂ) * ρ) (h2 : exp s' = ((-1 : ℝ) : ℂ) * ρ) (h3 : s.re = Real.log ρ)
    (h4 : s'.re = Real.log ρ) {U V y : ℂ → ℂ} (hU : Sol Hp (fun w => cR lam ρ w + E) U) (hV : Sol Hp (fun w => cR lam ρ w + E) V)
    {S S' : Set ℂ} (tU : Tail ρ 1 S U fun w => outFactor (lam / 2) (w + s)) (tV : Tail ρ (-1) S' V fun w => outFactor (-(lam / 2)) (w + s'))
    (hS : ∀ w : ℂ, w.im = 0 → w ∈ S ∩ S') (hy : Sol Hp (fun w => cR lam ρ w + E) y) (hg : GrowsLike lam ρ y 0) :
    ∃ x : ℂ, EqOn y (fun w => x * U w) Hp := by
  have hq := (differentiableOn_cR lam ρ E).mono Hp_sub
  obtain ⟨w₀, hw₀, hW⟩ := tU.wr_ne hρ tV hS
  obtain ⟨x, z, hxz⟩ := hU.exists_comb hV hy isOpen_Hp convex_Hp.isPreconnected hq hw₀ hW
  suffices hz : z = 0 from ⟨x, fun w hw => (hxz hw).trans (by rw [hz]; ring)⟩
  have e1 : ∀ r : ℝ, ‖outFactor (lam / 2) (r + s)‖ = Real.exp (ρ * Real.exp r / 8 + (lam / 2 + 1) / 2 * (r + Real.log ρ - Real.log 4)) := fun r => by
    rw [norm_outFactor _ _ _ 1 ρ h1, add_re, h3, ofReal_re, ← ofReal_exp]
    congr 2
    rw [show ((1 : ℝ) : ℂ) * (ρ * (Real.exp r : ℂ)) / 8 = ((ρ * Real.exp r / 8 : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have e2 : ∀ r : ℝ, ‖outFactor (-(lam / 2)) (r + s')‖ = Real.exp (-(ρ * Real.exp r / 8) + (-(lam / 2) + 1) / 2 * (r + Real.log ρ - Real.log 4)) := fun r => by
    rw [norm_outFactor _ _ _ (-1) ρ h2, add_re, h4, ofReal_re, ← ofReal_exp]
    congr 2
    rw [show ((-1 : ℝ) : ℂ) * (ρ * (Real.exp r : ℂ)) / 8 = ((-(ρ * Real.exp r / 8) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
  have e3 : ∀ r : ℝ, Real.exp (ρ * Real.exp r / 8) * (ρ * Real.exp r / 4) ^ ((lam / 2 - 1) / 2) = (‖outFactor (-(lam / 2)) (r + s')‖)⁻¹ := fun r => by
    rw [e2, ← Real.exp_neg, Real.rpow_def_of_pos (by positivity), ← Real.exp_add, Real.log_div (by positivity) (by norm_num),
      Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp]
    congr 1; ring
  have hre : Tendsto (fun r : ℝ => Real.exp (-r)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have lim : ∀ {σ : ℝ} {T : Set ℂ} {A Φ : ℂ → ℂ}, Tail ρ σ T A Φ → (∀ w : ℂ, w.im = 0 → w ∈ T) → Tendsto (fun r : ℝ => ‖A r‖ * ‖Φ r‖) atTop (𝓝 1) := by
    intro σ T A Φ h hT
    obtain ⟨C, X, hC, h⟩ := h
    have h5 : Tendsto (fun r : ℝ => A r * Φ r - 1) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using hre.const_mul C)
      filter_upwards [eventually_ge_atTop X] with r hr using (h r (hT _ (ofReal_im r)) (by rwa [ofReal_re])).1
    have h6 := (h5.add_const 1).norm
    simp only [sub_add_cancel, zero_add, norm_one, norm_mul] at h6
    exact h6
  have l1 := lim tU fun w hw => (hS w hw).1
  have l2 := lim tV fun w hw => (hS w hw).2
  have l3 : Tendsto (fun r : ℝ => ‖y r‖ * ‖outFactor (-(lam / 2)) (r + s')‖) atTop (𝓝 0) := by
    have h5 := Tendsto.norm hg
    rw [norm_zero] at h5
    refine h5.congr fun r => ?_
    rw [e3, norm_div, norm_real, norm_inv, norm_norm, div_inv_eq_mul]
  have l4 : Tendsto (fun r : ℝ => ‖U r‖ * ‖outFactor (-(lam / 2)) (r + s')‖) atTop (𝓝 0) := by
    have hv : Tendsto (fun r => ρ * Real.exp r / 4) atTop atTop := (Real.tendsto_exp_atTop.const_mul_atTop hρ).atTop_div_const (by norm_num)
    have h5 : Tendsto (fun r => Real.exp (-(ρ * Real.exp r / 4 + lam / 2 * Real.log (ρ * Real.exp r / 4)))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_add_mul_log (lam / 2)).comp hv)
    have h6 := l1.mul h5
    rw [mul_zero] at h6
    refine h6.congr fun r => ?_
    rw [e1, e2, mul_assoc, ← Real.exp_add, Real.log_div (by positivity) (by norm_num), Real.log_mul hρ.ne' (Real.exp_pos _).ne', Real.log_exp]
    congr 2; ring
  have l5 : Tendsto (fun r : ℝ => ‖z‖ * (‖V r‖ * ‖outFactor (-(lam / 2)) (r + s')‖)) atTop (𝓝 0) := by
    have h5 := l3.add (l4.const_mul ‖x‖)
    rw [mul_zero, add_zero] at h5
    refine squeeze_zero' (Eventually.of_forall fun r => by positivity) ?_ h5
    filter_upwards [eventually_gt_atTop 1] with r hr
    have h6 : y r = x * U r + z * V r := hxz (show (1 : ℝ) < ((r : ℝ) : ℂ).re by rwa [ofReal_re])
    have h7 : ‖z‖ * ‖V r‖ ≤ ‖y r‖ + ‖x‖ * ‖U r‖ := by
      rw [← norm_mul, ← norm_mul, show z * V r = y r - x * U r by rw [h6]; ring]
      exact norm_sub_le _ _
    calc _ = ‖z‖ * ‖V r‖ * ‖outFactor (-(lam / 2)) (r + s')‖ := by ring
      _ ≤ (‖y r‖ + ‖x‖ * ‖U r‖) * ‖outFactor (-(lam / 2)) (r + s')‖ := by gcongr
      _ = _ := by ring
  have h5 := tendsto_nhds_unique l5 (l2.const_mul ‖z‖)
  rw [mul_one] at h5
  exact norm_eq_zero.1 h5.symm

end LevelCrossing.ThirdInf
