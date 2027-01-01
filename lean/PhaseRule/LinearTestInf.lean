/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the behaviour of `K = Im (f ḡ)` at infinity. If
the growing coefficients have a real ratio, then `K = O(e^(-Re w))` for `|Im w| ≤ π`.
-/
import PhaseRule.LinearTestWr
import PhaseRule.LinearTestTurn

namespace PhaseRule.LinearTest

open Complex Filter Topology Set ComplexConjugate HalfStrip

/-- The modulus of the factor of `U` or `V`. -/
theorem norm_outFactor (k : ℝ) (w s : ℂ) (ε ρ : ℝ) (he : exp s = ε * ρ) :
    ‖outFactor k (w + s)‖ = Real.exp ((ε * (ρ * exp w) / 8 : ℂ).re + (k + 1) / 2 * ((w + s).re - Real.log 4)) := by
  rw [outFactor, norm_exp, exp_add, he]
  congr 1
  rw [add_re, show exp w * (ε * ρ : ℂ) / 8 = ε * (ρ * exp w) / 8 by ring]
  congr 1
  rw [show ((k : ℂ) + 1) / 2 = (((k + 1) / 2 : ℝ) : ℂ) by push_cast; ring, re_ofReal_mul, sub_re, ofReal_re]

theorem dual_out {ρ k : ℝ} (hρ : 0 < ρ) {s s' : ℂ} (h1 : exp s = ((1 : ℝ) : ℂ) * ρ) (h2 : exp s' = ((-1 : ℝ) : ℂ) * ρ) (h3 : s.re = Real.log ρ)
    (h4 : s'.re = Real.log ρ) : Dual ρ (fun w => outFactor k (w + s)) fun w => outFactor (-k) (w + s') := by
  intro w
  rw [norm_mul, norm_outFactor k w s 1 ρ h1, norm_outFactor (-k) w s' (-1) ρ h2, ← Real.exp_add]
  have e : (((1 : ℝ) : ℂ) * (ρ * exp w) / 8).re + (((-1 : ℝ) : ℂ) * (ρ * exp w) / 8).re = 0 := by rw [← add_re]; push_cast; ring_nf; simp
  rw [add_re, add_re, h3, h4, show (((1 : ℝ) : ℂ) * (ρ * exp w) / 8).re + (k + 1) / 2 * (w.re + Real.log ρ - Real.log 4) +
    ((((-1 : ℝ) : ℂ) * (ρ * exp w) / 8).re + (-k + 1) / 2 * (w.re + Real.log ρ - Real.log 4)) = w.re + Real.log ρ - Real.log 4 by linear_combination e,
    Real.exp_sub, Real.exp_add, Real.exp_log hρ, Real.exp_log (by norm_num)]
  ring

theorem tendsto_add_mul_log (k : ℝ) : Tendsto (fun v : ℝ => v + k * Real.log v) atTop atTop := by
  have h1 : (fun v : ℝ => k * Real.log v) =o[atTop] (fun v : ℝ => v) := Real.isLittleO_log_id_atTop.const_mul_left k
  have h2 : Asymptotics.IsEquivalent atTop (fun v : ℝ => v + k * Real.log v) (fun v => v) := by
    refine (Asymptotics.IsLittleO.congr_left h1 fun v => ?_ : _)
    simp
  exact h2.symm.tendsto_atTop tendsto_id

variable {m n lam ρ : ℝ} {E : ℂ}

/-- A solution without a growing part is a multiple of the decaying one. -/
theorem prop_of_grows_zero (hρ : 0 < ρ) {s s' : ℂ} (h1 : exp s = ((1 : ℝ) : ℂ) * ρ) (h2 : exp s' = ((-1 : ℝ) : ℂ) * ρ) (h3 : s.re = Real.log ρ)
    (h4 : s'.re = Real.log ρ) {U V y : ℂ → ℂ} (hU : Sol Hp (fun w => coeff m n lam ρ w + E) U) (hV : Sol Hp (fun w => coeff m n lam ρ w + E) V)
    {S S' : Set ℂ} (tU : Tail ρ 1 S U fun w => outFactor (lam / 2) (w + s)) (tV : Tail ρ (-1) S' V fun w => outFactor (-(lam / 2)) (w + s'))
    (hS : ∀ w : ℂ, w.im = 0 → w ∈ S ∩ S') (hy : Sol Hp (fun w => coeff m n lam ρ w + E) y) (hg : GrowsLike lam ρ y 0) :
    ∃ x : ℂ, EqOn y (fun w => x * U w) Hp := by
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono (Hp_sub.trans Rp_sub)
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

end PhaseRule.LinearTest
