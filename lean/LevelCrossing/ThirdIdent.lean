/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a solution with the multiplier `e^(πiz)` and the first term `e^(z w / 2)` is the series solution.
The case of the right end: Kummer's functions.
-/
import LevelCrossing.ThirdSer
import LevelCrossing.ThirdInf
import PhaseRule.ConnectionKummer

namespace LevelCrossing.ThirdIdent

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ThirdSer

variable {v : ℕ → ℝ} {K : ℝ} {z : ℂ}

theorem low_period {w : ℂ} (hw : w ∈ Low K) : w + 2 * Real.pi * I ∈ Low K := by
  show ‖exp (w + 2 * Real.pi * I)‖ < 1 / K
  rw [exp_periodic]; exact hw

theorem low_convex (hK : 0 < K) : Convex ℝ (Low K) := by
  have : Low K = {w | w.re < -Real.log K} := ext fun w => low_iff hK
  rw [this]; exact convex_halfSpace_re_lt _

theorem mult_ne (hz : z.im ≠ 0) : exp (Real.pi * I * z) * exp (Real.pi * I * z) ≠ 1 := fun h => by
  have h1 := congrArg norm h
  rw [norm_mul, norm_exp, norm_one] at h1
  have h2 : (Real.pi * I * z : ℂ).re = -(Real.pi * z.im) := by simp
  rw [h2, ← Real.exp_add] at h1
  have h3 := (Real.exp_eq_one_iff _).1 h1
  have h4 : Real.pi * z.im = 0 := by linarith
  exact (mul_ne_zero Real.pi_pos.ne' hz) h4

theorem to_low (hK : 0 < K) : ∀ᶠ x : ℝ in atTop, (((-x : ℝ)) : ℂ) ∈ Low K := by
  filter_upwards [eventually_gt_atTop (Real.log K)] with x hx
  rw [low_iff hK, ofReal_re]; linarith

theorem tendsto_u : Tendsto (fun x : ℝ => exp ((-x : ℝ) : ℂ)) atTop (𝓝 0) := by
  have h := (continuous_ofReal.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
  rw [ofReal_zero] at h
  exact h.congr fun x => by simp

theorem cancel (z : ℂ) (x : ℝ) : exp (z / 2 * ((-x : ℝ) : ℂ)) * exp (z / 2 * x) = 1 := by
  rw [← exp_add, ← exp_zero]; congr 1; push_cast; ring

theorem sol_limit (hv : Sized v K) (hf : Far z) : Tendsto (fun x : ℝ => sol v z ((-x : ℝ) : ℂ) * exp (z / 2 * x)) atTop (𝓝 1) := by
  have hK : 0 < K := by linarith [hv.1]
  have h1 := ((conv_sc hv hf).hasDerivAt (u := 0) (by rw [norm_zero]; positivity)).continuousAt.tendsto.comp tendsto_u
  rw [psum_zero, sc_zero] at h1
  refine h1.congr fun x => ?_
  unfold sol
  rw [Function.comp_apply, mul_right_comm, cancel, one_mul]

/-- **Uniqueness.** -/
theorem ident (hv : Sized v K) (hf : Far z) (hz : z.im ≠ 0) {y : ℂ → ℂ}
    (hy : LinearTest.Sol (Low K) (fun w => z ^ 2 / 4 + psum (fun n => (v n : ℂ)) (exp w)) y) (hm : ∀ w ∈ Low K, y (w + 2 * Real.pi * I) = exp (Real.pi * I * z) * y w)
    (hl : Tendsto (fun x : ℝ => y ((-x : ℝ) : ℂ) * exp (z / 2 * x)) atTop (𝓝 1)) : EqOn y (sol v z) (Low K) := by
  have hK : 0 < K := by linarith [hv.1]
  have hs := sol_ode hv hf
  have hc := (low_convex hK).isPreconnected
  have hq : DifferentiableOn ℂ (fun w => z ^ 2 / 4 + psum (fun n => (v n : ℂ)) (exp w)) (Low K) := fun w hw =>
    ((((conv_v hv).hasDerivAt hw).comp w (hasDerivAt_exp w)).const_add (z ^ 2 / 4)).differentiableAt.differentiableWithinAt
  have dm : ∀ {h : ℂ → ℂ}, (∀ w ∈ Low K, h (w + 2 * Real.pi * I) = exp (Real.pi * I * z) * h w) → ∀ w ∈ Low K, deriv h (w + 2 * Real.pi * I) = exp (Real.pi * I * z) * deriv h w :=
    fun {h} hh w hw => by
      have h1 : (fun w => h (w + 2 * Real.pi * I)) =ᶠ[𝓝 w] fun w => exp (Real.pi * I * z) * h w := (isOpen_Low.eventually_mem hw).mono hh
      have h2 := h1.deriv_eq
      rwa [deriv_comp_add_const, deriv_const_mul_field] at h2
  have hl2 := sol_limit hv hf
  obtain ⟨x₀, hx1, hx2⟩ := ((to_low hK).and (hl2.eventually_ne one_ne_zero)).exists
  have hne : sol v z ((-x₀ : ℝ) : ℂ) ≠ 0 := left_ne_zero_of_mul hx2
  have hW : LinearTest.wr y (sol v z) ((-x₀ : ℝ) : ℂ) = 0 := by
    have h1 := hy.wr_const hs isOpen_Low hc hx1 (low_period hx1)
    have h2 : LinearTest.wr y (sol v z) (((-x₀ : ℝ) : ℂ) + 2 * Real.pi * I) =
        exp (Real.pi * I * z) * exp (Real.pi * I * z) * LinearTest.wr y (sol v z) ((-x₀ : ℝ) : ℂ) := by
      unfold LinearTest.wr
      rw [hm _ hx1, dm hm _ hx1, sol_period, dm (fun w _ => sol_period v z w) _ hx1]; ring
    rw [h2] at h1
    have h3 : (exp (Real.pi * I * z) * exp (Real.pi * I * z) - 1) * LinearTest.wr y (sol v z) ((-x₀ : ℝ) : ℂ) = 0 := by linear_combination -h1
    exact (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 (mult_ne hz))
  have h1 := hy.prop_of_wr hs isOpen_Low hc hq hx1 hne hW
  set r := y ((-x₀ : ℝ) : ℂ) / sol v z ((-x₀ : ℝ) : ℂ)
  have h2 : r = 1 := by
    have h3 := hl2.const_mul r
    rw [mul_one] at h3
    refine tendsto_nhds_unique (h3.congr' ?_) hl
    filter_upwards [to_low hK] with x hx
    rw [h1 hx]; ring
  intro w hw
  rw [h1 hw, h2]; simp

/-! ### The right end -/

/-- The coefficients of the equation of the right end. -/
noncomputable def vR (n : ℕ) : ℝ := if n = 1 then -1 / 16 else if n = 2 then 1 / 64 else 0

theorem vR_le (n : ℕ) : |vR n| ≤ 1 / 16 := by unfold vR; split_ifs <;> norm_num

theorem sized_R : Sized vR 1 := by
  refine ⟨le_rfl, by simp [vR], fun d => by rw [one_pow]; linarith [vR_le d], fun d hd => ?_⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h : ∑ i ∈ Finset.range d, |vR (d - i)| * 1 ^ i ≤ ∑ i ∈ Finset.range d, (1 / 16 : ℝ) := Finset.sum_le_sum fun i _ => by
    rw [one_pow, mul_one]; exact vR_le _
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  rw [one_pow]; linarith

theorem psum_R (u : ℂ) : psum (fun n => (vR n : ℂ)) u = -1 / 16 * u + 1 / 64 * u ^ 2 := by
  unfold psum
  rw [tsum_eq_sum (s := {1, 2}) fun n hn => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
    simp [vR, hn.1, hn.2]]
  rw [Finset.sum_pair (by norm_num)]
  simp [vR]

theorem coeff_R (z w : ℂ) : ThirdInf.cR (-1) 1 w + z ^ 2 / 4 = z ^ 2 / 4 + psum (fun n => (vR n : ℂ)) (exp w) := by
  rw [psum_R]; unfold ThirdInf.cR; push_cast; ring

theorem ks_sol (hz : z.im ≠ 0) (Ω : Set ℂ) (hΩ : IsOpen Ω) : LinearTest.Sol Ω (fun w => ThirdInf.cR (-1) 1 w + z ^ 2 / 4) (ks (-1 / 2) z) := by
  refine LinearTest.Sol.of_hasDerivAt hΩ (fun w _ => hasDerivAt_ks (-1 / 2) z w) fun w _ => ?_
  have h := ks_ode 0 0 (-1) hz w
  refine h.congr_deriv ?_
  congr 1
  unfold qR rr ThirdInf.cR; push_cast; ring

theorem ks_period (z w : ℂ) : ks (-1 / 2) z (w + 2 * Real.pi * I) = exp (Real.pi * I * z) * ks (-1 / 2) z w := by
  unfold ks pk vv
  rw [exp_periodic, show z / 2 * (w + 2 * Real.pi * I) = Real.pi * I * z + z / 2 * w by ring, exp_add]; ring

theorem ks_eq (hf : Far z) (hz : z.im ≠ 0) : EqOn (ks (-1 / 2) z) (sol vR z) (Low 1) := by
  refine ident sized_R hf hz ((ks_sol hz _ isOpen_Low).congr_coeff fun w _ => coeff_R z w) (fun w _ => ks_period z w) ?_
  have hu : Tendsto (fun x : ℝ => vv ((-x : ℝ) : ℂ)) atTop (𝓝 0) := by simpa [vv] using tendsto_u.div_const 4
  have h1 := (((kco_conv (-1 / 2) z 1).hasDerivAt (u := 0) (by simp)).continuousAt.tendsto.comp hu)
  have h2 : Tendsto (fun x : ℝ => exp (-vv ((-x : ℝ) : ℂ) / 2)) atTop (𝓝 1) := by
    have h3 := (continuous_exp.tendsto 0).comp (by simpa using (hu.neg.div_const 2))
    rw [exp_zero] at h3
    exact h3.congr fun x => by simp
  have h3 := h2.mul h1
  rw [psum_zero, show kco (-1 / 2) z 0 = 1 by simp [kco, kummerCoeff], mul_one] at h3
  refine h3.congr fun x => ?_
  unfold ks pk
  rw [Function.comp_apply]
  linear_combination -(exp (-vv ((-x : ℝ) : ℂ) / 2) * psum (kco (-1 / 2) z) (vv ((-x : ℝ) : ℂ))) * cancel z x

end LevelCrossing.ThirdIdent
