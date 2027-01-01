/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: the two exact branches of levels and their crossing point.
-/
import LevelCrossing.Param
import LevelCrossing.Assemble

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection Complex Bi Filter Topology HalfStrip Copy

/-- the scaled variable of the length -/
noncomputable def yl (r : ℝ × ℝ) (t : ℝ) : ℝ := (Real.exp (-t) - r.1) * 2 ^ 20

theorem yl_deriv (r : ℝ × ℝ) (t : ℝ) : HasDerivAt (yl r) (-Real.exp (-t) * 2 ^ 20) t := by
  have := (((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).sub_const r.1).mul_const ((2 : ℝ) ^ 20)
  exact this.congr_deriv (by ring)

/-- the level along a branch -/
noncomputable def fl (e r : ℝ × ℝ) (ψ : ℝ → ℂ) (t : ℝ) : ℝ := 4 * (e.2 + (ψ (yl r t)).im / 2 ^ 7)

/-- **A branch consists of levels.** -/
theorem branch_lev {e r : ℝ × ℝ} (he : 0.05 ≤ e.2) (hok : ∀ x y : ℂ, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → Ok ((e.1 + e.2 * I) + x / 2 ^ 7) (r.1 + y / 2 ^ 20))
    {M ε η : ℝ} {c a b : ℂ} (hk : Cert (sc g1 e r) M ε η c a b) (hc : (‖a‖ + ‖b‖ + 2 * η) / 2 ^ 55 + ε < ‖c‖) {ψ : ℝ → ℂ} {v : ℂ} {L y : ℝ} (hy : yl r L = y)
    (hψ : HasDerivAt ψ v y) (n1 : ‖ψ y‖ ≤ 1 / 2 ^ 55) (n2 : |y| ≤ 1 / 2 ^ 55) (hη : 0 ≤ η) (hL : 0 < L)
    (hev : ∀ᶠ t : ℝ in 𝓝 y, (sc g1 e r (ψ t) t).re = 0 ∧ (sc g2 e r (ψ t) t).re = 0) :
    HasDerivAt (fl e r ψ) (4 * (v.im * (-Real.exp (-L) * 2 ^ 20) / 2 ^ 7)) L ∧ ∀ᶠ t in 𝓝 L, ∃ i, lev i t = fl e r ψ t := by
  subst hy
  have hyl := yl_deriv r L
  have hcomp : HasDerivAt (fun t => ψ (yl r t)) ((-Real.exp (-L) * 2 ^ 20 : ℝ) • v) L := HasDerivAt.scomp L hψ hyl
  have him : HasDerivAt (fun t => (ψ (yl r t)).im) (v.im * (-Real.exp (-L) * 2 ^ 20)) L := by
    have := (imCLM.hasFDerivAt.comp_hasDerivAt L hcomp)
    refine this.congr_deriv ?_
    change ((-Real.exp (-L) * 2 ^ 20 : ℝ) • v).im = _
    rw [Complex.smul_im, smul_eq_mul, mul_comm]
  refine ⟨((him.div_const _).const_add _).const_mul 4, ?_⟩
  have n2' : ‖(yl r L : ℂ)‖ ≤ 1 / 2 ^ 55 := by rwa [Complex.norm_real]
  -- the first function does not vanish
  have h0 : sc g1 e r (ψ (yl r L)) (yl r L) ≠ 0 := fun h0 => by
    have h1 := hk.lin 0 (ψ (yl r L)) 0 (yl r L) (by simp) n1 (by simp) n2'
    simp only [sub_zero] at h1
    rw [h0, zero_sub] at h1
    have h2 : ‖c‖ ≤ ‖-sc g1 e r 0 0 - (a * ψ (yl r L) + b * yl r L)‖ + ‖a * ψ (yl r L) + b * yl r L‖ + ‖sc g1 e r 0 0 - c‖ := by
      calc ‖c‖ = ‖-(-sc g1 e r 0 0 - (a * ψ (yl r L) + b * yl r L)) - (a * ψ (yl r L) + b * yl r L) - (sc g1 e r 0 0 - c)‖ := by congr 1; ring
        _ ≤ _ := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (by rw [norm_neg])) le_rfl)
    have h3 : ‖a * ψ (yl r L) + b * yl r L‖ ≤ (‖a‖ + ‖b‖) * (1 / 2 ^ 55) := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left n1 (norm_nonneg _)) (mul_le_mul_of_nonneg_left n2' (norm_nonneg _))
    have h4 : η * (‖ψ (yl r L)‖ + ‖(yl r L : ℂ)‖) ≤ η * (1 / 2 ^ 55 + 1 / 2 ^ 55) := mul_le_mul_of_nonneg_left (add_le_add n1 n2') hη
    have h5 := hk.val
    have h6 : (‖a‖ + ‖b‖ + 2 * η) / 2 ^ 55 = (‖a‖ + ‖b‖) * (1 / 2 ^ 55) + η * (1 / 2 ^ 55 + 1 / 2 ^ 55) := by ring
    linarith
  have cψ : ContinuousAt (fun t => ψ (yl r t)) L := hcomp.continuousAt
  have cy : ContinuousAt (yl r) L := hyl.continuousAt
  have cF : ContinuousAt (fun t => sc g1 e r (ψ (yl r t)) (yl r t)) L := by
    have h1 := (hk.sep.strict (x₀ := ψ (yl r L)) (y₀ := (yl r L : ℂ)) (n1.trans (by norm_num)) (n2'.trans (by norm_num))).continuousAt
    exact ContinuousAt.comp (f := fun t => (ψ (yl r t), (yl r t : ℂ))) h1 (cψ.prodMk (continuous_ofReal.continuousAt.comp cy))
  have c1 : ∀ᶠ t in 𝓝 L, ‖ψ (yl r t)‖ < 1 := cψ.norm.eventually (gt_mem_nhds (n1.trans_lt (by norm_num)))
  have c2 : ∀ᶠ t in 𝓝 L, |yl r t| < 1 := cy.abs.eventually (gt_mem_nhds (n2.trans_lt (by norm_num)))
  filter_upwards [c1, c2, cF.eventually_ne h0, cy.eventually hev, lt_mem_nhds hL] with t q1 q2 q3 q4 q5
  have q2' : ‖(yl r t : ℂ)‖ ≤ 1 := by rw [Complex.norm_real]; exact q2.le
  have hρ : (((Real.exp (-t / 2)) ^ 2 : ℝ) : ℂ) = r.1 + (yl r t : ℂ) / 2 ^ 20 := by
    have : (Real.exp (-t / 2)) ^ 2 = r.1 + yl r t / 2 ^ 20 := by
      rw [← Real.exp_nat_mul, yl, mul_div_cancel_right₀ _ (by positivity), show ((2 : ℕ) : ℝ) * (-t / 2) = -t by push_cast; ring]; ring
    rw [this]; push_cast; rfl
  have him : ((e.1 + e.2 * I) + ψ (yl r t) / 2 ^ 7 : ℂ).im = e.2 + (ψ (yl r t)).im / 2 ^ 7 := by
    rw [show ψ (yl r t) / 2 ^ 7 = ψ (yl r t) * ((1 / 2 ^ 7 : ℝ) : ℂ) by push_cast; ring, add_im, im_mul_ofReal]; simp; ring
  have hE : 0 < ((e.1 + e.2 * I) + ψ (yl r t) / 2 ^ 7 : ℂ).im := by
    rw [him]
    have := (abs_le.1 ((abs_im_le_norm (ψ (yl r t))).trans q1.le)).1
    norm_num at he ⊢; linarith
  have hs := singular_g (c := Real.exp (-t / 2)) (Real.exp_pos _) (Real.exp_le_one_iff.2 (by linarith)) hE (by rw [hρ]; exact hok _ _ q1.le q2') (by rw [hρ]; exact q4.1)
    (by rw [hρ]; exact q3) (by rw [hρ]; exact q4.2)
  obtain ⟨i, hi⟩ := Assemble.exists_lev (mul_pos (by norm_num) hE) hs
  exact ⟨i, by rw [hi, him]; rfl⟩

/-- bounds for the exponential function at the two ends of the interval for `L` -/
theorem exp_up : Real.exp 11.35253539877367 ≤ 85181.14612986375 := by
  have h := Real.exp_bound' (x := 11.35253539877367 / 16) (by norm_num) (by norm_num) (n := 20) (by norm_num)
  have h2 : Real.exp (11.35253539877367 / 16) ≤ 2.03304254661613686330 := h.trans (by norm_num [Finset.sum_range_succ, Nat.factorial])
  calc _ = Real.exp (11.35253539877367 / 16) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ 2.03304254661613686330 ^ 16 := pow_le_pow_left₀ (Real.exp_pos _).le h2 16
    _ ≤ _ := by norm_num

theorem exp_low : 85181.1461298644 ≤ Real.exp 11.35253539877368 := by
  have h := Real.sum_le_exp_of_nonneg (x := 11.35253539877368 / 16) (by norm_num) 20
  have h2 : 2.03304254661613813380 ≤ Real.exp (11.35253539877368 / 16) := le_trans (by norm_num [Finset.sum_range_succ, Nat.factorial]) h
  calc _ ≤ (2.03304254661613813380 : ℝ) ^ 16 := by norm_num
    _ ≤ Real.exp (11.35253539877368 / 16) ^ 16 := pow_le_pow_left₀ (by norm_num) h2 16
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

end LevelCrossing.Loc
