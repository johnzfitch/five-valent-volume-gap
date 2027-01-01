/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the right end for `y → -∞`: the bound of the standing wave.
-/
import ZeroWaves.WaveTailA

namespace ZeroWaves.Tl

open Complex Filter Topology Set ComplexConjugate PhaseRule PhaseRule.LinearTest

variable {lam ρ : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

/-- A solution without a growing part is a multiple of the decaying one. -/
theorem prop_of_grows_zero (hρ : 0 < ρ) {s s' : ℂ} (h1 : exp s = ((1 : ℝ) : ℂ) * ρ) (h2 : exp s' = ((-1 : ℝ) : ℂ) * ρ) (h3 : s.re = Real.log ρ)
    (h4 : s'.re = Real.log ρ) {U V y : ℂ → ℂ} (hU : Sol Hp (cq lam ρ E) U) (hV : Sol Hp (cq lam ρ E) V)
    {S S' : Set ℂ} (tU : Tail ρ 1 S U fun w => outFactor (lam / 2) (w + s)) (tV : Tail ρ (-1) S' V fun w => outFactor (-(lam / 2)) (w + s'))
    (hS : ∀ w : ℂ, w.im = 0 → w ∈ S ∩ S') (hy : Sol Hp (cq lam ρ E) y) (hg : GrowsLike lam ρ y 0) :
    ∃ x : ℂ, EqOn y (fun w => x * U w) Hp := by
  have hq := (cq_diff lam ρ E).differentiableOn (s := Hp)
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

/-- The bound at infinity. -/
theorem at_infinity (P : Pr lam ρ E μ μ' f g) (hρ : 0 < ρ) {ω : ℂ} {s e r : ℝ} (hω : ω ≠ 0) (hμ : μ = ω * s) (hμ' : μ' = e * ω / s)
    (hs : s ≠ 0) (hs1 : s ^ 2 ≠ 1) (he : e ^ 2 = 1) (hr : r ^ 2 = 1)
    (hκ : exp (Real.pi * I * (lam / 2 + 1)) * ω = r) {B B' : ℂ} (hB : (B * conj B').im = 0) (gf : GrowsLike lam ρ f B) (gg : GrowsLike lam ρ g B') :
    ∃ C X, ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → |(f w * conj (g w)).im| ≤ C * Real.exp (-w.re) ∧
      |(deriv f w * conj (g w) - f w * conj (deriv g w)).re| ≤ C := by
  have hpi := Real.pi_pos
  have hq := (cq_diff lam ρ E).differentiableOn (s := Hp)
  have hf := P.sf
  have hg := P.sg
  have h1Hp : (2 : ℂ) ∈ Hp := by simp [Hp]
  have hW := fun w hw => P.wr w hw
  have elog : exp (Real.log ρ : ℂ) = ρ := by rw [← ofReal_exp, Real.exp_log hρ]
  have h1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [elog]; simp
  have h2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, elog, exp_pi_mul_I]; push_cast; ring
  have h3 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
  have h4 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp
  obtain ⟨U, hU, tU⟩ := exists_tail (lam := lam) (E := E) (k := lam / 2) h3 h1 (by norm_num) (by ring)
  obtain ⟨V, hV, tV⟩ := exists_tail (lam := lam) (E := E) (k := -(lam / 2)) h4 h2 (by norm_num) (by ring)
  have hD := dual_out (k := lam / 2) hρ h1 h2 h3 h4
  have iU : ∀ w : ℂ, (w + (Real.log ρ : ℂ)).im = w.im := fun w => by simp
  have iV : ∀ w : ℂ, (w + (Real.log ρ - Real.pi * I : ℂ)).im = w.im - Real.pi := fun w => by simp; ring
  have h2i : ∀ w : ℂ, (w + 2 * Real.pi * I).im = w.im + 2 * Real.pi := fun w => by simp
  have h2r : ∀ w ∈ Hp, w + 2 * Real.pi * I ∈ Hp := fun w hw => by simpa [Hp] using hw
  -- the solution for the lower half
  have hV' : Sol Hp (cq lam ρ E) fun w => V (w + 2 * Real.pi * I) :=
    ((hV.shift _).mono h2r).congr_coeff fun w _ => by exact cq_period _
  have hU' : Sol Hp (cq lam ρ E) fun w => U (w + 2 * Real.pi * I) :=
    ((hU.shift _).mono h2r).congr_coeff fun w _ => by exact cq_period _
  have tV' := tV.shift
  have hD' : Dual ρ (fun w => outFactor (lam / 2) (w + (Real.log ρ : ℂ)))
      fun w => outFactor (-(lam / 2)) (w + 2 * Real.pi * I + (Real.log ρ - Real.pi * I : ℂ)) := fun w => by
    rw [← hD w, norm_mul, norm_mul]
    simp only [norm_outFactor (-(lam / 2)) _ _ (-1) ρ h2]
    congr 3
    · rw [exp_periodic]
    · simp
  -- coefficients
  obtain ⟨a₁, a₂, ea⟩ := hf.exists_comb hg hU isOpen_Hp convex_Hp.isPreconnected hq h1Hp (hW _ h1Hp)
  obtain ⟨b₁, b₂, eb⟩ := hf.exists_comb hg hV isOpen_Hp convex_Hp.isPreconnected hq h1Hp (hW _ h1Hp)
  have eb' : EqOn (fun w => V (w + 2 * Real.pi * I)) (fun w => b₁ * μ * f w + b₂ * μ' * g w) Hp := fun w hw => by
    have := eb (h2r w hw)
    simp only at this ⊢
    rw [this, P.mf w hw, P.mg w hw]; ring
  have ea' : EqOn (fun w => U (w + 2 * Real.pi * I)) (fun w => a₁ * μ * f w + a₂ * μ' * g w) Hp := fun w hw => by
    have := ea (h2r w hw)
    simp only at this ⊢
    rw [this, P.mf w hw, P.mg w hw]; ring
  have hD1 : a₁ * b₂ - a₂ * b₁ ≠ 0 := by
    obtain ⟨w, hw, h⟩ := tU.wr_ne hρ tV (t := 0) fun w hw => ⟨by rw [mem_ofPred_eq, iU, hw, abs_zero]; exact hpi.le, by
      rw [mem_ofPred_eq, iV, hw, zero_sub, abs_neg, abs_of_pos hpi]⟩
    rw [wr_comb hf hg isOpen_Hp ea eb hw] at h
    exact left_ne_zero_of_mul h
  have hD2 : a₁ * (b₂ * μ') - a₂ * (b₁ * μ) ≠ 0 := by
    obtain ⟨w, hw, h⟩ := tU.wr_ne hρ tV' (t := 0) fun w hw => ⟨by rw [mem_ofPred_eq, iU, hw, abs_zero]; exact hpi.le, by
      rw [mem_ofPred_eq, mem_ofPred_eq, iV, h2i, hw, abs_of_pos (by linarith)]; linarith⟩
    rw [wr_comb hf hg isOpen_Hp ea eb' hw] at h
    exact left_ne_zero_of_mul h
  have ha0 : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra h
    obtain ⟨h5, h6⟩ := not_or.1 h
    exact hD1 (by rw [not_not.1 h5, not_not.1 h6]; ring)
  -- the ratio in `U`
  have zero_im' : ∀ w : ℂ, w.im = 0 → w ∈ {w : ℂ | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} ∩ {w : ℂ | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} :=
    fun w hw => ⟨by rw [mem_ofPred_eq, iU, hw, abs_zero]; exact hpi.le, by rw [mem_ofPred_eq, iV, hw, zero_sub, abs_neg, abs_of_pos hpi]⟩
  have hgr : ∀ x y : ℂ, x * B + y * B' = 0 → ∃ z : ℂ, x = z * a₁ ∧ y = z * a₂ := fun x y hxy => by
    have h5 : GrowsLike lam ρ (fun w => x * f w + y * g w) 0 := by
      have := (Tendsto.const_mul x gf).add (Tendsto.const_mul y gg)
      rw [hxy] at this
      exact this.congr fun r => by simp only; ring
    obtain ⟨z, hz⟩ := prop_of_grows_zero hρ h1 h2 h3 h4 hU hV tU tV zero_im' (hf.comb hg isOpen_Hp x y) h5
    refine ⟨z, comb_unique hf hg isOpen_Hp h1Hp (hW _ h1Hp) fun w hw => ?_⟩
    have h6 := hz hw
    have h7 := ea hw
    simp only at h6 h7 ⊢
    rw [h6, h7]; ring
  have ha : (a₁ * conj a₂).im = 0 := by
    obtain ⟨z, hz1, hz2⟩ := hgr B' (-B) (by ring)
    by_cases hz : z = 0
    · have hB1 : B' = 0 := by rw [hz1, hz, zero_mul]
      have hB2 : B = 0 := by rw [← neg_eq_zero, hz2, hz, zero_mul]
      obtain ⟨x, hx1, hx2⟩ := hgr 1 0 (by rw [hB1, hB2]; ring)
      obtain ⟨y, hy1, hy2⟩ := hgr 0 1 (by rw [hB1, hB2]; ring)
      have hx0 : x ≠ 0 := fun h => by rw [h, zero_mul] at hx1; exact one_ne_zero hx1
      have ha2 := (mul_eq_zero.1 hx2.symm).resolve_left hx0
      rw [ha2, map_zero, mul_zero, zero_im]
    · have h5 : B' * conj (-B) = (normSq z : ℂ) * (a₁ * conj a₂) := by rw [hz1, hz2, map_mul, ← mul_conj]; ring
      have h6 := congrArg im h5
      rw [im_ofReal_mul, map_neg, mul_neg, neg_im, im_mul_conj_swap, hB, neg_zero, neg_zero] at h6
      exact (mul_eq_zero.1 h6.symm).resolve_left (normSq_pos.2 hz).ne'
  -- the ratio in `V`
  set κ := exp (Real.pi * I * (lam / 2 + 1)) with hκd
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have k1 : κ * μ - 1 = ((r * s - 1 : ℝ) : ℂ) := by rw [hμ]; push_cast; linear_combination (s : ℂ) * hκ
  have k2 : κ * μ' - 1 = ((r * e / s - 1 : ℝ) : ℂ) := by rw [hμ']; push_cast; linear_combination (e / s : ℂ) * hκ
  have hp1 : r * s - 1 ≠ 0 := fun h => hs1 (by
    have h5 : r * s = 1 := by linarith
    have : (r * s) ^ 2 = 1 := by rw [h5]; norm_num
    rwa [mul_pow, hr, one_mul] at this)
  have hp2 : r * e / s - 1 ≠ 0 := fun h => hs1 (by
    have h5 : r * e = s := by field_simp at h; linarith
    rw [← h5, mul_pow, hr, he, one_mul])
  have hb : (b₁ * conj b₂).im = 0 := by
    have he0 : e ≠ 0 := fun h => by rw [h] at he; norm_num at he
    refine real_step hω hs he0 hp1 hp2 ha ha0 hμ hμ' ?_
    have hYc := hU'.comb hU isOpen_Hp κ (-1)
    have hYe : EqOn (fun w => κ * U (w + 2 * Real.pi * I) + -1 * U w) (fun w => a₁ * (r * s - 1 : ℝ) * f w + a₂ * (r * e / s - 1 : ℝ) * g w) Hp := fun w hw => by
      have h5 := ea' hw
      have h6 := ea hw
      simp only at h5 h6 ⊢
      rw [← k1, ← k2, h5, h6]; ring
    have hw := wr_zero_of_small (S := {w : ℂ | w.im = -Real.pi}) hρ (Y := fun w => κ * U (w + 2 * Real.pi * I) + -1 * U w)
      (W := LinearTest.wr (fun w => κ * U (w + 2 * Real.pi * I) + -1 * U w) (fun w => V (w + 2 * Real.pi * I)) 2) ?_ tV' hD' (t := -Real.pi)
      (fun w hw => ⟨hw, by rw [mem_ofPred_eq, mem_ofPred_eq, iV, h2i, hw, show -Real.pi + 2 * Real.pi - Real.pi = 0 by ring, abs_zero]; exact hpi.le⟩)
      (fun w hw => hYc.wr_const hV' isOpen_Hp convex_Hp.isPreconnected hw h1Hp)
    · rw [wr_comb hf hg isOpen_Hp hYe eb' h1Hp] at hw
      exact (mul_eq_zero.1 hw).resolve_right (hW _ h1Hp)
    · obtain ⟨C, X, hC, h5⟩ := tU
      refine ⟨C + C, max X 2, by positivity, fun w hw hX => ?_⟩
      have hX1 := (le_max_left _ _).trans hX
      have hX2 := (le_max_right _ _).trans hX
      have hwH : w ∈ Hp := show 1 < w.re by linarith
      have hre : (w + 2 * Real.pi * I).re = w.re := by simp
      obtain ⟨c1, c2⟩ := h5 w (by rw [mem_ofPred_eq, iU, hw, abs_neg, abs_of_pos hpi]) hX1
      obtain ⟨c3, c4⟩ := h5 (w + 2 * Real.pi * I) (by rw [mem_ofPred_eq, iU, h2i, hw, abs_of_pos (by linarith)]; linarith) (by rwa [hre])
      rw [exp_periodic] at c4
      rw [hre] at c3
      have hfac : outFactor (lam / 2) (w + 2 * Real.pi * I + (Real.log ρ : ℂ)) = κ * outFactor (lam / 2) (w + (Real.log ρ : ℂ)) := by
        unfold outFactor
        rw [show w + 2 * Real.pi * I + (Real.log ρ : ℂ) = w + (Real.log ρ : ℂ) + 2 * Real.pi * I by ring, exp_periodic, hκd, ← exp_add]
        congr 1; push_cast; ring
      simp only [hfac] at c3 c4
      have hdY : deriv (fun w => κ * U (w + 2 * Real.pi * I) + -1 * U w) w = κ * deriv U (w + 2 * Real.pi * I) + -1 * deriv U w := by
        rw [hU'.deriv_comb hU isOpen_Hp _ _ hwH, deriv_comp_add_const]
      constructor
      · refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans ((add_le_add c3 c1).trans (le_of_eq (add_mul C C _).symm)))
        congr 1; ring
      · rw [hdY]
        refine le_trans (le_of_eq ?_) ((norm_sub_le _ _).trans (add_le_add c4 c2))
        congr 1; ring
  -- the two halves
  have hb2 : (b₁ * μ * conj (b₂ * μ')).im = 0 := by
    have h5 : μ * conj μ' = ((e * normSq ω : ℝ) : ℂ) := by
      rw [hμ, hμ']; simp only [map_mul, map_div₀, conj_ofReal]; push_cast; rw [← mul_conj]; field_simp
    rw [map_mul, show b₁ * μ * (conj b₂ * conj μ') = μ * conj μ' * (b₁ * conj b₂) by ring, h5, im_ofReal_mul, hb, mul_zero]
  obtain ⟨D₁, hD10, c1⟩ := cross_two ha hb hD1
  obtain ⟨D₂, hD20, c2⟩ := cross_two ha hb2 hD2
  obtain ⟨D₃, hD30, c3⟩ := cross_der ha hb hD1
  obtain ⟨D₄, hD40, c4⟩ := cross_der ha hb2 hD2
  obtain ⟨C₁, X₁, hC1, d1⟩ := tU.prod hρ tV hD
  obtain ⟨C₂, X₂, hC2, d2⟩ := tU.prod hρ tV' hD'
  obtain ⟨C₃, X₃, hC3, d3⟩ := tail_der (abs_one) (by norm_num) tU hρ tV hD
  obtain ⟨C₄, X₄, hC4, d4⟩ := tail_der (abs_one) (by norm_num) tU hρ tV' hD'
  have hdc : ∀ {h : ℂ → ℂ} {x y w : ℂ}, w ∈ Hp → EqOn h (fun w => x * f w + y * g w) Hp → deriv h w = x * deriv f w + y * deriv g w := by
    intro h x y w hw e
    rw [(e.eventuallyEq_of_mem (isOpen_Hp.mem_nhds hw)).deriv_eq, hf.deriv_comb hg isOpen_Hp x y hw]
  refine ⟨D₁ * C₁ + D₂ * C₂ + D₃ * C₃ + D₄ * C₄, max 2 (max (max X₁ X₂) (max X₃ X₄)), fun w hX hw => ?_⟩
  have hX2 := (le_max_left _ _).trans hX
  have hX' := (le_max_right _ _).trans hX
  have hXa := (le_max_left _ _).trans hX'
  have hXb := (le_max_right _ _).trans hX'
  have hwH : w ∈ Hp := show 1 < w.re by linarith
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have hexp := Real.exp_pos (-w.re)
  have p1 := mul_nonneg hD10 hC1
  have p2 := mul_nonneg hD20 hC2
  have p3 := mul_nonneg hD30 hC3
  have p4 := mul_nonneg hD40 hC4
  have h5 := ea hwH
  have h5' := hdc hwH ea
  simp only at h5
  rcases le_total 0 w.im with hi | hi
  · have hin : w ∈ {w : ℂ | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} ∩ {w : ℂ | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi} :=
      ⟨by rwa [mem_ofPred_eq, iU], by rw [mem_ofPred_eq, iV]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    have h6 := eb hwH
    have h6' := hdc hwH eb
    simp only at h6
    constructor
    · refine (c1 (f w) (g w)).trans ?_
      rw [← h5, ← h6]
      have := mul_le_mul_of_nonneg_left (d1 w hin ((le_max_left _ _).trans hXa)) hD10
      nlinarith [mul_nonneg p2 hexp.le, mul_nonneg p3 hexp.le, mul_nonneg p4 hexp.le]
    · refine (c3 (f w) (g w) (deriv f w) (deriv g w)).trans ?_
      rw [← h5, ← h6, ← h5', ← h6']
      have := mul_le_mul_of_nonneg_left (d3 w hin ((le_max_left _ _).trans hXb)) hD30
      linarith
  · have hin : w ∈ {w : ℂ | |(w + (Real.log ρ : ℂ)).im| ≤ Real.pi} ∩ {w : ℂ | w + 2 * Real.pi * I ∈ {w : ℂ | |(w + (Real.log ρ - Real.pi * I : ℂ)).im| ≤ Real.pi}} :=
      ⟨by rwa [mem_ofPred_eq, iU], by rw [mem_ofPred_eq, mem_ofPred_eq, iV, h2i]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩
    have h6 := eb' hwH
    have h6' := hdc hwH eb'
    simp only at h6
    constructor
    · refine (c2 (f w) (g w)).trans ?_
      rw [← h5, ← h6]
      have := mul_le_mul_of_nonneg_left (d2 w hin ((le_max_right _ _).trans hXa)) hD20
      nlinarith [mul_nonneg p1 hexp.le, mul_nonneg p3 hexp.le, mul_nonneg p4 hexp.le]
    · refine (c4 (f w) (g w) (deriv f w) (deriv g w)).trans ?_
      rw [← h5, ← h6, ← h5', ← h6']
      have := mul_le_mul_of_nonneg_left (d4 w hin ((le_max_right _ _).trans hXb)) hD40
      linarith

end ZeroWaves.Tl
