/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the bound `K = O(e^(-Re w))` for `|Im w| ≤ π`
if the growing coefficients have a real ratio. The translation by `2πi` shows that the decaying solution on the lines `Im w = ±π` has a real ratio too.
-/
import PhaseRule.LinearTestInf

namespace PhaseRule.LinearTest

open Complex Filter Topology Set ComplexConjugate HalfStrip

variable {m n lam ρ : ℝ} {E μ μ' : ℂ} {f g : ℂ → ℂ}

/-- The algebra of the translation: real ratios pass from `U` to the solution on the next line. -/
theorem real_step {a₁ a₂ b₁ b₂ μ μ' : ℂ} {p₁ p₂ s e : ℝ} {ω : ℂ} (hω : ω ≠ 0) (hs : s ≠ 0) (he : e ≠ 0) (hp1 : p₁ ≠ 0) (hp2 : p₂ ≠ 0)
    (ha : (a₁ * conj a₂).im = 0) (h0 : a₁ ≠ 0 ∨ a₂ ≠ 0) (hμ : μ = ω * s) (hμ' : μ' = e * ω / s)
    (h : a₁ * p₁ * (b₂ * μ') - a₂ * p₂ * (b₁ * μ) = 0) : (b₁ * conj b₂).im = 0 := by
  have hsC : (s : ℂ) ≠ 0 := ofReal_ne_zero.2 hs
  have h1 : ((p₁ * e : ℝ) : ℂ) * (a₁ * b₂) = ((p₂ * s ^ 2 : ℝ) : ℂ) * (a₂ * b₁) := by
    rw [hμ, hμ'] at h
    refine mul_left_cancel₀ hω ?_
    field_simp at h
    push_cast
    linear_combination h
  have hpe : ((p₁ * e : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_ne_zero hp1 he)
  have hps : ((p₂ * s ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 (mul_ne_zero hp2 (pow_ne_zero 2 hs))
  by_cases ha1 : a₁ = 0
  · have ha2 : a₂ ≠ 0 := h0.resolve_left (not_not.2 ha1)
    rw [ha1, zero_mul, mul_zero] at h1
    have : b₁ = 0 := by
      rcases mul_eq_zero.1 h1.symm with h2 | h2
      · exact absurd h2 hps
      · exact (mul_eq_zero.1 h2).resolve_left ha2
    rw [this, zero_mul, zero_im]
  by_cases ha2 : a₂ = 0
  · rw [ha2, zero_mul, mul_zero] at h1
    have : b₂ = 0 := by
      rcases mul_eq_zero.1 h1 with h2 | h2
      · exact absurd h2 hpe
      · exact (mul_eq_zero.1 h2).resolve_left ha1
    rw [this, map_zero, mul_zero, zero_im]
  -- both are nonzero, and `a₁ ā₂` is a real number `r ≠ 0`
  obtain ⟨r, hr⟩ : ∃ r : ℝ, a₁ * conj a₂ = r := ⟨(a₁ * conj a₂).re, Complex.ext (by simp) (by rw [ha, ofReal_im])⟩
  have hr0 : r ≠ 0 := fun h => mul_ne_zero ha1 (mt (map_eq_zero _).1 ha2) (by rw [hr, h, ofReal_zero])
  have h2 : ((p₁ * e * r : ℝ) : ℂ) * (b₁ * conj b₂) = ((p₂ * s ^ 2 * normSq a₂ * normSq b₁ : ℝ) : ℂ) := by
    have hc := congrArg conj h1
    simp only [map_mul, conj_ofReal] at hc
    have hr' : conj a₁ * a₂ = r := by rw [← conj_ofReal r, ← hr]; simp
    push_cast at hc ⊢
    rw [← mul_conj a₂, ← mul_conj b₁, ← hr']
    linear_combination (a₂ * b₁) * hc
  have h3 := congrArg im h2
  rw [im_ofReal_mul, ofReal_im] at h3
  exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (mul_ne_zero hp1 he) hr0)

/-- The bound at infinity. -/
theorem Pair.at_infinity (P : Pair m n lam ρ E μ μ' f g) (hρ : 0 < ρ) {ω : ℂ} {s e r : ℝ} (hω : ω ≠ 0) (hμ : μ = ω * s) (hμ' : μ' = e * ω / s)
    (hs : s ≠ 0) (hs1 : s ^ 2 ≠ 1) (he : e ^ 2 = 1) (hr : r ^ 2 = 1)
    (hκ : exp (Real.pi * I * (lam / 2 + 1)) * ω = r) {B B' : ℂ} (hB : (B * conj B').im = 0) (gf : GrowsLike lam ρ f B) (gg : GrowsLike lam ρ g B') :
    ∃ C X, ∀ w : ℂ, X ≤ w.re → |w.im| ≤ Real.pi → |(f w * conj (g w)).im| ≤ C * Real.exp (-w.re) := by
  have hpi := Real.pi_pos
  have hsub := Hp_sub.trans Rp_sub
  have hq := (differentiableOn_coeff (m := m) (n := n) (lam := lam) (ρ := ρ) (E := E)).mono hsub
  have hf := P.sf.mono hsub
  have hg := P.sg.mono hsub
  have h1Hp : (2 : ℂ) ∈ Hp := by simp [Hp]
  have hW := fun w hw => P.wr w (hsub hw)
  have elog : exp (Real.log ρ : ℂ) = ρ := by rw [← ofReal_exp, Real.exp_log hρ]
  have h1 : exp (Real.log ρ : ℂ) = ((1 : ℝ) : ℂ) * ρ := by rw [elog]; simp
  have h2 : exp (Real.log ρ - Real.pi * I : ℂ) = ((-1 : ℝ) : ℂ) * ρ := by rw [exp_sub, elog, exp_pi_mul_I]; push_cast; ring
  have h3 : (Real.log ρ : ℂ).re = Real.log ρ := ofReal_re _
  have h4 : (Real.log ρ - Real.pi * I : ℂ).re = Real.log ρ := by simp
  obtain ⟨U, hU, tU⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := lam / 2) h3 h1 (by norm_num) (by ring)
  obtain ⟨V, hV, tV⟩ := exists_tail (m := m) (n := n) (lam := lam) (E := E) (k := -(lam / 2)) h4 h2 (by norm_num) (by ring)
  have hD := dual_out (k := lam / 2) hρ h1 h2 h3 h4
  have iU : ∀ w : ℂ, (w + (Real.log ρ : ℂ)).im = w.im := fun w => by simp
  have iV : ∀ w : ℂ, (w + (Real.log ρ - Real.pi * I : ℂ)).im = w.im - Real.pi := fun w => by simp; ring
  have h2i : ∀ w : ℂ, (w + 2 * Real.pi * I).im = w.im + 2 * Real.pi := fun w => by simp
  have h2r : ∀ w ∈ Hp, w + 2 * Real.pi * I ∈ Hp := fun w hw => by simpa [Hp] using hw
  -- the solution for the lower half
  have hV' : Sol Hp (fun w => coeff m n lam ρ w + E) fun w => V (w + 2 * Real.pi * I) :=
    ((hV.shift _).mono h2r).congr_coeff fun w _ => by simp only [coeff_period]
  have hU' : Sol Hp (fun w => coeff m n lam ρ w + E) fun w => U (w + 2 * Real.pi * I) :=
    ((hU.shift _).mono h2r).congr_coeff fun w _ => by simp only [coeff_period]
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
    rw [this, P.mf w (Hp_sub hw), P.mg w (Hp_sub hw)]; ring
  have ea' : EqOn (fun w => U (w + 2 * Real.pi * I)) (fun w => a₁ * μ * f w + a₂ * μ' * g w) Hp := fun w hw => by
    have := ea (h2r w hw)
    simp only at this ⊢
    rw [this, P.mf w (Hp_sub hw), P.mg w (Hp_sub hw)]; ring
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
  obtain ⟨C₁, X₁, hC1, d1⟩ := tU.prod hρ tV hD
  obtain ⟨C₂, X₂, hC2, d2⟩ := tU.prod hρ tV' hD'
  refine ⟨D₁ * C₁ + D₂ * C₂, max 2 (max X₁ X₂), fun w hX hw => ?_⟩
  have hX2 := (le_max_left _ _).trans hX
  have hX' := (le_max_right _ _).trans hX
  have hwH : w ∈ Hp := show 1 < w.re by linarith
  obtain ⟨hw1, hw2⟩ := abs_le.1 hw
  have hexp := Real.exp_pos (-w.re)
  rcases le_total 0 w.im with hi | hi
  · refine (c1 (f w) (g w)).trans ?_
    have h5 := ea hwH
    have h6 := eb hwH
    simp only at h5 h6
    rw [← h5, ← h6]
    calc _ ≤ D₁ * (C₁ * Real.exp (-w.re)) := mul_le_mul_of_nonneg_left (d1 w ⟨by rwa [mem_ofPred_eq, iU], by
            rw [mem_ofPred_eq, iV]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩ ((le_max_left _ _).trans hX')) hD10
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD20 hC2) hexp.le]
  · refine (c2 (f w) (g w)).trans ?_
    have h5 := ea hwH
    have h6 := eb' hwH
    simp only at h5 h6
    rw [← h5, ← h6]
    calc _ ≤ D₂ * (C₂ * Real.exp (-w.re)) := mul_le_mul_of_nonneg_left (d2 w ⟨by rwa [mem_ofPred_eq, iU], by
            rw [mem_ofPred_eq, mem_ofPred_eq, iV, h2i]; exact abs_le.2 ⟨by linarith, by linarith⟩⟩ ((le_max_right _ _).trans hX')) hD20
      _ ≤ _ := by nlinarith [mul_nonneg (mul_nonneg hD10 hC1) hexp.le]

end PhaseRule.LinearTest
