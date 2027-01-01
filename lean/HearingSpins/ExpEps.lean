/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the energy to first order in `ρ`. The error of the approximate solution is
orthogonal, along a period, to the solution with the inverse multiplier.
-/
import HearingSpins.ExpRight

namespace HearingSpins.ExpEps

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm ExpLeft ExpRight

theorem pt_deriv {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G RH) {s : ℝ} (hs : 0 < s) (t : ℝ) : HasDerivAt (fun t : ℝ => G (pt s t)) (I * deriv G (pt s t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => pt s t) I t := by
    have := ((hasDerivAt_id t).ofReal_comp.mul_const I).const_add (s : ℂ)
    simpa [pt] using this
  have := (hd1 hG (pt_mem hs t)).scomp t h1
  exact this

theorem pt_cont {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G RH) {s : ℝ} (hs : 0 < s) : Continuous fun t : ℝ => G (pt s t) :=
  continuous_iff_continuousAt.2 fun t => (pt_deriv hG hs t).continuousAt

/-- The Wronskian of a forced solution and an exact solution with inverse multipliers. -/
theorem wron_int {q h f₁ u : ℂ → ℂ} {μ ν : ℂ} (hf : FSol q h f₁) (hu : Sol q u) (hμ : HasMultiplier μ f₁) (hν : HasMultiplier ν u) (h1 : μ * ν = 1)
    {s : ℝ} (hs : 0 < s) : Continuous (fun t : ℝ => h (pt s t) * u (pt s t)) ∧ ∫ t in (0 : ℝ)..2 * Real.pi, h (pt s t) * u (pt s t) = 0 := by
  set G : ℂ → ℂ := fun w => deriv f₁ w * u w - f₁ w * deriv u w with hGd
  have hG : DifferentiableOn ℂ G RH := ((hf.1.deriv isOpen_RH).fun_mul hu.1).fun_sub (hf.1.fun_mul (hu.1.deriv isOpen_RH))
  have hd : ∀ w ∈ RH, deriv G w = h w * u w := fun w hw => by
    rw [(((hd2 hf.1 hw).fun_mul (hd1 hu.1 hw)).fun_sub ((hd1 hf.1 hw).fun_mul (hd2 hu.1 hw))).deriv, hf.2 w hw, hu.2 w hw]; ring
  have hc : Continuous fun t : ℝ => deriv G (pt s t) := pt_cont (hG.deriv isOpen_RH) hs
  have he : (fun t : ℝ => h (pt s t) * u (pt s t)) = fun t : ℝ => deriv G (pt s t) := funext fun t => (hd _ (pt_mem hs t)).symm
  rw [he]
  refine ⟨hc, ?_⟩
  have h2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => pt_deriv hG hs t) ((hc.const_mul I).intervalIntegrable 0 (2 * Real.pi))
  have e0 : pt s 0 = s := by simp [pt]
  have e1 : pt s (2 * Real.pi) = s + per := by unfold pt per; push_cast; ring
  have hsm : (s : ℂ) ∈ RH := real_mem hs
  have e2 : G (s + per) = G s := by
    have a1 : f₁ (s + per) = _ := hμ s hsm
    have a2 : u (s + per) = _ := hν s hsm
    simp only [hGd]
    rw [a1, a2, mult_deriv hμ hsm, mult_deriv hν hsm]
    linear_combination (deriv f₁ s * u s - f₁ s * deriv u s) * h1
  rw [intervalIntegral.integral_const_mul, e0, e1, e2, sub_self] at h2
  exact (mul_eq_zero.1 h2).resolve_left I_ne_zero

/-- The size of the forcing term with the main term taken away. -/
theorem rest_bound {ρ T x P K N₀ : ℝ} {δ b e F F' G Fn u r q : ℂ} (hρ : 0 ≤ ρ) (hT : 1 ≤ T) (hP : 1 ≤ P) (hK : 0 ≤ K) (hN₀ : 0 ≤ N₀) (hx : ρ ≤ x) (hx1 : x ≤ 1)
    (hδ : ‖δ‖ ≤ 2 * T * x) (hb : ‖b‖ ≤ T) (he : ‖e‖ ≤ T) (hF : ‖F‖ ≤ P * T) (hF' : ‖F'‖ ≤ P * T) (hG : ‖G‖ ≤ ‖b‖ * (‖F'‖ + ‖F‖)) (hFn : ‖Fn‖ ≤ P * T)
    (hu : ‖u - Fn‖ ≤ P * T ^ 2 * x) (hr : ‖r‖ ≤ K * ρ ^ 2) (hq : ‖q‖ ≤ N₀) :
    ‖δ * (F * Fn) + -((r + δ) * (F + ρ * G) + (ρ : ℂ) ^ 2 * ((q + e) * G)) * u‖ ≤ (2 * P ^ 2 + 8 * P ^ 2 + 6 * K * P ^ 2 + 4 * (N₀ + 1) * P ^ 2) * T ^ 5 * x ^ 2 := by
  have hx0 : 0 ≤ x := hρ.trans hx
  have hT0 : 0 ≤ T := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hG' : ‖G‖ ≤ 2 * P * T ^ 2 := by
    calc _ ≤ T * (P * T + P * T) := hG.trans (by gcongr)
      _ = _ := by ring
  have hT12 : T ≤ T ^ 2 := by nlinarith
  have hu' : ‖u‖ ≤ 2 * P * T ^ 2 := by
    calc ‖u‖ = ‖Fn + (u - Fn)‖ := by congr 1; ring
      _ ≤ P * T + P * T ^ 2 * x := (norm_add_le _ _).trans (add_le_add hFn hu)
      _ ≤ P * T ^ 2 + P * T ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have hFG : ‖F + ρ * G‖ ≤ 3 * P * T ^ 2 := by
    calc _ ≤ ‖F‖ + ρ * ‖G‖ := (norm_add_le _ _).trans (by rw [norm_mul, Complex.norm_of_nonneg hρ])
      _ ≤ P * T ^ 2 + 1 * (2 * P * T ^ 2) := by gcongr; exacts [hF.trans (by gcongr), hx.trans hx1]
      _ = _ := by ring
  have hqe : ‖q + e‖ ≤ (N₀ + 1) * T := by
    refine (norm_add_le _ _).trans ?_
    nlinarith
  have e1 : δ * (F * Fn) + -((r + δ) * (F + ρ * G) + (ρ : ℂ) ^ 2 * ((q + e) * G)) * u =
      -(δ * (F * (u - Fn)) + δ * (ρ * (G * u)) + r * ((F + ρ * G) * u) + (ρ : ℂ) ^ 2 * ((q + e) * (G * u))) := by ring
  rw [e1, norm_neg]
  have t1 : ‖δ * (F * (u - Fn))‖ ≤ 2 * P ^ 2 * T ^ 4 * x ^ 2 := by
    rw [norm_mul, norm_mul]
    calc _ ≤ 2 * T * x * (P * T * (P * T ^ 2 * x)) := by gcongr
      _ = _ := by ring
  have t2 : ‖δ * (ρ * (G * u))‖ ≤ 8 * P ^ 2 * T ^ 5 * x ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_of_nonneg hρ]
    calc _ ≤ 2 * T * x * (x * (2 * P * T ^ 2 * (2 * P * T ^ 2))) := by gcongr
      _ = _ := by ring
  have t3 : ‖r * ((F + ρ * G) * u)‖ ≤ 6 * K * P ^ 2 * T ^ 4 * x ^ 2 := by
    rw [norm_mul, norm_mul]
    calc _ ≤ K * x ^ 2 * (3 * P * T ^ 2 * (2 * P * T ^ 2)) := by gcongr; exact hr.trans (by gcongr)
      _ = _ := by ring
  have t4 : ‖(ρ : ℂ) ^ 2 * ((q + e) * (G * u))‖ ≤ 4 * (N₀ + 1) * P ^ 2 * T ^ 5 * x ^ 2 := by
    rw [norm_mul, norm_mul, norm_mul, norm_pow, Complex.norm_of_nonneg hρ]
    calc _ ≤ x ^ 2 * ((N₀ + 1) * T * (2 * P * T ^ 2 * (2 * P * T ^ 2))) := by gcongr
      _ = _ := by ring
  have h45 : T ^ 4 ≤ T ^ 5 := pow_le_pow_right₀ hT (by norm_num)
  have t1' : 2 * P ^ 2 * T ^ 4 * x ^ 2 ≤ 2 * P ^ 2 * T ^ 5 * x ^ 2 := by gcongr
  have t3' : 6 * K * P ^ 2 * T ^ 4 * x ^ 2 ≤ 6 * K * P ^ 2 * T ^ 5 * x ^ 2 := by gcongr
  refine (norm_add₄_le).trans ?_
  linarith

/-- **The energy to first order.** -/
theorem eps_bound (m : ℕ) (n lam Z Λ : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ T : ℝ) (E σ : ℂ) (f g : ℂ → ℂ), 0 ≤ ρ → ρ + ‖E - σ ^ 2 / 4‖ ≤ 1 →
    ‖E‖ ≤ Λ → ‖σ ^ 2 / 4‖ ≤ Λ → ‖σ‖ ≤ Z → σ.im ≠ 0 → σ ^ 2 - 1 ≠ 0 → Sol (qR m n lam ρ E) f → Sol (qR m n lam ρ E) g → HasMultiplier (mu σ) f →
    HasMultiplier (mu (-σ)) g → (f (1 : ℝ), deriv f (1 : ℝ)) ≠ 0 → (g (1 : ℝ), deriv g (1 : ℝ)) ≠ 0 → 1 ≤ T → ‖br m n σ‖ ≤ T → ‖e1 m n lam σ‖ ≤ T →
    dat (ks (lam / 2) σ) (1 : ℝ) ≤ T → dat (ks (lam / 2) (-σ)) (1 : ℝ) ≤ T → ‖mu σ - mu (-σ)‖⁻¹ ≤ T →
    ‖E - σ ^ 2 / 4 - ρ * e1 m n lam σ‖ ≤ C * T ^ 5 * (ρ + ‖E - σ ^ 2 / 4‖) ^ 2 := by
  obtain ⟨M, hM, hrest⟩ := qR_bounds m n lam Λ
  obtain ⟨K, hK, hr2⟩ := r2_le m n lam
  have hs : (0 : ℝ) < 1 := one_pos
  have hsm : ((1 : ℝ) : ℂ) ∈ RH := real_mem hs
  set M₁ := M + Real.exp (1 + 1) ^ 2 + |lam| * Real.exp (1 + 1) with hM₁d
  have hM₁ : 0 ≤ M₁ := by positivity
  obtain ⟨C₀, hC₀, hside⟩ := side hs Z hM₁
  set G₁ := gc (2 * Real.pi) M₁ with hG₁
  have hg1 : 1 ≤ G₁ := one_le_gc (by positivity) hM₁
  set P := G₁ + G₁ ^ 2 * (C₀ * M + M) with hP
  have hP1 : 1 ≤ P := by have : 0 ≤ G₁ ^ 2 * (C₀ * M + M) := by positivity
                         linarith
  set N₀ := |m ^ 2 - n ^ 2| with hN₀
  refine ⟨2 * P ^ 2 + 8 * P ^ 2 + 6 * K * P ^ 2 + 4 * (N₀ + 1) * P ^ 2, by positivity, ?_⟩
  intro ρ T E σ f g h0 hx1 hE hE₀ hσZ hσ hσ1 hf hg hμ hν hf0 hg0 hT hbT heT hd1 hd2 hmuT
  have hσ' : (-σ).im ≠ 0 := by simpa using hσ
  obtain ⟨hF, hFm, -, -⟩ := (right_model m n lam).1 σ hσ
  obtain ⟨hF', hFm', -, -⟩ := (right_model m n lam).1 (-σ) hσ'
  rw [neg_sq] at hF'
  have hprod := ExpMeanR.mean_prod (lam / 2) σ 1
  set F := ks (lam / 2) σ
  set F' := ks (lam / 2) (-σ)
  set b := br m n σ
  set e := e1 m n lam σ
  set δ := E - σ ^ 2 / 4 - ρ * e with hδ
  set x := ρ + ‖E - σ ^ 2 / 4‖ with hx
  have hx0 : ρ ≤ x := by linarith [norm_nonneg (E - σ ^ 2 / 4)]
  have h1 : ρ ≤ 1 := hx0.trans hx1
  have hxn : 0 ≤ x := h0.trans hx0
  have hT0 : 0 ≤ T := by linarith
  have hseg : ∀ w ∈ segment ℝ (((1 : ℝ) : ℝ) : ℂ) (((1 : ℝ) : ℝ) + per), 1 ≤ w.re := fun w hw => (seg_re le_rfl le_rfl (Or.inl hw)).1
  have hq1 : ∀ w ∈ segment ℝ ((1 : ℝ) : ℂ) ((1 : ℝ) + per), ‖qR m n lam ρ E w‖ ≤ M₁ := fun w hw =>
    seg_bound le_rfl le_rfl (hrest ρ E h0 h1 hE).2.1 w (Or.inl hw)
  have hq2 : ∀ w ∈ segment ℝ ((1 : ℝ) : ℂ) ((1 : ℝ) + per), ‖qR m n lam 0 (σ ^ 2 / 4) w‖ ≤ M₁ := fun w hw =>
    seg_bound le_rfl le_rfl (hrest 0 _ le_rfl zero_le_one hE₀).2.1 w (Or.inl hw)
  have hq3 : ∀ w ∈ segment ℝ ((1 : ℝ) : ℂ) ((1 : ℝ) + per), ‖qR m n lam ρ E w - qR m n lam 0 (σ ^ 2 / 4) w‖ ≤ M * x := fun w hw => by
    have := (hrest ρ E h0 h1 hE).2.2 0 (σ ^ 2 / 4) le_rfl zero_le_one w (hseg w hw)
    rwa [sub_zero, abs_of_nonneg h0] at this
  obtain ⟨a, ha, -⟩ := hside _ _ g f F' (-σ) (-σ) (M * x) (by rwa [norm_neg]) (by rwa [norm_neg]) (by rw [sub_self, norm_zero]; positivity)
    (qR_diff m n lam h0 h1 E) hg hf hF' hν (by rwa [neg_neg]) hFm' (mu_ne hσ') hg0 hf0 hq1 hq2 hq3
  rw [neg_neg, norm_sub_rev, div_eq_mul_inv] at ha
  set u : ℂ → ℂ := fun w => a * g w with hu
  have huS : Sol (qR m n lam ρ E) u := hg.smul a
  have hd10 := dat_nonneg F ((1 : ℝ) : ℂ)
  have hd20 := dat_nonneg F' ((1 : ℝ) : ℂ)
  have ha' : dat (fun w => u w - F' w) ((1 : ℝ) : ℂ) ≤ C₀ * M * T ^ 2 * x := by
    calc _ ≤ C₀ * (M * x * T * T) := ha.trans (by gcongr)
      _ = _ := by ring
  have hG12 : G₁ ≤ P := by have : 0 ≤ G₁ ^ 2 * (C₀ * M + M) := by positivity
                           linarith
  have k1 : ∀ w ∈ segment ℝ ((1 : ℝ) : ℂ) ((1 : ℝ) + per), dat F w ≤ P * T := fun w hw => by
    have := sol_bound hF hsm (per_mem hsm) hM₁ hq2 hw
    rw [add_sub_cancel_left, norm_per] at this
    exact this.trans (by gcongr)
  have k2 : ∀ w ∈ segment ℝ ((1 : ℝ) : ℂ) ((1 : ℝ) + per), dat F' w ≤ P * T := fun w hw => by
    have := sol_bound hF' hsm (per_mem hsm) hM₁ hq2 hw
    rw [add_sub_cancel_left, norm_per] at this
    exact this.trans (by gcongr)
  have hT12 : T ≤ T ^ 2 := by nlinarith
  have k3 : ∀ w ∈ segment ℝ ((1 : ℝ) : ℂ) ((1 : ℝ) + per), ‖u w - F' w‖ ≤ P * T ^ 2 * x := fun w hw => by
    have := sol_diff huS hF' hsm (per_mem hsm) hM₁ (δ := M * x) (by positivity) hq1 hq2 hq3 hw
    rw [add_sub_cancel_left, norm_per] at this
    refine ((norm_le_dat (fun w => u w - F' w) w).trans this).trans ?_
    calc _ ≤ G₁ ^ 2 * (C₀ * M * T ^ 2 * x + M * x * T ^ 2) := by gcongr; exact hd2.trans hT12
      _ = G₁ ^ 2 * (C₀ * M + M) * T ^ 2 * x := by ring
      _ ≤ _ := by gcongr; linarith
  have hδT : ‖δ‖ ≤ 2 * T * x := by
    calc _ ≤ ‖E - σ ^ 2 / 4‖ + ρ * ‖e‖ := (norm_sub_le _ _).trans (by rw [norm_mul, Complex.norm_of_nonneg h0])
      _ ≤ T * x + x * T := by
        gcongr
        have : 1 * x ≤ T * x := by gcongr
        linarith
      _ = _ := by ring
  have hpert : FSol (qR m n lam ρ E) (hR m n lam ρ δ b e F) (fun w => F w + ρ * gR b F w) :=
    perturbed (q := qR m n lam ρ E) (r := fun w => r2 m n lam ρ (exp (-w)) + δ) (ρ := (ρ : ℂ)) (q₁ := fun w => (m ^ 2 - n ^ 2) * exp (-w)) hF (right_eq m n lam hσ1 hF)
      (fun w _ => qR_split m n lam ρ E e w σ)
  have hGm := ExpMeanR.gR_mult (b := b) hFm
  have hmu : HasMultiplier (mu σ) (fun w => F w + ρ * gR b F w) := fun w hw => by
    have a1 := hFm w hw
    have a2 := hGm w hw
    simp only at a1 a2 ⊢
    rw [a1, a2]; ring
  obtain ⟨w1, w2⟩ := wron_int hpert huS hmu (mult_smul hν a) (by rw [mu_neg, mul_inv_cancel₀ (mu_ne_zero σ)]) hs
  have hc : Continuous fun t : ℝ => F (pt 1 t) * F' (pt 1 t) := (pt_cont hF.1 hs).mul (pt_cont hF'.1 hs)
  have key : δ * (2 * Real.pi) = ∫ t in (0 : ℝ)..2 * Real.pi, (δ * (F (pt 1 t) * F' (pt 1 t)) + hR m n lam ρ δ b e F (pt 1 t) * u (pt 1 t)) := by
    rw [intervalIntegral.integral_add ((hc.const_mul δ).intervalIntegrable _ _) (w1.intervalIntegrable _ _), w2, add_zero, intervalIntegral.integral_const_mul, hprod]
  have hπ := Real.pi_pos
  have hb2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 2 * Real.pi)
    (f := fun t => δ * (F (pt 1 t) * F' (pt 1 t)) + hR m n lam ρ δ b e F (pt 1 t) * u (pt 1 t)) (C := (2 * P ^ 2 + 8 * P ^ 2 + 6 * K * P ^ 2 + 4 * (N₀ + 1) * P ^ 2) * T ^ 5 * x ^ 2) fun t ht => by
      rw [uIoc_of_le (by positivity)] at ht
      have hw := pt_seg (s := 1) ⟨ht.1.le, ht.2⟩
      set w := pt 1 t
      have hh := expneg_half (hseg w hw)
      refine rest_bound h0 hT hP1 hK (abs_nonneg _) hx0 hx1 hδT hbT heT ((norm_le_dat F w).trans (k1 w hw)) ((norm_deriv_le_dat F w).trans (k1 w hw)) ?_
        ((norm_le_dat F' w).trans (k2 w hw)) (k3 w hw) (hr2 ρ _ h0 h1 hh) ?_
      · have e2 : gR b F w = b * (exp (-w) * deriv F w + exp (-w) * F w / 2) := by simp only [gR, form]; ring
        rw [e2, norm_mul]
        gcongr
        refine (norm_add_le _ _).trans ?_
        rw [norm_div, norm_mul, norm_mul, Complex.norm_two]
        nlinarith [norm_nonneg (F w), norm_nonneg (deriv F w)]
      · have e1 : ((m : ℂ) ^ 2 - (n : ℂ) ^ 2) = ((m ^ 2 - n ^ 2 : ℝ) : ℂ) := by push_cast; rfl
        have h5 := abs_nonneg ((m : ℝ) ^ 2 - n ^ 2)
        have e3 : ‖((m : ℂ) ^ 2 - (n : ℂ) ^ 2) * exp (-w)‖ ≤ |(m : ℝ) ^ 2 - n ^ 2| := by
          rw [norm_mul, e1, norm_real, Real.norm_eq_abs]; nlinarith
        simpa using e3
  rw [← key, norm_mul, sub_zero, abs_of_pos (by positivity), show ‖(2 * Real.pi : ℂ)‖ = 2 * Real.pi by simp [abs_of_pos hπ]] at hb2
  exact le_of_mul_le_mul_right hb2 (by positivity)

end HearingSpins.ExpEps
