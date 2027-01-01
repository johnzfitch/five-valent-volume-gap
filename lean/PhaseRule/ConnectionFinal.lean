/-
The statement `connection` from the two unperturbed families of solutions and the bounds for their coefficients.
-/
import PhaseRule.ConnectionAssemble

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The equation between the coefficients and the two functions of the statement. -/
theorem ratio_identity {γf γg βf βg M M' N N' e a a' b b' Q₁ : ℂ} (hM : M ≠ 0) (hM' : M' ≠ 0) (he : e ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0)
    (hb' : b' ≠ 0) (hβf : βf ≠ 0) (hβg : βg ≠ 0) (hγg : γg ≠ 0) (hN : N = e * M) (hN' : N' = e⁻¹ * M') (hQ : Q₁ = b * a / (b' * a')) :
    (γf / βf) / (γg / βg) = e ^ 2 * Q₁ * ((γf / N / b) * (βg / M' / a) / ((βf / M / a') * (γg / N' / b'))) := by
  subst hN hN' hQ
  field_simp

theorem eta_identity {γf γg βf βg M M' N N' a a' b b' : ℂ} (hM : M ≠ 0) (hM' : M' ≠ 0) (hN : N ≠ 0) (hN' : N' ≠ 0) (ha : a ≠ 0) (ha' : a' ≠ 0) (hb : b ≠ 0)
    (hb' : b' ≠ 0) (hβf : βf ≠ 0) (hγg : γg ≠ 0) :
    ((γf / N / b) * (βg / M' / a) / ((βf / M / a') * (γg / N' / b'))) = (γf / N) * (βg / M') / ((βf / M) * (γg / N')) / (b * a / (b' * a')) := by
  field_simp

theorem calG_continuousAt (D : Fin 3 → ℝ) {z : ℂ} (hz : z.im ≠ 0) : ContinuousAt (calG D) z ∧ calG D z ≠ 0 := by
  have hG : ∀ w : ℂ, w.im ≠ 0 → ContinuousAt Gamma w ∧ Gamma w ≠ 0 := fun w hw => by
    have h : ∀ k : ℕ, w ≠ -k := fun k h => hw (by rw [h]; simp)
    exact ⟨(differentiableAt_Gamma w h).continuousAt, Gamma_ne_zero h⟩
  have h1 : (1 + z).im ≠ 0 := by simpa using hz
  have h2 : ∀ i, ((1 + (D i : ℂ) + z) / 2).im ≠ 0 := fun i => by
    rw [show (1 + (D i : ℂ) + z) / 2 = ((1 / 2 : ℝ) : ℂ) * (1 + (D i : ℂ) + z) by push_cast; ring, im_ofReal_mul]
    simpa using hz
  have h3 : ∏ i, Gamma ((1 + (D i : ℂ) + z) / 2) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hG _ (h2 i)).2
  refine ⟨?_, div_ne_zero (pow_ne_zero _ (hG _ h1).2) h3⟩
  unfold calG
  refine ContinuousAt.div (ContinuousAt.pow ?_ 2) ?_ h3
  · exact ContinuousAt.comp (f := fun z : ℂ => 1 + z) (hG _ h1).1 (by fun_prop)
  · refine tendsto_finset_prod _ fun i _ => ?_
    exact ContinuousAt.comp (f := fun z : ℂ => (1 + (D i : ℂ) + z) / 2) (hG _ (h2 i)).1 (by fun_prop)

/-- The statement for a general frequency `r`. -/
theorem assembled {m : ℕ} {n lam : ℝ} {D₃ : Fin 3 → ℝ} {FL FR : ℂ → ℂ → ℂ} {bL bR : ℂ → ℂ} (hL : LeftModel m n lam FL bL) (hR : RightModel m n lam FR bR)
    (r : ℝ) (htL : Tame bL r) (htR : Tame bR r) {κ₀ : ℂ} (hκ₀ : κ₀ ≠ 0) (hG : ∀ z : ℂ, z.im ≠ 0 → bR z * bL z = κ₀ * calG D₃ z) {x₀ x₁ : ℝ} (hx : 0 < x₀) :
    ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ c in 𝓝[>] (0 : ℝ), ∃ E η : ℝ → ℂ, ContinuousOn E (Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ContinuousOn η (Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ∀ p ∈ Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c),
        ‖E p - kp r p ^ 2 / 4‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧ ‖η p‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧
        ∃ f g : ℂ → ℂ, IsSol m n lam (c ^ 2) (E p) f ∧ IsSol m n lam (c ^ 2) (E p) g ∧
          HasMultiplier (mu (kp r p)) f ∧ HasMultiplier (mu (-kp r p)) g ∧
          SingularAt m f 1 ∧ SingularAt m g 1 ∧ ∃ B B' : ℂ, B' ≠ 0 ∧ GrowsLike lam (c ^ 2) f B ∧ GrowsLike lam (c ^ 2) g B' ∧
            B / B' = exp (kp r p * FreeEnd.len c) * bigQ D₃ (kp r p) * (1 + η p) := by
  set Z := |r| + |x₁| + 1 with hZ
  have hZ0 : 1 ≤ Z := by linarith [abs_nonneg r, abs_nonneg x₁]
  obtain ⟨sL, DL, NL, hsL, hDL, hdL⟩ := hL.2 (Z + 1)
  obtain ⟨CL, hCL, hSL⟩ := left_side m n lam Z (Z ^ 2) hsL
  obtain ⟨sR, CR, hsR1, hCR, hSR⟩ := right_side m n lam Z (Z ^ 2)
  have hsR : 0 < sR := by linarith
  obtain ⟨DR, NR, hDR, hdR⟩ := hR.2 sR (Z + 1) hsR
  obtain ⟨C₁, hC₁, hroot⟩ := root m n lam hsL (fun z hz => TR_model hL hsL hz) r (x₀ := x₀) (x₁ := x₁) hx
  obtain ⟨zL, DL', NL', hDL', htL'⟩ := htL
  obtain ⟨zR, DR', NR', hDR', htR'⟩ := htR
  have hsmallp : ∀ᶠ p in 𝓝[>] (0 : ℝ), 0 < p ∧ p ≤ 1 := by
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT zero_lt_one] with p h1 h2 using ⟨h1, h2.2.le⟩
  -- a common power
  have comb : ∀ {D D' a b p : ℝ} {N N' : ℕ}, 0 ≤ D → 0 ≤ D' → 0 < p → p ≤ 1 → a ≤ D * p⁻¹ ^ N → b ≤ D' * p⁻¹ ^ N' →
      a ≤ (D + D') * p⁻¹ ^ (N + N') ∧ b ≤ (D + D') * p⁻¹ ^ (N + N') := by
    intro D D' a b p N N' h1 h2 h3 h4 h5 h6
    have h7 : 1 ≤ p⁻¹ := (one_le_inv₀ h3).2 h4
    have h8 : p⁻¹ ^ N ≤ p⁻¹ ^ (N + N') := pow_le_pow_right₀ h7 (by omega)
    have h9 : p⁻¹ ^ N' ≤ p⁻¹ ^ (N + N') := pow_le_pow_right₀ h7 (by omega)
    have h10 : 0 ≤ p⁻¹ ^ (N + N') := by positivity
    constructor
    · calc _ ≤ D * p⁻¹ ^ (N + N') := h5.trans (by gcongr)
        _ ≤ _ := by gcongr; linarith
    · calc _ ≤ D' * p⁻¹ ^ (N + N') := h6.trans (by gcongr)
        _ ≤ _ := by gcongr; linarith
  have hkZ : ∀ p : ℝ, 0 < p → p ≤ 1 → ‖kp r p‖ ≤ Z + 1 := fun p h1 h2 => by
    have := norm_kp_le r p
    rw [abs_of_pos h1] at this
    linarith [abs_nonneg x₁]
  have hki : ∀ p : ℝ, 0 < p → (kp r p).im ≠ 0 ∧ (-kp r p).im ≠ 0 ∧ |(kp r p).im| = p ∧ |(-kp r p).im| = p := fun p h => by
    rw [neg_im, kp_im, abs_neg, abs_of_pos h]; exact ⟨h.ne', neg_ne_zero.2 h.ne', rfl, rfl⟩
  -- the four applications of the side lemma
  have uL : ∀ f β β', SingularAt m f β → SingularAt m f β' → β = β' := fun f β β' h h' => singular_unique h h'
  have uR : ∀ f β β', GrowsLike lam 1 f β → GrowsLike lam 1 f β' → β = β' := fun f β β' h h' => grows_unique h h'
  obtain ⟨K1, N1, hK1, cl1⟩ := side_close hSL hCL uL r (x₁ := x₁) hx le_rfl le_rfl hC₁ (σ := 1) (Or.inl rfl) (F₀ := fun p => FL (-kp r p)) (b₀ := fun p => bL (-kp r p))
    (D := DL + DL') (N := NL + NL') (by positivity) (by
      filter_upwards [hsmallp, htL'] with p hp h2
      obtain ⟨i1, i2, i3, i4⟩ := hki p hp.1
      obtain ⟨j1, j2, j3, j4⟩ := hL.1 _ i2
      rw [neg_sq] at j1
      rw [neg_neg] at j2 j3
      have h3 := hdL (-kp r p) (by rw [norm_neg]; exact hkZ p hp.1 hp.2) i2 (by rw [i4]; exact hp.2)
      rw [i4] at h3
      obtain ⟨k1, k2⟩ := comb hDL hDL' hp.1 hp.2 h3 h2.2
      rw [one_mul]
      exact ⟨j1, j2, j3 sL hsL, j4, zL _ i2, k1, k2⟩)
  obtain ⟨K2, N2, hK2, cl2⟩ := side_close hSL hCL uL r (x₁ := x₁) hx le_rfl le_rfl hC₁ (σ := -1) (Or.inr rfl) (F₀ := fun p => FL (kp r p)) (b₀ := fun p => bL (kp r p))
    (D := DL + DL') (N := NL + NL') (by positivity) (by
      filter_upwards [hsmallp, htL'] with p hp h2
      obtain ⟨i1, i2, i3, i4⟩ := hki p hp.1
      obtain ⟨j1, j2, j3, j4⟩ := hL.1 _ i1
      have h3 := hdL (kp r p) (hkZ p hp.1 hp.2) i1 (by rw [i3]; exact hp.2)
      rw [i3] at h3
      obtain ⟨k1, k2⟩ := comb hDL hDL' hp.1 hp.2 h3 h2.1
      rw [neg_one_mul]
      exact ⟨j1, j2, j3 sL hsL, j4, zL _ i1, k1, k2⟩)
  obtain ⟨K3, N3, hK3, cl3⟩ := side_close hSR hCR uR r (x₁ := x₁) hx le_rfl le_rfl hC₁ (σ := 1) (Or.inl rfl) (F₀ := fun p => FR (kp r p)) (b₀ := fun p => bR (kp r p))
    (D := DR + DR') (N := NR + NR') (by positivity) (by
      filter_upwards [hsmallp, htR'] with p hp h2
      obtain ⟨i1, i2, i3, i4⟩ := hki p hp.1
      obtain ⟨j1, j2, j3, j4⟩ := hR.1 _ i1
      have h3 := hdR (kp r p) (hkZ p hp.1 hp.2) i1 (by rw [i3]; exact hp.2)
      rw [i3] at h3
      obtain ⟨k1, k2⟩ := comb hDR hDR' hp.1 hp.2 h3 h2.1
      rw [one_mul]
      exact ⟨j1, j2, j3 sR hsR, j4, zR _ i1, k1, k2⟩)
  obtain ⟨K4, N4, hK4, cl4⟩ := side_close hSR hCR uR r (x₁ := x₁) hx le_rfl le_rfl hC₁ (σ := -1) (Or.inr rfl) (F₀ := fun p => FR (-kp r p)) (b₀ := fun p => bR (-kp r p))
    (D := DR + DR') (N := NR + NR') (by positivity) (by
      filter_upwards [hsmallp, htR'] with p hp h2
      obtain ⟨i1, i2, i3, i4⟩ := hki p hp.1
      obtain ⟨j1, j2, j3, j4⟩ := hR.1 _ i2
      rw [neg_sq] at j1
      have h3 := hdR (-kp r p) (by rw [norm_neg]; exact hkZ p hp.1 hp.2) i2 (by rw [i4]; exact hp.2)
      rw [i4] at h3
      obtain ⟨k1, k2⟩ := comb hDR hDR' hp.1 hp.2 h3 h2.2
      rw [neg_one_mul]
      exact ⟨j1, j2, j3 sR hsR, j4, zR _ i2, k1, k2⟩)
  set K := K1 + K2 + K3 + K4 with hK
  have hK0 : 0 ≤ K := by positivity
  set N := N1 + N2 + N3 + N4 + 1 with hN
  refine ⟨N, 12 * K + Z * C₁, by positivity, ?_⟩
  filter_upwards [hroot, cl1, cl2, cl3, cl4, small N K (show (0 : ℝ) < 1 / 6 by norm_num), tendsto_len.eventually_ge_atTop 1, small 0 1 one_pos, small' 1 C₁, self_mem_nhdsWithin]
    with c hroot cl1 cl2 cl3 cl4 hKs hL1 hc hd1 hc0
  obtain ⟨d, hdc, hd⟩ := hroot
  have hc0' : 0 < c := hc0
  set L := FreeEnd.len c with hLdef
  have hL0 : 0 < L := by linarith
  have hLlog : L = Real.log (1 / c ^ 2) := rfl
  set ρ := c ^ 2 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by simpa using hc
  set J := Icc (x₀ / L) (x₁ / L) with hJ
  have hp0 : ∀ p ∈ J, 0 < p := fun p hp => lt_of_lt_of_le (by positivity) hp.1
  set E : ℝ → ℂ := fun p => (kp r p + d p) ^ 2 / 4 with hE
  -- the solutions
  have hex : ∀ p, ∃ (f g : ℂ → ℂ) (βf βg γf γg : ℂ), p ∈ J → Pair m n lam ρ (E p) (kp r p) f g βf βg γf γg := by
    intro p
    by_cases hp : p ∈ J
    · obtain ⟨f, g, βf, βg, γf, γg, h⟩ := exists_pair (hki p (hp0 p hp)).1 hρ0 hρ1 hsL (hd p hp).2
      exact ⟨f, g, βf, βg, γf, γg, fun _ => h⟩
    · exact ⟨0, 0, 0, 0, 0, 0, fun h => absurd h hp⟩
  choose f g βf βg γf γg hP using hex
  have hpow : ∀ (Ki : ℝ) (Ni : ℕ), 0 ≤ Ki → Ki ≤ K → Ni ≤ N → Ki * (ρ * L ^ Ni) ≤ K * (ρ * L ^ N) := fun Ki Ni h1 h2 h3 => by
    have : L ^ Ni ≤ L ^ N := pow_le_pow_right₀ hL1 h3
    gcongr
  set F : ℝ → ℂ → ℂ := fun p w => f p (w + L) with hF
  set G : ℝ → ℂ → ℂ := fun p w => g p (w + L) with hGdef
  have facts : ∀ p ∈ J, (mean (kp r p) (f p) sL ≠ 0 ∧ ‖βf p / mean (kp r p) (f p) sL / bL (-kp r p) - 1‖ ≤ K * (ρ * L ^ N)) ∧
      (mean (-kp r p) (g p) sL ≠ 0 ∧ ‖βg p / mean (-kp r p) (g p) sL / bL (kp r p) - 1‖ ≤ K * (ρ * L ^ N)) ∧
      (mean (kp r p) (F p) sR ≠ 0 ∧ ‖γf p / mean (kp r p) (F p) sR / bR (kp r p) - 1‖ ≤ K * (ρ * L ^ N)) ∧
      (mean (-kp r p) (G p) sR ≠ 0 ∧ ‖γg p / mean (-kp r p) (G p) sR / bR (-kp r p) - 1‖ ≤ K * (ρ * L ^ N)) := by
    intro p hp
    have h := hP p hp
    have hF1 : Sol (qR m n lam ρ (E p)) (F p) := to_right hρ0 hρ1 h.f_sol
    have hG1 : Sol (qR m n lam ρ (E p)) (G p) := to_right hρ0 hρ1 h.g_sol
    have hF2 : HasMultiplier (mu (kp r p)) (F p) := mult_shift h.f_mult hL0.le
    have hG2 : HasMultiplier (mu (-kp r p)) (G p) := mult_shift h.g_mult hL0.le
    have hF3 : (F p sR, deriv (F p) sR) ≠ 0 := by
      simp only [hF]; rw [deriv_comp_add_const]; exact h.f_ne _ (trans_mem (by rw [ofReal_re]; exact hL0.le) (real_mem hsR))
    have hG3 : (G p sR, deriv (G p) sR) ≠ 0 := by
      simp only [hGdef]; rw [deriv_comp_add_const]; exact h.g_ne _ (trans_mem (by rw [ofReal_re]; exact hL0.le) (real_mem hsR))
    have a1 := cl1 p hp (d p) (βf p) (f p) (g p) (hd p hp).1 h.f_sol h.g_sol (by rw [one_mul]; exact h.f_mult) (by rw [one_mul]; exact h.g_mult) (h.f_ne _ (real_mem hsL)) (h.g_ne _ (real_mem hsL)) h.f_sing
    have a2 := cl2 p hp (d p) (βg p) (g p) (f p) (hd p hp).1 h.g_sol h.f_sol (by rw [neg_one_mul]; exact h.g_mult) (by rw [neg_one_mul, neg_neg]; exact h.f_mult) (h.g_ne _ (real_mem hsL)) (h.f_ne _ (real_mem hsL)) h.g_sing
    have a3 := cl3 p hp (d p) (γf p) (F p) (G p) (hd p hp).1 hF1 hG1 (by rw [one_mul]; exact hF2) (by rw [one_mul]; exact hG2) hF3 hG3 h.f_grow
    have a4 := cl4 p hp (d p) (γg p) (G p) (F p) (hd p hp).1 hG1 hF1 (by rw [neg_one_mul]; exact hG2) (by rw [neg_one_mul, neg_neg]; exact hF2) hG3 hF3 h.g_grow
    rw [one_mul] at a1 a3
    rw [neg_one_mul] at a2 a4
    exact ⟨⟨a1.1, a1.2.trans (hpow _ _ hK1 (by linarith) (by omega))⟩, ⟨a2.1, a2.2.trans (hpow _ _ hK2 (by linarith) (by omega))⟩,
      ⟨a3.1, a3.2.trans (hpow _ _ hK3 (by linarith) (by omega))⟩, ⟨a4.1, a4.2.trans (hpow _ _ hK4 (by linarith) (by omega))⟩⟩
  have near : ∀ {x b M : ℂ}, ‖x / M / b - 1‖ ≤ K * (ρ * L ^ N) → x ≠ 0 := by
    intro x b M h hx0
    rw [hx0, zero_div, zero_div, zero_sub, norm_neg, norm_one] at h
    linarith
  have hQ : ∀ p ∈ J, bigQ D₃ (kp r p) = bR (kp r p) * bL (kp r p) / (bR (-kp r p) * bL (-kp r p)) := fun p hp => by
    obtain ⟨i1, i2, -, -⟩ := hki p (hp0 p hp)
    rw [hG _ i1, hG _ i2, mul_div_mul_left _ _ hκ₀]; rfl
  set X : ℝ → ℂ := fun p => (γf p / mean (kp r p) (F p) sR / bR (kp r p)) * (βg p / mean (-kp r p) (g p) sL / bL (kp r p)) /
    ((βf p / mean (kp r p) (f p) sL / bL (-kp r p)) * (γg p / mean (-kp r p) (G p) sR / bR (-kp r p))) with hX
  have hkc : Continuous (kp r) := by unfold kp; fun_prop
  have hEc : ContinuousOn E J := by
    simp only [hE]
    exact ((hkc.continuousOn.add hdc).pow 2).div_const _
  have hzn : ∀ p ∈ J, ‖kp r p‖ + ‖d p‖ ≤ Z := fun p hp => by
    have hx1 : |p| ≤ |x₁| := by
      rw [abs_of_pos (hp0 p hp)]
      have h6 : 0 < x₁ / L := lt_of_lt_of_le (hp0 p hp) hp.2
      have h7 : 0 < x₁ := by have := mul_pos h6 hL0; rwa [div_mul_cancel₀ _ hL0.ne'] at this
      exact (hp.2.trans (div_le_self h7.le hL1)).trans (le_abs_self _)
    linarith [norm_kp_le r p, (hd p hp).1]
  have hEn : ∀ p ∈ J, ‖E p‖ ≤ Z ^ 2 := fun p hp => by
    have h5 : ‖kp r p + d p‖ ≤ Z := (norm_add_le _ _).trans (hzn p hp)
    simp only [hE]
    rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp]
    have : ‖kp r p + d p‖ ^ 2 ≤ Z ^ 2 := by gcongr
    nlinarith [sq_nonneg Z]
  have hkn : ∀ p ∈ J, ‖kp r p‖ ≤ Z := fun p hp => by linarith [hzn p hp, norm_nonneg (d p)]
  refine ⟨E, fun p => X p - 1, hEc, ?_, fun p hp => ?_⟩
  · -- continuity
    refine ContinuousOn.sub ?_ continuousOn_const
    have q1 := quot_continuousOn hSL uL hρ0.le hρ1 (J := J) (E := E) (z := kp r) (β := βf) (f := f) (g := g) hEc hkc.continuousOn hEn hkn (fun p hp => (hP p hp).f_sol)
      (fun p hp => (hP p hp).g_sol) (fun p hp => (hP p hp).f_mult) (fun p hp => (hP p hp).g_mult) (fun p hp => mu_ne (hki p (hp0 p hp)).1)
      (fun p hp => (hP p hp).f_ne _ (real_mem hsL)) (fun p hp => (hP p hp).g_ne _ (real_mem hsL)) (fun p hp => (hP p hp).f_sing) (fun p hp => (facts p hp).1.1)
    have q2 := quot_continuousOn hSL uL hρ0.le hρ1 (J := J) (E := E) (z := fun p => -kp r p) (β := βg) (f := g) (g := f) hEc hkc.neg.continuousOn hEn
      (fun p hp => by rw [norm_neg]; exact hkn p hp) (fun p hp => (hP p hp).g_sol)
      (fun p hp => (hP p hp).f_sol) (fun p hp => (hP p hp).g_mult) (fun p hp => by rw [neg_neg]; exact (hP p hp).f_mult) (fun p hp => mu_ne (hki p (hp0 p hp)).2.1)
      (fun p hp => (hP p hp).g_ne _ (real_mem hsL)) (fun p hp => (hP p hp).f_ne _ (real_mem hsL)) (fun p hp => (hP p hp).g_sing) (fun p hp => (facts p hp).2.1.1)
    have sR' : ((sR : ℂ) + L) ∈ RH := trans_mem (by rw [ofReal_re]; exact hL0.le) (real_mem hsR)
    have q3 := quot_continuousOn hSR uR hρ0.le hρ1 (J := J) (E := E) (z := kp r) (β := γf) (f := F) (g := G) hEc hkc.continuousOn hEn hkn (fun p hp => to_right hρ0 hρ1 (hP p hp).f_sol)
      (fun p hp => to_right hρ0 hρ1 (hP p hp).g_sol) (fun p hp => mult_shift (hP p hp).f_mult hL0.le) (fun p hp => mult_shift (hP p hp).g_mult hL0.le) (fun p hp => mu_ne (hki p (hp0 p hp)).1)
      (fun p hp => by simp only [hF]; rw [deriv_comp_add_const]; exact (hP p hp).f_ne _ sR') (fun p hp => by simp only [hGdef]; rw [deriv_comp_add_const]; exact (hP p hp).g_ne _ sR')
      (fun p hp => (hP p hp).f_grow) (fun p hp => (facts p hp).2.2.1.1)
    have q4 := quot_continuousOn hSR uR hρ0.le hρ1 (J := J) (E := E) (z := fun p => -kp r p) (β := γg) (f := G) (g := F) hEc hkc.neg.continuousOn hEn
      (fun p hp => by rw [norm_neg]; exact hkn p hp) (fun p hp => to_right hρ0 hρ1 (hP p hp).g_sol)
      (fun p hp => to_right hρ0 hρ1 (hP p hp).f_sol) (fun p hp => mult_shift (hP p hp).g_mult hL0.le) (fun p hp => by rw [neg_neg]; exact mult_shift (hP p hp).f_mult hL0.le)
      (fun p hp => mu_ne (hki p (hp0 p hp)).2.1)
      (fun p hp => by simp only [hGdef]; rw [deriv_comp_add_const]; exact (hP p hp).g_ne _ sR') (fun p hp => by simp only [hF]; rw [deriv_comp_add_const]; exact (hP p hp).f_ne _ sR')
      (fun p hp => (hP p hp).g_grow) (fun p hp => (facts p hp).2.2.2.1)
    have qQ : ContinuousOn (fun p => bigQ D₃ (kp r p)) J := fun p hp => by
      obtain ⟨i1, i2, -, -⟩ := hki p (hp0 p hp)
      refine ContinuousAt.continuousWithinAt ?_
      unfold bigQ
      exact ((calG_continuousAt D₃ i1).1.comp hkc.continuousAt).div (ContinuousAt.comp (f := fun p => -kp r p) (calG_continuousAt D₃ i2).1 hkc.neg.continuousAt)
        (calG_continuousAt D₃ i2).2
    have hQ0 : ∀ p ∈ J, bigQ D₃ (kp r p) ≠ 0 := fun p hp => by
      obtain ⟨i1, i2, -, -⟩ := hki p (hp0 p hp)
      exact div_ne_zero (calG_continuousAt D₃ i1).2 (calG_continuousAt D₃ i2).2
    refine ((((q3.mul q2).div (q1.mul q4)) fun p hp => ?_).div qQ hQ0).congr fun p hp => ?_
    · obtain ⟨a1, a2, a3, a4⟩ := facts p hp
      exact mul_ne_zero (div_ne_zero (near a1.2) a1.1) (div_ne_zero (near a4.2) a4.1)
    · obtain ⟨a1, a2, a3, a4⟩ := facts p hp
      obtain ⟨i1, i2, -, -⟩ := hki p (hp0 p hp)
      simp only [hX, Pi.mul_apply, Pi.div_apply]
      rw [hQ p hp]
      exact eta_identity a1.1 a2.1 a3.1 a4.1 (zL _ i1) (zL _ i2) (zR _ i1) (zR _ i2) (near a1.2) (near a4.2)
  · obtain ⟨a1, a2, a3, a4⟩ := facts p hp
    obtain ⟨i1, i2, -, -⟩ := hki p (hp0 p hp)
    have h := hP p hp
    have hLN : L ^ 1 ≤ L ^ N := pow_le_pow_right₀ hL1 (by omega)
    have nβf := near a1.2
    have nβg := near a2.2
    have nγg := near a4.2
    refine ⟨?_, ?_, fun w => (βf p)⁻¹ * f p w, fun w => (βg p)⁻¹ * g p w, h.f_sol.smul _, h.g_sol.smul _, mult_smul h.f_mult _, mult_smul h.g_mult _, ?_, ?_,
      (βf p)⁻¹ * γf p, (βg p)⁻¹ * γg p, mul_ne_zero (inv_ne_zero nβg) nγg, ?_, ?_, ?_⟩
    · simp only [hE]
      rw [show (kp r p + d p) ^ 2 / 4 - kp r p ^ 2 / 4 = (kp r p + (kp r p + d p)) / 4 * d p by ring, norm_mul, norm_div, show ‖(4 : ℂ)‖ = 4 by simp]
      have h5 : ‖kp r p + d p‖ ≤ Z := (norm_add_le _ _).trans (hzn p hp)
      have h6 := norm_add_le (kp r p) (kp r p + d p)
      have h7 := hkn p hp
      calc _ ≤ Z * (C₁ * (ρ * L ^ 1)) := by
            refine mul_le_mul (by linarith) (hd p hp).1 (norm_nonneg _) (by linarith)
        _ ≤ Z * (C₁ * (ρ * L ^ N)) := by gcongr
        _ ≤ (12 * K + Z * C₁) * ρ * L ^ N := by
          have : 0 ≤ 12 * K * (ρ * L ^ N) := by positivity
          nlinarith
    · refine (four_close hKs a3.2 a2.2 a1.2 a4.2).trans ?_
      have : 0 ≤ Z * C₁ * (ρ * L ^ N) := by positivity
      nlinarith
    · simpa [nβf] using singular_smul (βf p)⁻¹ h.f_sing
    · simpa [nβg] using singular_smul (βg p)⁻¹ h.g_sing
    · have := grows_smul (βf p)⁻¹ (grows_shift h.f_grow)
      rwa [← hLlog, hLdef, ← sq_eq_exp_len hc0'] at this
    · have := grows_smul (βg p)⁻¹ (grows_shift h.g_grow)
      rwa [← hLlog, hLdef, ← sq_eq_exp_len hc0'] at this
    · rw [add_sub_cancel, inv_mul_eq_div, inv_mul_eq_div]
      have e1 := mean_right h.f_sol.1 h.f_mult hL0.le hsL hsR
      have e2 := mean_right h.g_sol.1 h.g_mult hL0.le hsL hsR
      have e3 : exp (-kp r p * L / 2) = (exp (kp r p * L / 2))⁻¹ := by rw [← exp_neg]; congr 1; ring
      rw [e3] at e2
      have e4 : exp (kp r p * L) = exp (kp r p * L / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
      rw [e4]
      exact ratio_identity a1.1 a2.1 (exp_ne_zero _) (zL _ i1) (zL _ i2) (zR _ i1) (zR _ i2) nβf nβg nγg e1 e2 (hQ p hp)

end PhaseRule.Connection
