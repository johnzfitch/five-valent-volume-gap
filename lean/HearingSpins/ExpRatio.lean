/-
For Theorem 5.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the energy and the factor `1 + η` of Lemma 4.1 of "One Equation for the
Five-Spin Strip" to first order in `ρ = c²`.
-/
import HearingSpins.ExpOne

namespace HearingSpins.ExpRatio

open Complex Filter Topology Set PhaseRule PhaseRule.Connection ExpForm ExpSize ExpOne

variable {ι : Type*} {l : Filter ι} {ρ L : ι → ℝ}

theorem of_inv (h : Scale l ρ L) {p : ι → ℝ} (hpi : Sm l ρ L 0 fun i => (p i)⁻¹) {V : Type*} [NormedAddCommGroup V] {x : ι → V} (D : ℝ) (N : ℕ)
    (hx : ∀ᶠ i in l, ‖x i‖ ≤ D * (p i)⁻¹ ^ N) : Sm l ρ L 0 x :=
  ((Sm.const h D).mul h (hpi.pow h N)).of_le (hx.mono fun _ hi => hi.trans (le_abs_self _))

theorem inv_im {z : ℂ} {a : ℝ} (ha : 0 < a) (hz : a ≤ |z.im|) : ‖z⁻¹‖ ≤ a⁻¹ := by
  rw [norm_inv]
  exact inv_anti₀ ha (hz.trans (abs_im_le_norm z))

theorem kp_sq_im (r p : ℝ) : (kp r p ^ 2 - 1).im = 2 * r * p := by
  have : kp r p ^ 2 - 1 = ((r ^ 2 - 1 - p ^ 2 : ℝ) : ℂ) + ((2 * r * p : ℝ) : ℂ) * I := by
    unfold kp; push_cast; linear_combination (p : ℂ) ^ 2 * I_sq
  rw [this, add_im, ofReal_im, im_ofReal_mul, I_im, mul_one, zero_add]

theorem good_kp (h : Scale l ρ L) {r : ℝ} (hr : 0 < r) {p : ι → ℝ} (hp : ∀ᶠ i in l, 0 < p i ∧ p i ≤ 1) (hpi : Sm l ρ L 0 fun i => (p i)⁻¹) :
    Good l ρ L (r + 1) fun i => kp r (p i) := by
  have hle : ∀ᶠ i in l, ‖kp r (p i)‖ ≤ r + 1 := hp.mono fun i hi => (norm_kp_le _ _).trans (by rw [abs_of_pos hr, abs_of_pos hi.1]; linarith [hi.2])
  refine ⟨hp.mono fun i hi => by rw [kp_im]; exact hi.1.ne', hle, hle.mono fun i hi => ?_, hp.mono fun i hi h0 => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp]
    have : ‖kp r (p i)‖ ^ 2 ≤ (r + 1) ^ 2 := by gcongr
    linarith [sq_nonneg (r + 1)]
  · have := kp_sq_im r (p i)
    rw [h0, zero_im] at this
    have h2 := mul_pos (mul_pos two_pos hr) hi.1
    linarith
  · exact (Sm.const h (r + 1)).of_le (hle.mono fun i hi => hi.trans (le_abs_self _))
  · refine of_inv h hpi (2 * r)⁻¹ 1 (hp.mono fun i hi => ?_)
    rw [pow_one, ← mul_inv]
    have := mul_pos (mul_pos two_pos hr) hi.1
    exact inv_im this (by rw [kp_sq_im]; exact le_abs_self _)
  · refine of_inv h hpi 1 1 (hp.mono fun i hi => ?_)
    rw [pow_one, one_mul]
    exact inv_im hi.1 (by rw [sub_im, kp_im, one_im, zero_sub, abs_neg]; exact le_abs_self _)
  · refine of_inv h hpi 1 1 (hp.mono fun i hi => ?_)
    rw [pow_one, one_mul]
    exact inv_im hi.1 (by rw [add_im, kp_im, one_im, zero_add]; exact le_abs_self _)
  · refine of_inv h hpi 1 1 (hp.mono fun i hi => ?_)
    have h1 := mu_sep (z := kp r (p i)) (by rw [kp_im]; exact hi.1)
    rw [kp_im] at h1
    rw [pow_one, one_mul, norm_inv, norm_norm]
    refine inv_anti₀ hi.1 (le_trans ?_ h1)
    nlinarith [Real.pi_gt_three, hi.1]

theorem grows_shift' {lam L : ℝ} {f : ℂ → ℂ} {B : ℂ} (h : GrowsLike lam (Real.exp (-L)) f B) : GrowsLike lam 1 (fun w => f (w + L)) B := by
  have h1 : Tendsto (fun x : ℝ => x + L) atTop atTop := tendsto_atTop_add_const_right _ L tendsto_id
  refine (Tendsto.comp h h1).congr fun x => ?_
  have e : Real.exp (-L) * Real.exp (x + L) = Real.exp x := by rw [← Real.exp_add]; congr 1; ring
  simp only [Function.comp, e, one_mul]
  rw [ofReal_add]

/-- A solution with the singular coefficient one has no zero data. -/
theorem data_of_sing {m : ℕ} {n lam ρ : ℝ} {E : ℂ} {f : ℂ → ℂ} (hf : Sol (qL m n lam ρ E) f) (h : SingularAt m f 1) :
    ∀ w ∈ RH, (f w, deriv f w) ≠ 0 := by
  intro w hw h1
  rw [Prod.mk_eq_zero] at h1
  have hE := Sol.unique (qL_diff m n lam ρ E) hf (Sol.zero _) hw h1.1 (by rw [h1.2]; simp)
  have h0 : SingularAt m f 0 := by
    refine (tendsto_const_nhds (x := (0 : ℂ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    rw [hE (real_mem hx), zero_div]
  exact one_ne_zero (singular_unique h h0)

/-- **The expansions to first order.** -/
theorem first_order (h : Scale l ρ L) (m : ℕ) {n lam r : ℝ} (hr : 0 < r) {D₃ : Fin 3 → ℝ}
    (hG : ∀ z : ℂ, gz (lam / 2) z * (cL m * Tz m n z) = cL m * calG D₃ z) {p : ι → ℝ} (hpt : Tendsto p l (𝓝[>] 0)) (hpi : Sm l ρ L 0 fun i => (p i)⁻¹)
    {E η B B' : ι → ℂ} {f g : ι → ℂ → ℂ} (hE : Sm l ρ L 1 fun i => E i - kp r (p i) ^ 2 / 4)
    (hf : ∀ᶠ i in l, Sol (qL m n lam (ρ i) (E i)) (f i) ∧ Sol (qL m n lam (ρ i) (E i)) (g i) ∧ HasMultiplier (mu (kp r (p i))) (f i) ∧
      HasMultiplier (mu (-kp r (p i))) (g i) ∧ SingularAt m (f i) 1 ∧ SingularAt m (g i) 1 ∧ B' i ≠ 0 ∧ GrowsLike lam (ρ i) (f i) (B i) ∧
      GrowsLike lam (ρ i) (g i) (B' i) ∧ B i / B' i = exp (kp r (p i) * L i) * bigQ D₃ (kp r (p i)) * (1 + η i)) :
    (Sm l ρ L 2 fun i => E i - kp r (p i) ^ 2 / 4 - ρ i * e1 m n lam (kp r (p i))) ∧
      Sm l ρ L 2 fun i => η i - ρ i * (lam / 2 * (m ^ 2 - n ^ 2) * (kp r (p i) / (kp r (p i) ^ 2 - 1) ^ 2)) := by
  set κ : ι → ℂ := fun i => kp r (p i) with hκ
  have hp1 : ∀ᶠ i in l, 0 < p i ∧ p i ≤ 1 := by
    filter_upwards [hpt.eventually (Ioo_mem_nhdsGT zero_lt_one)] with i h2 using ⟨h2.1, h2.2.le⟩
  have hσ : Good l ρ L (r + 1) κ := good_kp h hr hp1 hpi
  have hki : ∀ i, 0 < p i → |(κ i).im| = p i ∧ |(-κ i).im| = p i := fun i hi => by
    simp only [hκ]
    rw [neg_im, kp_im, abs_neg, abs_of_pos hi]; exact ⟨rfl, rfl⟩
  have hEn : ∀ᶠ i in l, ‖E i‖ ≤ (r + 1) ^ 2 := by
    filter_upwards [hσ.le, hE.small (k := 0) h one_half_pos] with i h1 h2
    have h3 : ‖κ i ^ 2 / 4‖ ≤ (r + 1) ^ 2 / 4 := by
      rw [norm_div, norm_pow, show ‖(4 : ℂ)‖ = 4 by simp]; gcongr
    have h4 : ‖E i‖ ≤ ‖E i - κ i ^ 2 / 4‖ + ‖κ i ^ 2 / 4‖ := by
      calc _ = ‖(E i - κ i ^ 2 / 4) + κ i ^ 2 / 4‖ := by congr 1; ring
        _ ≤ _ := norm_add_le _ _
    nlinarith
  -- the models
  obtain ⟨sL, DL, NL, hsL, hDL, hdL⟩ := fl_dat m n lam (r + 1)
  obtain ⟨DR, NR, hDR, hdR⟩ := (right_model m n lam).2 1 (r + 1) one_pos
  have dR : ∀ {τ : ι → ℂ}, (∀ i, 0 < p i → |(τ i).im| = p i) → Good l ρ L (r + 1) τ → Sm l ρ L 0 fun i => dat (ks (lam / 2) (τ i)) (1 : ℝ) := fun h1 h2 => by
    refine of_inv h hpi DR NR ?_
    filter_upwards [hp1, h2.im, h2.le] with i a1 a2 a3
    have := hdR _ a3 a2 (by rw [h1 i a1.1]; exact a1.2)
    rwa [h1 i a1.1, ← Real.norm_of_nonneg (dat_nonneg _ _)] at this
  have dL : ∀ {τ : ι → ℂ}, (∀ i, 0 < p i → |(τ i).im| = p i) → Good l ρ L (r + 1) τ → Sm l ρ L 0 fun i => dat (fl m n lam (τ i)) sL := fun h1 h2 => by
    refine of_inv h hpi DL NL ?_
    filter_upwards [hp1, h2.im, h2.le] with i a1 a2 a3
    have := hdL _ a3 a2 (by rw [h1 i a1.1]; exact a1.2)
    rwa [h1 i a1.1, ← Real.norm_of_nonneg (dat_nonneg _ _)] at this
  obtain ⟨zL, DL', NL', -, htL⟩ := tame_left m n r
  obtain ⟨zR, DR', NR', -, htR⟩ := tame_right (lam / 2) r
  have tL := hpt.eventually htL
  have tR := hpt.eventually htR
  -- the translated solutions
  set F : ι → ℂ → ℂ := fun i w => f i (w + L i) with hF
  set G : ι → ℂ → ℂ := fun i w => g i (w + L i) with hGd
  have hR : ∀ᶠ i in l, Sol (qR m n lam (ρ i) (E i)) (F i) ∧ Sol (qR m n lam (ρ i) (E i)) (G i) ∧ HasMultiplier (mu (κ i)) (F i) ∧
      HasMultiplier (mu (-κ i)) (G i) ∧ (F i (1 : ℝ), deriv (F i) (1 : ℝ)) ≠ 0 ∧ (G i (1 : ℝ), deriv (G i) (1 : ℝ)) ≠ 0 ∧
      GrowsLike lam 1 (F i) (B i) ∧ GrowsLike lam 1 (G i) (B' i) := by
    filter_upwards [hf, h.basic, h.rho] with i ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ hb hrho
    have hLi : L i = Real.log (1 / ρ i) := by rw [hrho, one_div, ← Real.exp_neg, neg_neg, Real.log_exp]
    have hL0 : 0 ≤ L i := by linarith [hb.1]
    have hmem : ((1 : ℝ) : ℂ) + L i ∈ RH := trans_mem (by rw [ofReal_re]; exact hL0) (real_mem one_pos)
    refine ⟨?_, ?_, mult_shift a3 hL0, mult_shift a4 hL0, ?_, ?_, ?_, ?_⟩
    · simp only [hF]; rw [hLi]; exact to_right hb.2.1 hb.2.2 a1
    · simp only [hGd]; rw [hLi]; exact to_right hb.2.1 hb.2.2 a2
    · simp only [hF]; rw [deriv_comp_add_const]; exact data_of_sing a1 a5 _ hmem
    · simp only [hGd]; rw [deriv_comp_add_const]; exact data_of_sing a2 a6 _ hmem
    · rw [hrho] at a8; exact grows_shift' a8
    · rw [hrho] at a9; exact grows_shift' a9
  have hδ : Sm l ρ L 2 fun i => E i - κ i ^ 2 / 4 - ρ i * e1 m n lam (κ i) :=
    eps_sm h m n lam hσ hEn hE (dR (fun i hi => (hki i hi).1) hσ) (dR (fun i hi => (hki i hi).2) hσ.neg)
      (hR.mono fun i a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1⟩)
  refine ⟨hδ, ?_⟩
  have hδ' : Sm l ρ L 2 fun i => E i - (-κ i) ^ 2 / 4 - ρ i * e1 m n lam (-κ i) := hδ.congr (Eventually.of_forall fun i => by unfold e1; rw [neg_sq])
  -- the four quotients
  obtain ⟨n1, o1⟩ := left_one h m n lam hσ hsL (f := f) (g := g) (β := fun _ => 1) hEn hδ (dL (fun i hi => (hki i hi).2) hσ.neg)
    (hσ.neg.im.mono fun i hi => zL _ hi) (of_inv h hpi DL' NL' (tL.mono fun i hi => hi.2))
    (hf.mono fun i a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, data_of_sing a.1 a.2.2.2.2.1 _ (real_mem hsL), data_of_sing a.2.1 a.2.2.2.2.2.1 _ (real_mem hsL), a.2.2.2.2.1⟩)
  obtain ⟨n2, o2⟩ := left_one h m n lam hσ.neg hsL (f := g) (g := f) (β := fun _ => 1) hEn hδ' (by simpa only [neg_neg] using dL (fun i hi => (hki i hi).1) hσ)
    (hσ.im.mono fun i hi => by rw [neg_neg]; exact zL _ hi) (of_inv h hpi DL' NL' (tL.mono fun i hi => by rw [neg_neg]; exact hi.1))
    (hf.mono fun i a => ⟨a.2.1, a.1, a.2.2.2.1, by rw [neg_neg]; exact a.2.2.1, data_of_sing a.2.1 a.2.2.2.2.2.1 _ (real_mem hsL),
      data_of_sing a.1 a.2.2.2.2.1 _ (real_mem hsL), a.2.2.2.2.2.1⟩)
  obtain ⟨n3, o3⟩ := right_one h m n lam hσ le_rfl (f := F) (g := G) (β := B) hEn hδ (dR (fun i hi => (hki i hi).1) hσ)
    (hσ.im.mono fun i hi => zR _ hi) (of_inv h hpi DR' NR' (tR.mono fun i hi => hi.1))
    (hR.mono fun i a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1⟩)
  obtain ⟨n4, o4⟩ := right_one h m n lam hσ.neg le_rfl (f := G) (g := F) (β := B') hEn hδ' (dR (fun i hi => (hki i hi).2) hσ.neg)
    (hσ.neg.im.mono fun i hi => zR _ hi) (of_inv h hpi DR' NR' (tR.mono fun i hi => hi.2))
    (hR.mono fun i a => ⟨a.2.1, a.1, a.2.2.2.1, by rw [neg_neg]; exact a.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.2.2⟩)
  have hX := (o3.mul h o2).div h (o1.mul h o4)
  refine hX.rest.congr ?_
  filter_upwards [n1, n2, n3, n4, hσ.im, hσ.neg.im, hσ.ne, hf, h.basic] with i m1 m2 m3 m4 i1 i2 i3 a hb
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := a
  have hL0 : 0 ≤ L i := by linarith [hb.1]
  have e1' := mean_right a1.1 a3 hL0 hsL one_pos
  have e2' := mean_right a2.1 a4 hL0 hsL one_pos
  have e3 : exp (-κ i * L i / 2) = (exp (κ i * L i / 2))⁻¹ := by rw [← exp_neg]; congr 1; ring
  rw [e3] at e2'
  have hQ : bigQ D₃ (κ i) = gz (lam / 2) (κ i) * (cL m * Tz m n (κ i)) / (gz (lam / 2) (-κ i) * (cL m * Tz m n (-κ i))) := by
    rw [hG, hG, mul_div_mul_left _ _ (cL_ne_zero m)]; rfl
  have key := ratio_identity (γf := B i) (βf := 1) (βg := 1) m1 m2 (exp_ne_zero (κ i * L i / 2)) (zL _ i1) (zL _ i2) (zR _ i1) (zR _ i2) one_ne_zero one_ne_zero a7 e1' e2' hQ
  have e4 : exp (κ i * L i) = exp (κ i * L i / 2) ^ 2 := by rw [← exp_nat_mul]; congr 1; push_cast; ring
  rw [div_one, div_one, a10, e4] at key
  have hQ0 : bigQ D₃ (κ i) ≠ 0 := by rw [hQ]; exact div_ne_zero (mul_ne_zero (zR _ i1) (zL _ i1)) (mul_ne_zero (zR _ i2) (zL _ i2))
  have key2 := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (exp_ne_zero _)) hQ0) key
  have hsum := ExpMeanR.sum_terms m n lam i1
  have ebr : br m n (-κ i) = br m n (κ i) := by unfold br; rw [neg_sq]
  have ebl : bl lam (-κ i) = bl lam (κ i) := by unfold bl; rw [neg_sq]
  have hA : AR m n lam (κ i) + AL m n lam (-κ i) - (AL m n lam (κ i) + AR m n lam (-κ i)) = lam / 2 * (m ^ 2 - n ^ 2) * (κ i / (κ i ^ 2 - 1) ^ 2) := by
    rw [← hsum]
    unfold AR AL
    rw [ebr, ebl]
    ring
  rw [hA, neg_neg, ← key2]
  ring

end HearingSpins.ExpRatio
