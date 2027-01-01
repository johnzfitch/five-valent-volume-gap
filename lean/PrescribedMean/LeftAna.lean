/-
The left end, part 30: the pairs whose image is a function of `s` solve a linear equation with analytic coefficients in `z = e^{-s}`, also at `z = 0`. So these
functions of `s` are analytic in `z` on `[0, 1)` and vanish at `z = 0`; and one that vanishes for large `s` is zero.
-/
import PrescribedMean.LeftPotAna
import PrescribedMean.LeftWhole

namespace PrescribedMean.LeftAna

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftSol LeftApri LeftNorm LeftSeq LeftPotAna LeftFlip LeftBack LeftCount LeftWhole

variable {m n : ℕ}

/-- The slices of a continuous function. -/
theorem exists_fc {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) : ∃ Φ : ℝ → Ct, Continuous Φ ∧ ∀ s, 0 ≤ s → ∀ t, Φ s t = F (s, t) := by
  have h1 : Continuous fun p : ℝ × Icc (0 : ℝ) Real.pi => F (max p.1 0, p.2) :=
    hF.comp_continuous (by fun_prop) fun p => ⟨mem_Ici.2 (le_max_right _ _), p.2.2⟩
  exact ⟨ContinuousMap.curry ⟨_, h1⟩, (ContinuousMap.curry ⟨_, h1⟩).continuous, fun s hs t => by
    change F (max s 0, t) = _; rw [max_eq_left hs]⟩

theorem it_eq {v : Ct} {u : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 Real.pi) (h : ∀ x : Icc (0 : ℝ) Real.pi, v x = u x) : it v t = ∫ x in Ioc 0 t, u x := by
  rw [it, intervalIntegral.integral_of_le ht.1]
  refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  have hx' : x ∈ Icc 0 Real.pi := ⟨hx.1.le, hx.2.trans ht.2⟩
  rw [IccExtend_of_mem _ _ hx', h]

theorem fub {f : ℝ × ℝ → ℝ} {c t : ℝ} (hi : IntegrableOn f (box c t)) : ∫ q in box c t, f q = ∫ x in Ioc 0 c, ∫ y in Ioc 0 t, f (x, y) := by
  rw [box, Measure.volume_eq_prod] at *
  exact setIntegral_prod _ hi

theorem fub_int {f : ℝ × ℝ → ℝ} {c t : ℝ} (hi : IntegrableOn f (box c t)) : IntegrableOn (fun x => ∫ y in Ioc 0 t, f (x, y)) (Ioc 0 c) := by
  rw [box, IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
  exact hi.integral_prod_left

/-- **The equation in `s`.** -/
theorem ode_s {F : ℝ × ℝ → ℝ} {h : Rad (Ioi 0)} (hF : Sol m (2 * n) F (LeftMean.jm h)) {Φ : ℝ → Ct} (hc : Continuous Φ) (hΦ : ∀ s, 0 ≤ s → ∀ t, Φ s t = F (s, t)) :
    (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), h s = (√Real.pi)⁻¹ * (Real.exp (-s) * i0 (wz m n (Real.exp (-s)) * Φ s))) ∧
    ∀ s, 0 < s → HasDerivAt Φ (-(Real.exp (-s) • bz m n (Real.exp (-s)) (Φ s))) s := by
  have hpi := Real.pi_pos
  have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 hpi).ne'
  have hv : ∀ s, 0 < s → ∀ t : Icc (0 : ℝ) Real.pi, (Real.exp (-s) • (wz m n (Real.exp (-s)) * Φ s)) t = V m n (s, t) * F (s, t) := fun s hs t => by
    rw [ContinuousMap.smul_apply, ContinuousMap.mul_apply, smul_eq_mul, ← mul_assoc, wz_apply m n hs t, hΦ s hs.le]
  have h1 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), h s = (√Real.pi)⁻¹ * (Real.exp (-s) * i0 (wz m n (Real.exp (-s)) * Φ s)) := by
    filter_upwards [mn_img (ev2 n) hF, mn_congr (LeftMean.jm_ae h), ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3
    rw [a2, mn_fst fun s => h s / √Real.pi, hf2] at a1
    have a4 : Real.exp (-s) * i0 (wz m n (Real.exp (-s)) * Φ s) = mn (fun p => V m n p * F p) s := by
      rw [← smul_eq_mul, ← map_smul, i0_apply, it_eq (u := fun x => V m n (s, x) * F (s, x)) pi_mem (hv s a3), integral_Ioc_eq_integral_Ioo]; rfl
    rw [a4, ← a1]; field_simp; rw [Real.sq_sqrt hpi.le]
  refine ⟨h1, fun s₀ hs₀ => ?_⟩
  set κ : ℝ → Ct := fun s => -(Real.exp (-s) • bz m n (Real.exp (-s)) (Φ s)) with hκ
  have hκc : ∀ s, 0 < s → ContinuousAt κ s := fun s hs => by
    have a1 : ContinuousAt (fun s : ℝ => Real.exp (-s)) s := by fun_prop
    have a2 : ContinuousAt (fun s : ℝ => bz m n (Real.exp (-s))) s := ContinuousAt.comp (g := bz m n) (bz_ana m n (exp_lt hs)).continuousAt a1
    exact (a1.smul (a2.clm_apply hc.continuousAt)).neg
  have hκe : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), ∀ t : Icc (0 : ℝ) Real.pi, κ s t = ∫ y in Ioc 0 (t : ℝ), mix m n F (LeftMean.jm h) (s, y) := by
    have hint := LeftKer.slice_int ((LeftMean.jm h).2 |> fun _ => Lp.memLp (LeftMean.jm h))
    filter_upwards [h1, LeftMean.ae_slices (LeftMean.jm_ae h), hint, ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3 a4 t
    set v := wz m n (Real.exp (-s)) * Φ s with hvd
    have b1 : κ s t = -(1 / 2 * (it (Real.exp (-s) • v) t - t / Real.pi * it (Real.exp (-s) • v) Real.pi)) := by
      rw [hκ]; simp only [bz_apply, ContinuousMap.neg_apply, ContinuousMap.smul_apply, sg_apply, smul_eq_mul, it_smul]; ring
    have hsub : Ioc 0 (t : ℝ) ⊆ Ioc 0 Real.pi := Ioc_subset_Ioc_right t.2.2
    have c1 : IntegrableOn (fun y => V m n (s, y) * F (s, y)) (Ioc 0 (t : ℝ)) := by
      have : IntegrableOn (IccExtend hpi.le (Real.exp (-s) • v)) (Ioc 0 (t : ℝ)) :=
        ((ext_cont _).continuousOn.integrableOn_compact isCompact_Icc).mono_set (Ioc_subset_Icc_self (a := 0) (b := (t : ℝ)))
      refine this.congr ((ae_restrict_mem measurableSet_Ioc).mono fun y hy => ?_)
      have hy' : y ∈ Icc 0 Real.pi := ⟨hy.1.le, hy.2.trans t.2.2⟩
      rw [IccExtend_of_mem _ _ hy', hv s a4]
    have c2 : (fun y => LeftMean.jm h (s, y)) =ᵐ[volume.restrict (Ioc 0 (t : ℝ))] fun _ => h s / √Real.pi := by
      rw [← restrict_Ioo_eq_restrict_Ioc] at *
      exact ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right t.2.2) le_rfl) a2
    have b2 : ∫ y in Ioc 0 (t : ℝ), mix m n F (LeftMean.jm h) (s, y) = 1 / 2 * (h s / √Real.pi * t - ∫ y in Ioc 0 (t : ℝ), V m n (s, y) * F (s, y)) := by
      have d1 : ∫ y in Ioc 0 (t : ℝ), h s / √Real.pi = h s / √Real.pi * t := by
        rw [setIntegral_const, measureReal_def, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal t.2.1, smul_eq_mul, mul_comm]
      rw [← d1, ← integral_sub (integrable_const _) c1, ← integral_const_mul]
      refine integral_congr_ae (c2.mono fun y hy => ?_)
      simp only [mix, hy]; ring
    rw [b1, b2, it_eq (u := fun x => V m n (s, x) * F (s, x)) t.2 (hv s a4), a1]
    have b3 : it (Real.exp (-s) • v) Real.pi = Real.exp (-s) * i0 v := by rw [it_smul, i0_apply]
    rw [b3]
    have b4 : (√Real.pi)⁻¹ * (Real.exp (-s) * i0 v) / √Real.pi = Real.exp (-s) * i0 v / Real.pi := by
      field_simp; rw [Real.sq_sqrt hpi.le, mul_comm]
    rw [b4]; ring
  -- the integrated equation
  have hF1 := hF.1
  rw [hf2] at hF1
  have key : ∀ a b, 0 < a → a ≤ b → Φ b - Φ a = ∫ s in a..b, κ s := fun a b ha hab => by
    have hii : IntervalIntegrable κ volume a b := ContinuousOn.intervalIntegrable fun x hx => by
      rw [uIcc_of_le hab] at hx; exact (hκc x (ha.trans_le hx.1)).continuousWithinAt
    ext t
    have e1 : (∫ s in a..b, κ s) t = ∫ s in a..b, κ s t := ((ContinuousMap.evalCLM ℝ t).intervalIntegral_comp_comm hii).symm
    have hb := hF1.int b t (ha.le.trans hab) t.2
    have ha' := hF1.int a t ha.le t.2
    have p : ∀ c, 0 ≤ c → F (c, t) = ∫ x in Ioc 0 c, ∫ y in Ioc 0 (t : ℝ), mix m n F (LeftMean.jm h) (x, y) := fun c hc => by
      have hi := hF1.int c t hc t.2
      rw [hF1.eq c t hc t.2, dprim, fub hi]
    have q : IntegrableOn (fun x => ∫ y in Ioc 0 (t : ℝ), mix m n F (LeftMean.jm h) (x, y)) (Ioc 0 b) := fub_int hb
    rw [e1, ContinuousMap.sub_apply, hΦ b (ha.le.trans hab), hΦ a ha.le, p b (ha.le.trans hab), p a ha.le, intervalIntegral.integral_of_le hab,
      ← Ioc_union_Ioc_eq_Ioc ha.le hab, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc (q.mono_set (Ioc_subset_Ioc_right hab))
        (q.mono_set (Ioc_subset_Ioc_left ha.le)), add_sub_cancel_left]
    refine integral_congr_ae ?_
    have hsub : Ioc a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans hx.1
    have hae : ∀ᵐ s ∂volume.restrict (Ioc a b), ∀ t : Icc (0 : ℝ) Real.pi, κ s t = ∫ y in Ioc 0 (t : ℝ), mix m n F (LeftMean.jm h) (s, y) :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hκe
    filter_upwards [hae] with s hs using (hs t).symm
  have h2 : ∀ᶠ s in 𝓝 s₀, Φ s = Φ (s₀ / 2) + ∫ x in (s₀ / 2)..s, κ x := by
    filter_upwards [Ioi_mem_nhds (show s₀ / 2 < s₀ by linarith)] with s hs
    rw [← key (s₀ / 2) s (by linarith) (le_of_lt hs)]; abel
  refine HasDerivAt.congr_of_eventuallyEq (HasDerivAt.const_add _ ?_) h2
  have hco : ContinuousOn κ (Ioi 0) := fun x hx => (hκc x hx).continuousWithinAt
  refine intervalIntegral.integral_hasDerivAt_right (ContinuousOn.intervalIntegrable fun x hx => ?_) ?_ (hκc s₀ hs₀)
  · rw [uIcc_of_le (by linarith)] at hx; exact (hκc x (by linarith [hx.1])).continuousWithinAt
  · exact hco.stronglyMeasurableAtFilter isOpen_Ioi s₀ hs₀

/-- **Analyticity.** -/
theorem ana (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : h ∈ Nn m (2 * n)) :
    ∃ G : ℝ → ℝ, (∀ z ∈ Ico (0 : ℝ) 1, AnalyticAt ℝ G z) ∧ G 0 = 0 ∧ ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), h s = G (Real.exp (-s)) := by
  obtain ⟨F, hF⟩ := (mem_rng_iff (Or.inl (ev2 n)) fun _ => by omega).1 hh
  obtain ⟨Φ, hc, hΦ⟩ := exists_fc hF.1.cont
  obtain ⟨h1, h2⟩ := ode_s hF hc hΦ
  set u : ℝ → Ct := fun z => Φ (-Real.log z) with hu
  have hode : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt u (bz m n z (u z)) z := fun z hz => by
    have hs : 0 < -Real.log z := by have := Real.log_neg hz.1 hz.2; linarith
    have e : Real.exp (-(-Real.log z)) = z := by rw [neg_neg, Real.exp_log hz.1]
    have h3 := h2 _ hs
    rw [e] at h3
    have h4 := h3.scomp z (Real.hasDerivAt_log hz.1.ne').neg
    have e2 : (-z⁻¹) • -(z • bz m n z (Φ (-Real.log z))) = bz m n z (u z) := by
      rw [neg_smul_neg, smul_smul, inv_mul_cancel₀ hz.1.ne', one_smul]
    rw [e2] at h4; exact h4
  set g₀ : (ℝ → Ct) → ℝ → ℝ := fun v z => (√Real.pi)⁻¹ * (z * i0 (wz m n z * v z)) with hg0
  have hga : ∀ (v : ℝ → Ct) (z : ℝ), |z| < 1 → AnalyticAt ℝ v z → AnalyticAt ℝ (g₀ v) z := fun v z hz hv =>
    analyticAt_const.mul (analyticAt_id.mul ((i0.analyticAt _).comp ((wz_ana m n hz).mul hv)))
  have hsol : ∀ z ∈ Ico (0 : ℝ) 1, ∃ v : ℝ → Ct, AnalyticAt ℝ v z ∧ ∀ᶠ x in 𝓝 z, x ∈ Ioo (0 : ℝ) 1 → u x = v x := fun z hz =>
    LeftOde.analytic_solution (bz_ana m n (by rw [abs_of_nonneg hz.1]; exact hz.2)) (convex_Ioo 0 1) isOpen_Ioo hode
  obtain ⟨v₀, hv0, hv1⟩ := hsol 0 ⟨le_rfl, zero_lt_one⟩
  refine ⟨fun z => if z ≤ 0 then g₀ v₀ z else g₀ u z, fun z hz => ?_, ?_, ?_⟩
  · rcases hz.1.eq_or_lt with h0 | h0
    · rw [← h0]
      refine (hga v₀ 0 (by simp) hv0).congr ?_
      filter_upwards [hv1, Iio_mem_nhds (zero_lt_one' ℝ)] with x hx hx1
      split_ifs with hx0
      · rfl
      · rw [hg0]; simp only; rw [hx ⟨not_le.1 hx0, hx1⟩]
    · obtain ⟨v, hv, hv'⟩ := hsol z hz
      refine (hga v z (by rw [abs_of_pos h0]; exact hz.2) hv).congr ?_
      filter_upwards [hv', Ioo_mem_nhds h0 hz.2] with x hx hx1
      rw [ite_eq_right (not_le.2 hx1.1), hg0]; simp only; rw [hx hx1]
  · simp [hg0]
  · filter_upwards [h1] with s hs
    rw [ite_eq_right (not_le.2 (Real.exp_pos _)), hs, hg0, hu]; simp only; rw [Real.log_exp, neg_neg]

end PrescribedMean.LeftAna
