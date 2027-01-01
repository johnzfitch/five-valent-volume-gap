/-
The left end, part 35: the growth of the cost on long intervals. It is `e^{DY}` up to constants, with `D` the largest order of an obstruction at infinity.
-/
import PrescribedMean.LeftRep

namespace PrescribedMean.LeftLong

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftCount LeftWhole LeftAna LeftGerm LeftObs LeftRep LeftCost LeftRange

variable {m n D : ℕ}

/-- The part of an obstruction beyond `Y`. -/
theorem upper_tail {h : Rad (Ioi 0)} {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hD : 0 < D) (ho : analyticOrderAt g 0 = D)
    (hh : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), h s = g (Real.exp (-s))) :
    ∃ C > 0, ∃ Y₀ > 0, ∀ Y ≥ Y₀, ∀ w : Rad (Ioi 0), (∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), w s = (Ici Y).indicator h s) → ‖w‖ ≤ C * Real.exp (-(D * Y)) := by
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  obtain ⟨k, hk, -, h1⟩ := (hg.analyticOrderAt_eq_natCast).1 ho
  obtain ⟨M, hM, h2⟩ : ∃ M > 0, ∀ᶠ z in 𝓝 (0 : ℝ), |k z| ≤ M := by
    refine ⟨|k 0| + 1, by positivity, ?_⟩
    exact (hk.continuousAt.abs.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ h => le_of_lt h
  have ht : Tendsto (fun Y : ℝ => Real.exp (-Y)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  obtain ⟨Y₀, h3⟩ := eventually_atTop.1 (ht.eventually (h1.and h2))
  refine ⟨M, hM, max Y₀ 1, by positivity, fun Y hY w hw => ?_⟩
  have hY1 := (le_max_left _ _).trans hY
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  have hneg : (-2 * D : ℝ) < 0 := by linarith
  have hin := integrableOn_exp_mul_Ioi hneg Y
  have h4 : (fun s => w s ^ 2) ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] (Ioi Y).indicator fun s => M ^ 2 * Real.exp (-2 * D * s) := by
    have hne : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ≠ Y := ae_restrict_of_ae (Measure.ae_ne volume Y)
    filter_upwards [hw, hh, hne] with s a1 a2 a3
    rw [a1]
    by_cases hs : s ∈ Ioi Y
    · rw [indicator_of_mem hs, indicator_of_mem (mem_Ici.2 (le_of_lt hs)), a2]
      obtain ⟨b1, b2⟩ := h3 s (hY1.trans (le_of_lt hs))
      rw [b1, sub_zero, smul_eq_mul, mul_pow, ← pow_mul, ← Real.exp_nat_mul, mul_comm]
      refine mul_le_mul (sq_le_sq' (neg_le_of_abs_le b2) (le_of_abs_le b2)) (le_of_eq ?_) (Real.exp_pos _).le (sq_nonneg _)
      congr 1; push_cast; ring
    · rw [indicator_of_notMem hs, indicator_of_notMem (s := Ici Y) fun h => hs (lt_of_le_of_ne (mem_Ici.1 h) a3.symm)]
      norm_num
  have h5 : Integrable ((Ioi Y).indicator fun s => M ^ 2 * Real.exp (-2 * D * s)) (volume.restrict (Ioi (0 : ℝ))) :=
    ((integrable_indicator_iff measurableSet_Ioi).2 (hin.const_mul (M ^ 2))).restrict
  rw [rad_sq]
  refine (integral_mono_ae (rad_int w) h5 h4).trans ?_
  rw [integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi, inter_eq_left.2 (Ioi_subset_Ioi hY0.le), integral_const_mul,
    integral_exp_mul_Ioi hneg, mul_pow, ← Real.exp_nat_mul]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have e : ((2 : ℕ) : ℝ) * -(D * Y) = -2 * D * Y := by push_cast; ring
  rw [e, neg_div, ← div_neg, neg_mul, neg_neg]
  exact div_le_self (Real.exp_pos _).le (by have : (1 : ℝ) ≤ D := by exact_mod_cast hD
                                            linarith)

theorem pz_zero {h : Rad (Ioi 0)} (hh : h ∈ Nn m (2 * n)) : pz m (2 * n) (LeftMean.jm h) = 0 :=
  Submodule.starProjection_orthogonal_apply_eq_zero (mem_Nn.1 hh)

theorem pz_le (x : H) : ‖pz m (2 * n) x‖ ≤ ‖x‖ := Submodule.norm_starProjection_apply_le _ x

/-- **The lower bound of the cost.** -/
theorem lower {h : Rad (Ioi 0)} (hh : h ∈ Nn m (2 * n)) (h0 : h ≠ 0) {g : ℝ → ℝ} (hg : AnalyticAt ℝ g 0) (hD : 0 < D) (ho : analyticOrderAt g 0 = D)
    (hgh : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), h s = g (Real.exp (-s))) :
    ∃ a > 0, ∃ Y₀ > 0, ∀ Y ≥ Y₀, ENNReal.ofReal (a * Real.exp (D * Y)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) := by
  obtain ⟨C, hC, Y₁, hY₁, h1⟩ := upper_tail hg hD ho hgh
  have hn : 0 < ‖h‖ := norm_pos_iff.2 h0
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have ht : Tendsto (fun Y : ℝ => C * Real.exp (-(D * Y))) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hD')).const_mul C
    simpa using this
  obtain ⟨Y₂, h2⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds (half_pos hn)))
  refine ⟨‖h‖ / (2 * C), by positivity, max Y₁ Y₂, lt_max_of_lt_left hY₁, fun Y hY => ?_⟩
  have hK : Ioo (0 : ℝ) Y ⊆ Ioi 0 := fun _ hx => hx.1
  obtain ⟨E, e1, e2, -⟩ := exists_ex measurableSet_Ioo hK
  obtain ⟨R, r1⟩ := exists_rs hK
  have e3 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), E (R h) s = (Ioo (0 : ℝ) Y).indicator h s := by
    have := (ae_restrict_iff' measurableSet_Ioo).1 (r1 h)
    filter_upwards [e1 (R h), ae_restrict_of_ae this] with s a1 a2
    rw [a1]
    by_cases hs : s ∈ Ioo (0 : ℝ) Y
    · rw [indicator_of_mem hs, indicator_of_mem hs, a2 hs]
    · rw [indicator_of_notMem hs, indicator_of_notMem hs]
  have h3 : ‖h - E (R h)‖ ≤ C * Real.exp (-(D * Y)) := by
    refine h1 Y ((le_max_left _ _).trans hY) _ ?_
    filter_upwards [e3, Lp.coeFn_sub h (E (R h)), ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3
    rw [a2, Pi.sub_apply, a1]
    by_cases hs : s ∈ Ici Y
    · rw [indicator_of_mem hs, indicator_of_notMem fun h => not_lt.2 (mem_Ici.1 hs) h.2, sub_zero]
    · rw [indicator_of_notMem hs, indicator_of_mem (show s ∈ Ioo (0 : ℝ) Y from ⟨a3, not_le.1 hs⟩), sub_self]
  have h4 := h2 Y ((le_max_right _ _).trans hY)
  have h5 : ‖h‖ / 2 ≤ ‖R h‖ := by
    rw [← e2]; have := norm_sub_norm_le h (E (R h)); linarith
  have h6 : 0 < ‖R h‖ := (half_pos hn).trans_le h5
  have h7 : ‖pz m (2 * n) (LeftMean.jm (E (R h)))‖ ≤ C * Real.exp (-(D * Y)) := by
    have : pz m (2 * n) (LeftMean.jm (E (R h))) = -pz m (2 * n) (LeftMean.jm (h - E (R h))) := by
      rw [map_sub, map_sub, pz_zero hh, zero_sub, neg_neg]
    rw [this, norm_neg]
    exact (pz_le _).trans ((LeftMean.norm_jm_eq _).trans_le h3)
  have h8 := le_cost (m := m) (dn := 2 * n) measurableSet_Ioo hK e1 (y := ‖R h‖⁻¹ • R h) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h6.ne'])
    (r := 2 * C / ‖h‖ * Real.exp (-(D * Y))) (by positivity) (by
      rw [map_smul, map_smul, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_le_iff₀ h6]
      refine h7.trans ?_
      calc _ = ‖h‖ / 2 * (2 * C / ‖h‖ * Real.exp (-(D * Y))) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right h5 (by positivity))
  refine le_trans (le_of_eq ?_) h8
  congr 1
  rw [Real.exp_neg]; field_simp

/-- **The upper bound of the cost.** -/
theorem upper (hmn : m ≤ n) {G : Fin n → ℝ → ℝ} {Λ : (Fin n → ℝ) ≃ₗ[ℝ] Nn m (2 * n)} (h1 : ∀ j, ∀ z ∈ Ico (0 : ℝ) 1, AnalyticAt ℝ (G j) z) (h2 : ∀ j, G j 0 = 0)
    (h3 : ∀ a, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), (Λ a : Rad (Ioi 0)) s = ga G a (Real.exp (-s))) (hD : LinearMap.ker (T G D) = ⊥) :
    ∃ b > 0, ∃ Y₀ > 0, ∀ Y ≥ Y₀, cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (b * Real.exp (D * Y)) := by
  have hfd : FiniteDimensional ℝ (Nn m (2 * n)) := (finrank_Nn hmn).1
  obtain ⟨c, hc, Y₀, hY₀, h4⟩ := LeftTail.tail (fun j => h1 j 0 ⟨le_rfl, zero_lt_one⟩) h2 hD
  obtain ⟨c₁, hc₁, h5⟩ := lower_bd hmn (Nn m (2 * n))ᗮ (Submodule.isClosed_orthogonal _) fun y a1 a2 => by
    have := (Submodule.mem_orthogonal _ _).1 a1 y a2
    exact inner_self_eq_zero.1 this
  set Λ' : (Fin n → ℝ) →L[ℝ] Nn m (2 * n) := LinearMap.toContinuousLinearMap (Λ : (Fin n → ℝ) →ₗ[ℝ] Nn m (2 * n)) with hΛ
  set M := ‖Λ'‖ + 1 with hM
  have hM0 : 0 < M := by positivity
  have h6 : ∀ a, ‖(Λ a : Rad (Ioi 0))‖ ≤ M * ‖a‖ := fun a => (Λ'.le_opNorm a).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
  have hsc : 0 < √c := Real.sqrt_pos.2 hc
  refine ⟨(M / √c + 1) / c₁, by positivity, Y₀, hY₀, fun Y hY => ?_⟩
  have hY0 : 0 < Y := lt_of_lt_of_le hY₀ hY
  have hK : Ioo (0 : ℝ) Y ⊆ Ioi 0 := fun _ hx => hx.1
  obtain ⟨E, e1, e2, -⟩ := exists_ex measurableSet_Ioo hK
  have he : 0 < Real.exp (D * Y) := Real.exp_pos _
  have he1 : 1 ≤ Real.exp (D * Y) := Real.one_le_exp (by positivity)
  have key : ∀ y : Rad (Ioo 0 Y), c₁ / ((M / √c + 1) * Real.exp (D * Y)) * ‖y‖ ≤ ‖pz m (2 * n) (LeftMean.jm (E y))‖ := fun y => by
    set u := E y with hu
    set p : Nn m (2 * n) := (Nn m (2 * n)).orthogonalProjectionOnto u with hp
    set k : Rad (Ioi 0) := u - p with hk
    have k1 : k ∈ (Nn m (2 * n))ᗮ := Submodule.sub_starProjection_mem_orthogonal u
    have k2 : pz m (2 * n) (LeftMean.jm u) = pz m (2 * n) (LeftMean.jm k) := by rw [hk, map_sub, map_sub, pz_zero p.2, sub_zero]
    have k3 := h5 k k1
    rw [← k2] at k3
    set a := Λ.symm p with ha
    have hap : Λ a = p := Λ.apply_symm_apply p
    have hcont : ContinuousOn (fun s => ga G a (Real.exp (-(Y + s)))) (Icc 0 1) :=
      (ga_cont h1 a).comp (f := fun s => Y + s) (by fun_prop) fun s hs => (show 0 < Y + s by linarith [hs.1])
    have k4 := h4 Y hY a hcont
    have hsub : Ioc Y (Y + 1) ⊆ Ioi (0 : ℝ) := fun x hx => hY0.trans hx.1
    have k5 : ∫ s in (0 : ℝ)..1, ga G a (Real.exp (-(Y + s))) ^ 2 ≤ ‖k‖ ^ 2 := by
      have b1 : ∫ s in (0 : ℝ)..1, ga G a (Real.exp (-(Y + s))) ^ 2 = ∫ s in Ioc Y (Y + 1), k s ^ 2 := by
        rw [intervalIntegral.integral_comp_add_left (fun s => ga G a (Real.exp (-s)) ^ 2) Y, add_zero, intervalIntegral.integral_of_le (by linarith)]
        refine integral_congr_ae ?_
        have c1 := ae_mono (Measure.restrict_mono hsub le_rfl) (h3 a)
        have c2 := ae_mono (Measure.restrict_mono hsub le_rfl) (e1 y)
        have c3 := ae_mono (Measure.restrict_mono hsub le_rfl) (Lp.coeFn_sub u (p : Rad (Ioi 0)))
        filter_upwards [c1, c2, c3, ae_restrict_mem measurableSet_Ioc] with s d1 d2 d3 d4
        rw [hap] at d1
        rw [hk, d3, Pi.sub_apply, hu, d2, indicator_of_notMem fun h => lt_asymm h.2 d4.1, d1]; ring
      rw [b1, rad_sq]
      exact setIntegral_mono_set (rad_int k) (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub)
    have k6 : √c * Real.exp (-(D * Y)) * ‖a‖ ≤ ‖k‖ := by
      refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
      rw [mul_pow, mul_pow, Real.sq_sqrt hc.le]; exact k4.trans k5
    have k7 : ‖(p : Rad (Ioi 0))‖ ≤ M / √c * Real.exp (D * Y) * ‖k‖ := by
      have := h6 a
      rw [hap] at this
      refine this.trans ?_
      calc _ = M / √c * Real.exp (D * Y) * (√c * Real.exp (-(D * Y)) * ‖a‖) := by rw [Real.exp_neg]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left k6 (by positivity)
    have k8 : ‖y‖ ≤ (M / √c + 1) * Real.exp (D * Y) * ‖k‖ := by
      rw [← e2 y]
      calc ‖u‖ = ‖k + p‖ := by rw [hk, sub_add_cancel]
        _ ≤ ‖k‖ + ‖(p : Rad (Ioi 0))‖ := norm_add_le _ _
        _ ≤ Real.exp (D * Y) * ‖k‖ + M / √c * Real.exp (D * Y) * ‖k‖ := add_le_add (le_mul_of_one_le_left (norm_nonneg _) he1) k7
        _ = _ := by ring
    refine le_trans ?_ k3
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_assoc]
    exact mul_le_mul_of_nonneg_left (k8.trans_eq (mul_comm _ _)) hc₁.le
  refine (cost_le (m := m) (dn := 2 * n) measurableSet_Ioo hK e1 (by positivity) key).2.trans (le_of_eq ?_)
  congr 1; field_simp

/-- **The growth of the cost.** -/
theorem long (hmn : m ≤ n) (hn : 0 < n) :
    ∃ D : ℕ, n ≤ D ∧ IsGreatest {d : ℕ | ∃ h g, h ≠ 0 ∧ (∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) ∧ IsObstruction h g ∧ analyticOrderAt g 0 = d} D ∧
      ∃ a b Y₀ : ℝ, 0 < a ∧ 0 < b ∧ ∀ Y ≥ Y₀, ENNReal.ofReal (a * Real.exp (D * Y)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) ∧
        cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (b * Real.exp (D * Y)) := by
  obtain ⟨G, Λ, h1, h2, h3⟩ := rep hmn
  obtain ⟨D, d1, d2, ⟨a₀, d3, d4⟩, d5⟩ := exists_D (fun j => h1 j 0 ⟨le_rfl, zero_lt_one⟩) h2 (indep h1 h3) hn
  have hne : ∀ a, a ≠ 0 → (Λ a : Rad (Ioi 0)) ≠ 0 := fun a ha h => ha (Λ.map_eq_zero_iff.1 (Subtype.ext h))
  refine ⟨D, d1, ⟨⟨Λ a₀, ga G a₀, hne a₀ d3, orth_of_mem hmn (Λ a₀).2, isObs h1 h2 h3 a₀, d4⟩, ?_⟩, ?_⟩
  · rintro d ⟨h, g, c1, c2, c3, c4⟩
    have c5 : h ∈ Nn m (2 * n) := mem_Nn_of hmn c2
    have c6 : (Λ (Λ.symm ⟨h, c5⟩) : Rad (Ioi 0)) = h := by rw [Λ.apply_symm_apply]
    rw [← c6] at c3 c1
    have c7 : Λ.symm ⟨h, c5⟩ ≠ 0 := fun h0 => c1 (by rw [h0, map_zero]; rfl)
    have c8 := d5 _ c7
    rw [← obs_order h1 h3 _ c3, c4] at c8
    exact_mod_cast c8
  · obtain ⟨a, ha, Y₁, -, h4⟩ := lower (Λ a₀).2 (hne a₀ d3) (ga_ana' h1 a₀ 0 ⟨le_rfl, zero_lt_one⟩) (hn.trans_le d1) d4 (h3 a₀)
    obtain ⟨b, hb, Y₂, -, h5⟩ := upper hmn h1 h2 h3 d2
    exact ⟨a, b, max Y₁ Y₂, ha, hb, fun Y hY => ⟨h4 Y ((le_max_left _ _).trans hY), h5 Y ((le_max_right _ _).trans hY)⟩⟩

end PrescribedMean.LeftLong
