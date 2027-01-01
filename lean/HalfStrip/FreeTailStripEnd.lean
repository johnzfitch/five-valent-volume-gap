/-
From flattened tails to the tail: a continuous functional that vanishes on the closed graph vanishes on the pair. For Section 3 of
`HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripFlat
import HalfStrip.FreeTailStripZero

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology Corner HalfStrip.Tail
open scoped ENNReal

variable {m n lam c a : ℝ} {f k : ℝ × ℝ → ℝ}

/-- A vector outside a closed subspace of `H × H` is separated from it by a functional. -/
theorem exists_functional {K : Submodule ℝ (H × H)} (hK : IsClosed (K : Set (H × H))) {q : H × H} (hq : q ∉ K) :
    ∃ u₁ u₂ : H, (∀ p ∈ K, inner ℝ u₁ p.1 + inner ℝ u₂ p.2 = 0) ∧ inner ℝ u₁ q.1 + inner ℝ u₂ q.2 ≠ 0 := by
  obtain ⟨f, x, hf, hx⟩ := geometric_hahn_banach_closed_point K.convex hK hq
  let f1 := (InnerProductSpace.toDual ℝ H).symm (f.comp (ContinuousLinearMap.inl ℝ H H))
  let f2 := (InnerProductSpace.toDual ℝ H).symm (f.comp (ContinuousLinearMap.inr ℝ H H))
  have e : ∀ x : H × H, inner ℝ f1 x.1 + inner ℝ f2 x.2 = f x := fun x => by
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
    rw [← map_add]; simp
  have hx0 : 0 < x := by simpa using hf 0 K.zero_mem
  refine ⟨f1, f2, fun p hp => ?_, by rw [e]; linarith⟩
  rw [e]
  by_contra h
  have h1 := hf ((x / f p) • p) (K.smul_mem _ hp)
  rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ h] at h1
  exact lt_irrefl _ h1

theorem norm_sq_eq (u : H) : ‖u‖ₑ ^ 2 = ∫⁻ p, ENNReal.ofReal (u p ^ 2) ∂mu := by
  rw [Lp.enorm_def, eLpNorm_two_sq (Lp.aestronglyMeasurable u)]

/-- The integral over the band of a function that vanishes for `U ≤ c`. -/
theorem integral_band (hc : 0 < c) {g : ℝ × ℝ → ℝ} (h : ∀ p : ℝ × ℝ, p.1 ≤ c → g p = 0) :
    ∫ q in band c, g q = ∫ p, jac c p * g (Phi c p) ∂mu := by
  have h1 := integral_far hc MeasurableSet.univ g
  rw [inter_univ, preimage_univ, inter_univ] at h1
  rw [← h1]
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_band c) (prod_mono (subset_univ _) le_rfl) fun q hq =>
    h q (not_lt.1 fun h' => hq.2 ⟨h', hq.1.2⟩)

/-- **The tail** is in the closed graph. -/
theorem tail_mem (hc : 0 < c) (ha : 0 < a) (hU : 1 ≤ c * Real.cosh a) (h : IsTail c lam (c * Real.cosh a) f k) {q : H × H}
    (h1 : ∀ᵐ p ∂mu, q.1 p = f (Phi c p)) (h2 : ∀ᵐ p ∂mu, q.2 p = pull m n c f k p) : q ∈ stripGraph m n lam c False := by
  classical
  obtain ⟨fd, kd, -, mkd, hfl, hlim⟩ := exists_flattened hc hU h
  by_contra hq
  obtain ⟨u₁, u₂, hu, hne⟩ := exists_functional isClosed_stripGraph hq
  obtain ⟨W, hW⟩ := exists_wmul m n ha
  -- the pairs of the flattened tails
  have hex : ∀ δ : ℝ, ∃ r : H × H, 0 < δ → (∀ᵐ p ∂mu, r.1 p = fd δ (Phi c p)) ∧ ∀ᵐ p ∂mu, r.2 p = pull m n c (fd δ) (kd δ) p := fun δ => by
    by_cases hδ : 0 < δ
    · obtain ⟨r, h3⟩ := exists_pair m n hc ha (hfl δ hδ).1; exact ⟨r, fun _ => h3⟩
    · exact ⟨0, fun h => absurd h hδ⟩
  choose r hr using hex
  have hmem : ∀ δ, 0 < δ → r δ ∈ stripGraph m n lam c False := fun δ hδ => flattened_mem hc ha hU h hδ (hfl δ hδ) (hr δ hδ).1 (hr δ hδ).2
  -- the first components converge
  have hc1 : Tendsto (fun δ => q.1 - (r δ).1) (𝓝[>] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_enorm_tendsto_zero]
    have h3 : Tendsto (fun δ => (ENNReal.ofReal (cmp c a) *
        ∫⁻ p in band c, ENNReal.ofReal ((fd δ p - f p) ^ 2 / (bra p.1 * wall c p.2))) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have h4 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (cmp c a)) hlim (.inr ENNReal.ofReal_ne_top)
      rw [mul_zero] at h4
      have h5 := (ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp h4
      simpa [Function.comp_def] using h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (.of_forall fun _ => zero_le) ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have h4 : ‖q.1 - (r δ).1‖ₑ ^ 2 ≤ ENNReal.ofReal (cmp c a) * ∫⁻ p in band c, ENNReal.ofReal ((fd δ p - f p) ^ 2 / (bra p.1 * wall c p.2)) := by
      refine le_of_eq_of_le ?_ (le_norm_f (f := fun p => fd δ p - f p) hc ha fun p hp => by rw [(h.left p hp).1, ((hfl δ hδ).1.left p hp).1, sub_zero])
      rw [norm_sq_eq]
      refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub q.1 (r δ).1, h1, (hr δ hδ).1] with p e1 e2 e3
      rw [e1, Pi.sub_apply, e2, e3]; congr 1; ring
    calc ‖q.1 - (r δ).1‖ₑ = (‖q.1 - (r δ).1‖ₑ ^ 2) ^ (1 / 2 : ℝ) := by
          rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]; norm_num
      _ ≤ _ := by gcongr
  -- the functional in the plane
  set g : ℝ × ℝ → ℝ := fun x => if c * Real.cosh a < x.1 then 1 / 2 * u₂ (Psi c x) else 0 with hg
  have mu2 : Measurable u₂ := (Lp.stronglyMeasurable u₂).measurable
  have mg : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_fst) ((mu2.comp (measurable_Psi c)).const_mul _) measurable_const
  have g0 : ∀ x : ℝ × ℝ, x.1 ≤ c * Real.cosh a → g x = 0 := fun x hx => by simp [hg, not_lt.2 hx]
  have g1 : ∀ p ∈ strip, a < p.1 → g (Phi c p) = 1 / 2 * u₂ p := fun p hp hpa => by
    have h5 : c * Real.cosh a < (Phi c p).1 := not_le.1 fun h => absurd ((Phi_le_iff hc ha hp.1.le).1 h) (not_le.2 hpa)
    simp only [hg, h5, ite_true]; rw [Psi_Phi hc (strip_subset_closedStrip hp)]
  have gn : ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 / (bra p.1 * wall c p.2)) < ⊤ := by
    refine (norm_f_le hc ha g0).trans_lt (lt_of_le_of_lt (lintegral_mono_ae (ae_mem_strip.mono fun p hp => ?_)) ((memLp_two_iff (Lp.aestronglyMeasurable u₂)).1 (Lp.memLp u₂)))
    refine ENNReal.ofReal_le_ofReal ?_
    rcases le_or_gt p.1 a with h3 | h3
    · rw [g0 _ ((Phi_le_iff hc ha hp.1.le).2 h3), zero_pow two_ne_zero]; exact sq_nonneg _
    · rw [g1 p hp h3]; nlinarith [sq_nonneg (u₂ p)]
  have hI : ∀ δ, 0 < δ → ∫ p in band c, g p * (k p - kd δ p) =
      (inner ℝ u₁ q.1 + inner ℝ u₂ q.2) - (inner ℝ u₁ (q.1 - (r δ).1) + inner ℝ u₂ (W (q.1 - (r δ).1))) := fun δ hδ => by
    have e0 : inner ℝ u₂ (q.2 - (r δ).2 - W (q.1 - (r δ).1)) = ∫ p in band c, g p * (k p - kd δ p) := by
      rw [integral_band hc fun p hp => by rw [g0 p (hp.trans (lt_cosh hc ha).le), zero_mul], inner_eq]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (q.2 - (r δ).2) (W (q.1 - (r δ).1)), Lp.coeFn_sub q.2 (r δ).2, Lp.coeFn_sub q.1 (r δ).1, hW (q.1 - (r δ).1), h1, h2,
        (hr δ hδ).1, (hr δ hδ).2, ae_mem_strip, ae_restrict_of_ae (s := strip) (ae_fst_ne a)] with p e1 e2 e3 e4 e5 e6 e7 e8 hp hpa
      rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e4, e3, Pi.sub_apply, e5, e6, e7, e8]
      simp only [pull]
      rcases lt_or_gt_of_ne hpa with h3 | h3
      · have h4 := (Phi_le_iff hc ha hp.1.le).2 h3.le
        have h5 := h.left _ h4
        have h6 := (hfl δ hδ).1.left _ h4
        rw [h5.1, h5.2, h6.1, h6.2]; simp
      · simp only [h3.le, ite_true]
        rw [g1 p hp h3]; ring
    have e1 := hu _ (hmem δ hδ)
    rw [← e0]
    simp only [inner_sub_right]
    linarith
  have hlimI : Tendsto (fun δ => ∫ p in band c, g p * (k p - kd δ p)) (𝓝[>] 0) (𝓝 (inner ℝ u₁ q.1 + inner ℝ u₂ q.2)) := by
    have h3 : Tendsto (fun δ => (inner ℝ u₁ q.1 + inner ℝ u₂ q.2) - (inner ℝ u₁ (q.1 - (r δ).1) + inner ℝ u₂ (W (q.1 - (r δ).1)))) (𝓝[>] 0)
        (𝓝 ((inner ℝ u₁ q.1 + inner ℝ u₂ q.2) - (inner ℝ u₁ (0 : H) + inner ℝ u₂ (W (0 : H))))) := by
      refine tendsto_const_nhds.sub (Tendsto.add ?_ ?_)
      · exact tendsto_const_nhds.inner hc1
      · exact tendsto_const_nhds.inner ((W.continuous.tendsto 0).comp hc1)
    rw [map_zero, inner_zero_right, inner_zero_right, add_zero, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with δ hδ using (hI δ hδ).symm
  exact hne (weak_zero h.meas' mkd hc (fun p hp => (h.left p (hp.le.trans hU)).2) (fun δ hδ => (hfl δ hδ).2.mono fun v hv => hv.1) h.normk mg gn hlimI)

end HalfStrip.FreeTail.Strip
