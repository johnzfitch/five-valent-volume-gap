/-
The passage `δ → 0` in the plane, conclusion: a functional of the difference `k - k_δ` that converges as `δ → 0` converges to zero. For Section 3
of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripWeak

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {c : ℝ} {k h r : ℝ × ℝ → ℝ} {kd : ℝ → ℝ × ℝ → ℝ}

theorem weight_pos {p : ℝ × ℝ} (hp : p ∈ band c) : 0 < bra p.1 * wall c p.2 := mul_pos (bra_pos _) (wall_pos hp.2)

theorem sqrt_lt_top {x : ℝ≥0∞} (hx : x < ⊤) : x ^ (1 / 2 : ℝ) < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hx.ne

theorem enorm_eq (x : ℝ) : ‖x‖ₑ = ENNReal.ofReal |x| := Real.enorm_eq_ofReal_abs x

/-- The pairing is integrable in `(δ, U, v)` for `δ` in compact subsets of `(0, ∞)`. -/
theorem pair_integrable (hk : Measurable k) (hkd : Measurable (Function.uncurry kd)) (hc : 0 < c)
    (hm : ∀ δ > 0, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => kd δ (U, v)))
    (hn : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤) (hr : Measurable r)
    (hrn : ∫⁻ p in band c, ENNReal.ofReal (r p ^ 2 / (bra p.1 * wall c p.2)) < ⊤) {x : ℝ} (hx : 0 < x) :
    (∀ δ, x ≤ δ → Integrable (fun p => r p * (k p - kd δ p)) (volume.restrict (band c))) ∧
      Integrable (fun q : ℝ × (ℝ × ℝ) => r q.2 * (k q.2 - kd q.1 q.2)) ((volume.restrict (Ioc x 1)).prod (volume.restrict (band c))) := by
  obtain ⟨C, -, hC⟩ := kd_bound hk hkd hc hm hx
  have mkd : ∀ δ, Measurable (kd δ) := fun δ => hkd.comp measurable_prodMk_left
  set B := (∫⁻ p in band c, ENNReal.ofReal (r p ^ 2 / (bra p.1 * wall c p.2))) ^ (1 / 2 : ℝ) *
    (ENNReal.ofReal C * ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2))) ^ (1 / 2 : ℝ) with hB
  have hBt : B < ⊤ := ENNReal.mul_lt_top (sqrt_lt_top hrn) (sqrt_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn))
  have h1 : ∀ δ, x ≤ δ → ∫⁻ p in band c, ENNReal.ofReal |r p * (k p - kd δ p)| ≤ B := fun δ hδ => by
    have := mkd δ
    refine (band_cs (u := fun p => k p - kd δ p) hr (by fun_prop) (by fun_prop : Measurable fun p : ℝ × ℝ => bra p.1 * wall c p.2) fun p hp => weight_pos hp).trans ?_
    rw [hB]
    gcongr
    exact hC δ hδ
  constructor
  · intro δ hδ
    have := mkd δ
    refine ⟨by fun_prop, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]; simp only [enorm_eq]
    exact (h1 δ hδ).trans_lt hBt
  · have m1 : Measurable fun q : ℝ × (ℝ × ℝ) => kd q.1 q.2 := hkd
    have m2 : Measurable fun q : ℝ × (ℝ × ℝ) => r q.2 * (k q.2 - kd q.1 q.2) := by fun_prop
    refine ⟨m2.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]; simp only [enorm_eq]
    rw [lintegral_prod _ (by fun_prop)]
    refine (setLIntegral_mono' measurableSet_Ioc fun δ hδ => h1 δ hδ.1.le).trans_lt ?_
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hBt (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_lt_top)

/-- **The passage `δ → 0`.** -/
theorem weak_zero (hk : Measurable k) (hkd : Measurable (Function.uncurry kd)) (hc : 0 < c) (hk0 : ∀ p : ℝ × ℝ, p.1 < 1 → k p = 0)
    (hm : ∀ δ > 0, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => kd δ (U, v)))
    (hn : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤) (hh : Measurable h)
    (hhn : ∫⁻ p in band c, ENNReal.ofReal (h p ^ 2 / (bra p.1 * wall c p.2)) < ⊤) {A : ℝ}
    (hA : Tendsto (fun δ => ∫ p in band c, h p * (k p - kd δ p)) (𝓝[>] 0) (𝓝 A)) : A = 0 := by
  classical
  have mkd : ∀ δ, Measurable (kd δ) := fun δ => hkd.comp measurable_prodMk_left
  obtain ⟨C, hC⟩ := meanDiff_bound hk hkd hc hk0 hm
  set Nk := ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) with hNk
  set D := (ENNReal.ofReal C * Nk) ^ (1 / 2 : ℝ) with hD
  have hDt : D < ⊤ := sqrt_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hn)
  -- the part at large `U`
  set r : ℕ → ℝ × ℝ → ℝ := fun N p => if |p.1| ≤ N then 0 else h p with hrd
  have mr : ∀ N, Measurable (r N) := fun N => Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const hh
  have hrh : ∀ N p, r N p ^ 2 ≤ h p ^ 2 := fun N p => by
    simp only [hrd]; split_ifs
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _
    · exact le_rfl
  set T : ℕ → ℝ≥0∞ := fun N => ∫⁻ p in band c, ENNReal.ofReal (r N p ^ 2 / (bra p.1 * wall c p.2)) with hT
  have hTh : ∀ N, T N < ⊤ := fun N => (setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (hrh N p) (weight_pos hp).le)).trans_lt hhn
  have hTlim : Tendsto T atTop (𝓝 0) := by
    have h1 := tendsto_lintegral_of_dominated_convergence (μ := volume.restrict (band c))
      (F := fun N p => ENNReal.ofReal (r N p ^ 2 / (bra p.1 * wall c p.2))) (f := fun _ => 0)
      (fun p => ENNReal.ofReal (h p ^ 2 / (bra p.1 * wall c p.2))) (fun N => by have := mr N; fun_prop)
      (fun N => (ae_restrict_iff' (measurableSet_band c)).2 (.of_forall fun p hp => ENNReal.ofReal_le_ofReal
        (div_le_div_of_nonneg_right (hrh N p) (weight_pos hp).le))) hhn.ne (.of_forall fun p => ?_)
    · simpa using h1
    · refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|p.1|⌉₊).mono fun N hN => ?_)
      have : |p.1| ≤ N := (Nat.le_ceil _).trans (Nat.cast_le.2 hN)
      simp [hrd, this]
  have key : ∀ N, |A| ≤ (T N ^ (1 / 2 : ℝ) * D).toReal := fun N => by
    have mrN := mr N
    -- the part at bounded `U`
    have h1 : ∫⁻ p in band c, ENNReal.ofReal ((h p - r N p) ^ 2 / wall c p.2) < ⊤ := by
      refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := bra N)) hhn)
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_band c) fun p hp => ?_
      rw [← ENNReal.ofReal_mul (bra_pos _).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := wall_pos hp.2
      have h3 := bra_pos p.1
      have h4 := bra_pos (N : ℝ)
      by_cases h5 : |p.1| ≤ N
      · have h6 : bra p.1 ≤ bra N := Real.sqrt_le_sqrt (by rw [← sq_abs p.1]; gcongr)
        have e : r N p = 0 := by simp only [hrd, h5, ite_true]
        rw [e, sub_zero]
        calc h p ^ 2 / wall c p.2 = bra p.1 * (h p ^ 2 / (bra p.1 * wall c p.2)) := by field_simp
          _ ≤ _ := by gcongr
      · have e : r N p = h p := by simp only [hrd, h5, ite_false]
        rw [e, sub_self, zero_pow two_ne_zero, zero_div]; positivity
    have h2 : Tendsto (fun δ => ∫ p in band c, (h p - r N p) * (k p - kd δ p)) (𝓝[>] 0) (𝓝 0) := by
      rw [tendsto_zero_iff_enorm_tendsto_zero]
      have h3 : Tendsto (fun δ => (∫⁻ p in band c, ENNReal.ofReal ((h p - r N p) ^ 2 / wall c p.2)) ^ (1 / 2 : ℝ) *
          (∫⁻ p in band c, ENNReal.ofReal ((k p - kd δ p) ^ 2 * wall c p.2)) ^ (1 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have h4 := ENNReal.Tendsto.const_mul (a := (∫⁻ p in band c, ENNReal.ofReal ((h p - r N p) ^ 2 / wall c p.2)) ^ (1 / 2 : ℝ))
          ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp (tendsto_wall hk hkd hm hn)) (.inr (sqrt_lt_top h1).ne)
        simpa [Function.comp_def] using h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => zero_le) fun δ => ?_
      have := mkd δ
      refine (enorm_integral_le_lintegral_enorm _).trans ?_
      simp only [enorm_eq]
      exact band_cs (h := fun p => h p - r N p) (u := fun p => k p - kd δ p) (W := fun p => wall c p.2) (by fun_prop) (by fun_prop) (by fun_prop) fun p hp => wall_pos hp.2
    have h3 : Tendsto (fun δ => ∫ p in band c, r N p * (k p - kd δ p)) (𝓝[>] 0) (𝓝 A) := by
      have h4 := hA.sub h2
      rw [sub_zero] at h4
      refine h4.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with δ hδ
      have i1 := (pair_integrable hk hkd hc hm hn hh hhn hδ).1 δ le_rfl
      have i2 := (pair_integrable hk hkd hc hm hn mrN (hTh N) hδ).1 δ le_rfl
      have i3 : Integrable (fun p => (h p - r N p) * (k p - kd δ p)) (volume.restrict (band c)) :=
        (i1.sub i2).congr (.of_forall fun p => by simp only [Pi.sub_apply]; ring)
      rw [← integral_sub i1 i3]
      exact integral_congr_ae (.of_forall fun p => by simp only; ring)
    refine mean_limit (fun L hL => (pair_integrable hk hkd hc hm hn mrN (hTh N) (Real.exp_pos (-L))).2.integral_prod_left) h3 fun L hL => ?_
    have hx0 := Real.exp_pos (-L)
    have hL0 : 0 < L := by linarith
    have i1 := (pair_integrable hk hkd hc hm hn mrN (hTh N) hx0).2
    have i2 : Integrable (fun q : ℝ × (ℝ × ℝ) => (L * q.1)⁻¹ * (r N q.2 * (k q.2 - kd q.1 q.2)))
        ((volume.restrict (Ioc (Real.exp (-L)) 1)).prod (volume.restrict (band c))) := by
      refine i1.bdd_mul (c := (L * Real.exp (-L))⁻¹) (by fun_prop) ?_
      refine Measure.quasiMeasurePreserving_fst.ae (p := fun δ => ‖(L * δ)⁻¹‖ ≤ (L * Real.exp (-L))⁻¹) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with δ hδ
      have h5 := hx0.trans hδ.1
      have h6 := hδ.1.le
      rw [Real.norm_of_nonneg (by positivity)]; gcongr
    have e1 : ∫ δ in Ioc (Real.exp (-L)) 1, (L * δ)⁻¹ * ∫ p in band c, r N p * (k p - kd δ p) = ∫ p in band c, r N p * meanDiff k kd L p := by
      simp_rw [← integral_const_mul]
      rw [integral_integral_swap (f := fun δ p => (L * δ)⁻¹ * (r N p * (k p - kd δ p))) i2]
      refine integral_congr_ae (.of_forall fun p => ?_)
      simp only [meanDiff]
      rw [← integral_const_mul]
      exact integral_congr_ae (.of_forall fun δ => by simp only; ring)
    rw [e1, ← Real.norm_eq_abs, ← toReal_enorm]
    refine ENNReal.toReal_mono (ENNReal.mul_lt_top (sqrt_lt_top (hTh N)) hDt).ne ((enorm_integral_le_lintegral_enorm _).trans ?_)
    simp only [enorm_eq]
    refine (band_cs mrN (measurable_meanDiff hk hkd L) (by fun_prop : Measurable fun p : ℝ × ℝ => bra p.1 * wall c p.2) fun p hp => weight_pos hp).trans ?_
    rw [hD]
    gcongr
    exact hC L hL
  have h1 : Tendsto (fun N => (T N ^ (1 / 2 : ℝ) * D).toReal) atTop (𝓝 0) := by
    have h2 := ENNReal.Tendsto.mul_const (b := D) ((ENNReal.continuous_rpow_const (y := 1 / 2)).tendsto 0 |>.comp hTlim) (.inr hDt.ne)
    have h3 := (ENNReal.tendsto_toReal (by simp)).comp h2
    simpa [Function.comp_def] using h3
  exact abs_eq_zero.1 (le_antisymm (ge_of_tendsto' h1 key) (abs_nonneg _))

end HalfStrip.FreeTail.Strip
