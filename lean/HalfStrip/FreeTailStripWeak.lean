/-
The passage `δ → 0` in the plane: a bounded functional of the difference `k - k_δ` that converges as `δ → 0` converges to zero. For Section 3
of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripCes

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {c : ℝ} {k h : ℝ × ℝ → ℝ} {kd : ℝ → ℝ × ℝ → ℝ}

/-- The norms of the flattened forcing are bounded for `δ` in compact subsets of `(0, ∞)`. -/
theorem kd_bound (hk : Measurable k) (hkd : Measurable (Function.uncurry kd)) (hc : 0 < c)
    (hm : ∀ δ > 0, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => kd δ (U, v))) {x : ℝ} (hx : 0 < x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ, x ≤ δ → ∫⁻ p in band c, ENNReal.ofReal ((k p - kd δ p) ^ 2 * (bra p.1 * wall c p.2)) ≤
      ENNReal.ofReal C * ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) := by
  obtain ⟨C, hC⟩ := lipschitz_multiplier
  obtain ⟨M, hM⟩ := flat_lipschitz_unif c hx
  refine ⟨2 + 2 * max (C * M ^ 2) 0, by positivity, fun δ hδ => ?_⟩
  have hδ0 := hx.trans_le hδ
  have mkd : Measurable (kd δ) := hkd.comp measurable_prodMk_left
  have h1 : ∫⁻ p in band c, ENNReal.ofReal (kd δ p ^ 2 * (bra p.1 * wall c p.2)) ≤
      ENNReal.ofReal (max (C * M ^ 2) 0) * ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) := by
    refine norm_slices_le mkd hk ((hm δ hδ0).mono fun v hv => ?_)
    obtain ⟨h2, h3⟩ := hM δ hδ _ ⟨wall_nonneg c v, wall_le hc v⟩
    exact (hC _ M h2 h3 _ _ hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _)
  calc _ ≤ ∫⁻ p in band c, (ENNReal.ofReal 2 * ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) +
        ENNReal.ofReal 2 * ENNReal.ofReal (kd δ p ^ 2 * (bra p.1 * wall c p.2))) := by
        refine lintegral_mono fun p => ?_
        have h2 : 0 ≤ bra p.1 * wall c p.2 := mul_nonneg (bra_pos _).le (wall_nonneg _ _)
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_nonneg (sq_nonneg (k p + kd δ p)) h2]
    _ ≤ _ := by
        rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop),
          ENNReal.ofReal_add (by norm_num) (by positivity), add_mul, ENNReal.ofReal_mul (p := 2) (by norm_num), mul_assoc]
        gcongr

/-- The logarithmic mean of the differences. -/
noncomputable def meanDiff (k : ℝ × ℝ → ℝ) (kd : ℝ → ℝ × ℝ → ℝ) (L : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ δ in Ioc (Real.exp (-L)) 1, (L * δ)⁻¹ * (k p - kd δ p)

theorem measurable_meanDiff (hk : Measurable k) (hkd : Measurable (Function.uncurry kd)) (L : ℝ) : Measurable (meanDiff k kd L) := by
  have h1 : Measurable fun q : (ℝ × ℝ) × ℝ => kd q.2 q.1 := hkd.comp measurable_swap
  have h2 : Measurable fun q : (ℝ × ℝ) × ℝ => (L * q.2)⁻¹ * (k q.1 - kd q.2 q.1) := by fun_prop
  exact (StronglyMeasurable.integral_prod_right (f := fun p δ => (L * δ)⁻¹ * (k p - kd δ p)) h2.stronglyMeasurable).measurable

/-- The means are bounded, uniformly in `L`. -/
theorem meanDiff_bound (hk : Measurable k) (hkd : Measurable (Function.uncurry kd)) (hc : 0 < c) (hk0 : ∀ p : ℝ × ℝ, p.1 < 1 → k p = 0)
    (hm : ∀ δ > 0, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => kd δ (U, v))) :
    ∃ C : ℝ, ∀ L, 1 ≤ L → ∫⁻ p in band c, ENNReal.ofReal (meanDiff k kd L p ^ 2 * (bra p.1 * wall c p.2)) ≤
      ENNReal.ofReal C * ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) := by
  classical
  obtain ⟨C, hC⟩ := mean_bound c
  refine ⟨C, fun L hL => norm_slices_le (measurable_meanDiff hk hkd L) hk ?_⟩
  set a : ℝ → ℝ → ℝ → ℂ := fun δ v ξ => if 0 < δ then flat δ (wall c v) ξ else 0 with ha
  have h1 : Measurable fun p : ℝ × ℝ × ℝ => a p.1 p.2.1 p.2.2 := by
    have e1 : Measurable fun p : ℝ × ℝ × ℝ => (p.1, wall c p.2.1, p.2.2) := by fun_prop
    have e2 := measurable_flat.comp e1
    simp only [Function.comp_def] at e2
    exact Measurable.ite (measurableSet_lt measurable_const measurable_fst) e2 measurable_const
  have h2 : ∀ δ v ξ, ‖a δ v ξ‖ ≤ 1 := fun δ v ξ => by
    simp only [ha]; split_ifs with h
    · exact norm_flat_le h _ _
    · simp
  have hpos : ∀ᵐ δ ∂volume.restrict (Ioc (Real.exp (-L)) 1), 0 < δ := (ae_restrict_mem measurableSet_Ioc).mono fun δ hδ => (Real.exp_pos _).trans hδ.1
  have ea : ∀ δ, 0 < δ → ∀ v, a δ v = flat δ (wall c v) := fun δ hδ v => by ext ξ; simp [ha, hδ]
  have h3 := isMul_swap (μ := volume.restrict (Ioc (Real.exp (-L)) 1)) (ν := volume.restrict (Ioo (-c) c)) h1 h2 (K := fun v U => k (U, v))
    (Kd := fun δ v U => kd δ (U, v)) (by fun_prop) (hkd.comp (by fun_prop : Measurable fun p : ℝ × ℝ × ℝ => (p.1, (p.2.2, p.2.1))))
    (hpos.mono fun δ hδ => (hm δ hδ).mono fun v hv => by rw [ea δ hδ]; exact hv)
  filter_upwards [h3] with v hv
  refine hC _ ⟨wall_nonneg c v, wall_le hc v⟩ L hL (fun U => k (U, v)) _ (.of_forall fun U hU => hk0 _ hU) ?_
  refine mean_isMul (u := fun δ U => kd δ (U, v)) hL (by fun_prop) (hkd.comp (by fun_prop : Measurable fun p : ℝ × ℝ => (p.1, (p.2, v)))) ?_
  filter_upwards [hv, hpos] with δ h4 hδ
  rwa [ea δ hδ] at h4

/-- Without the weight `⟨U⟩` the differences converge to zero. -/
theorem tendsto_wall (hk : Measurable k) (hkd : Measurable (Function.uncurry kd))
    (hm : ∀ δ > 0, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IsMul (flat δ (wall c v)) (fun U => k (U, v)) (fun U => kd δ (U, v)))
    (hn : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤) :
    Tendsto (fun δ => ∫⁻ p in band c, ENNReal.ofReal ((k p - kd δ p) ^ 2 * wall c p.2)) (𝓝[>] 0) (𝓝 0) := by
  have mkd : ∀ δ, Measurable (kd δ) := fun δ => hkd.comp measurable_prodMk_left
  have e1 : ∀ δ, ∫⁻ p in band c, ENNReal.ofReal ((k p - kd δ p) ^ 2 * wall c p.2) =
      ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (wall c v) * ∫⁻ U, ENNReal.ofReal ((k (U, v) - kd δ (U, v)) ^ 2) := fun δ => by
    have := mkd δ
    rw [lintegral_band_slices (by fun_prop)]
    refine lintegral_congr fun v => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun U => ?_
    rw [← ENNReal.ofReal_mul (wall_nonneg _ _), mul_comm]
  have hfin : ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (wall c v) * (4 * ∫⁻ U, ENNReal.ofReal (k (U, v) ^ 2)) ≠ ⊤ := by
    refine ne_of_lt (lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (by simp : (4 : ℝ≥0∞) < ⊤) hn))
    rw [norm_slices hk, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun v => ?_
    rw [mul_left_comm]
    gcongr with U
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_bra U)
  refine tendsto_of_seq_tendsto fun d hd => ?_
  have hd1 : Tendsto d atTop (𝓝 0) := hd.mono_right nhdsWithin_le_nhds
  have hd2 : ∀ᶠ n in atTop, 0 < d n := hd.eventually self_mem_nhdsWithin
  set d' : ℕ → ℝ := fun n => if 0 < d n then d n else 1 with hd'
  have hdd : d' =ᶠ[atTop] d := hd2.mono fun n hn => by simp [hd', hn]
  have hpos : ∀ n, 0 < d' n := fun n => by
    simp only [hd']; split_ifs with h
    · exact h
    · norm_num
  have hlim : Tendsto d' atTop (𝓝 0) := hd1.congr' hdd.symm
  refine Tendsto.congr' (hdd.mono fun n hn => by simp only [hn, Function.comp_apply]) (f₁ := fun n => ∫⁻ p in band c, ENNReal.ofReal ((k p - kd (d' n) p) ^ 2 * wall c p.2)) ?_
  simp_rw [e1]
  have hae : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∀ n, IsMul (flat (d' n) (wall c v)) (fun U => k (U, v)) (fun U => kd (d' n) (U, v)) :=
    ae_all_iff.2 fun n => hm _ (hpos n)
  have h3 := tendsto_lintegral_of_dominated_convergence' (μ := volume.restrict (Ioo (-c) c))
    (F := fun n v => ENNReal.ofReal (wall c v) * ∫⁻ U, ENNReal.ofReal ((k (U, v) - kd (d' n) (U, v)) ^ 2)) (f := fun _ => 0)
    (fun v => ENNReal.ofReal (wall c v) * (4 * ∫⁻ U, ENNReal.ofReal (k (U, v) ^ 2))) (fun n => ?_) (fun n => ?_) hfin ?_
  · simpa using h3
  · have := mkd (d' n)
    refine Measurable.aemeasurable (Measurable.mul (by fun_prop) ?_)
    exact Measurable.lintegral_prod_left' (f := fun p : ℝ × ℝ => ENNReal.ofReal ((k p - kd (d' n) p) ^ 2)) (by fun_prop)
  · filter_upwards [hae] with v hv
    exact mul_le_mul_right (flat_diff_le (hpos n) (hv n)) _
  · filter_upwards [hae] with v hv
    have := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (wall c v)) (flat_tendsto (wall_nonneg c v) hpos hlim hv) (.inr ENNReal.ofReal_ne_top)
    simpa using this

end HalfStrip.FreeTail.Strip
