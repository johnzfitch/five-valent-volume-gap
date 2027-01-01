/-
Compactness of the finite operators in the half-strip, part 13: the double primitive of a function that is integrable on bounded strips.
-/
import HalfStrip.CompactRect

namespace HalfStrip

open MeasureTheory Set Filter Topology

/-- The half-open rectangle at the origin. -/
def qd (s t : ℝ) : Set (ℝ × ℝ) := Ioc 0 s ×ˢ Ioc 0 t

lemma meas_qd (s t : ℝ) : MeasurableSet (qd s t) := measurableSet_Ioc.prod measurableSet_Ioc

lemma qd_ae (s t : ℝ) : qd s t =ᵐ[volume] rect s t :=
  Measure.set_prod_ae_eq Ioo_ae_eq_Ioc.symm Ioo_ae_eq_Ioc.symm

lemma qd_sub {s s' t t' : ℝ} (hs : s ≤ s') (ht : t ≤ t') : qd s t ⊆ qd s' t' :=
  prod_mono (Ioc_subset_Ioc_right hs) (Ioc_subset_Ioc_right ht)

lemma qd_left {s : ℝ} (hs : s ≤ 0) (t : ℝ) : qd s t = ∅ := by rw [qd, Ioc_eq_empty (not_lt.2 hs), empty_prod]
lemma qd_right (s : ℝ) {t : ℝ} (ht : t ≤ 0) : qd s t = ∅ := by rw [qd, Ioc_eq_empty (not_lt.2 ht), prod_empty]

/-- Half of the double primitive. -/
noncomputable def prim (K : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 / 2 * ∫ q in qd p.1 p.2, K q

/-- The double primitive is continuous on the closed strip. -/
theorem prim_cont {K : ℝ × ℝ → ℝ} (hK : ∀ s, 0 < s → IntegrableOn K (qd s Real.pi)) : ContinuousOn (prim K) closedStrip := by
  intro p₀ hp₀
  have hT : 0 < p₀.1 + 1 := by have : 0 ≤ p₀.1 := hp₀.1; linarith
  refine Tendsto.const_mul _ ?_
  have hi := (integrable_indicator_iff (meas_qd _ _)).2 (hK _ hT)
  have hnear : ∀ᶠ p : ℝ × ℝ in 𝓝[closedStrip] p₀, p.1 < p₀.1 + 1 ∧ p.2 ≤ Real.pi := by
    refine Filter.Eventually.and ?_ (eventually_mem_nhdsWithin.mono fun p hp => hp.2.2)
    exact mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_fst).mem_nhds (by simp : p₀ ∈ Prod.fst ⁻¹' Iio (p₀.1 + 1)))
  simp_rw [← integral_indicator (meas_qd _ _)]
  refine tendsto_integral_filter_of_dominated_convergence (fun q => ‖(qd (p₀.1 + 1) Real.pi).indicator K q‖) ?_ ?_ hi.norm ?_
  · filter_upwards [hnear] with p hp
    exact ((integrable_indicator_iff (meas_qd _ _)).2 ((hK _ hT).mono_set (qd_sub hp.1.le hp.2))).aestronglyMeasurable
  · filter_upwards [hnear] with p hp
    exact Eventually.of_forall fun q => norm_indicator_le_of_subset (qd_sub hp.1.le hp.2) _ _
  · have h1 : ∀ᵐ q : ℝ × ℝ ∂volume, q.1 ≠ p₀.1 ∧ q.2 ≠ p₀.2 :=
      (Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ne volume p₀.1)).and
        (Measure.quasiMeasurePreserving_snd.ae (Measure.ae_ne volume p₀.2))
    filter_upwards [h1] with q ⟨h1, h2⟩
    have near : ∀ {a b : ℝ} {f : ℝ × ℝ → ℝ}, Continuous f → f p₀ = b → a ≠ b → ∀ᶠ p in 𝓝[closedStrip] p₀, (a ≤ f p ↔ a ≤ b) := by
      intro a b f hf hb hab
      have hf' : Tendsto f (𝓝[closedStrip] p₀) (𝓝 b) := hb ▸ hf.continuousAt.continuousWithinAt
      rcases lt_or_gt_of_ne hab with h | h
      · filter_upwards [hf'.eventually_const_lt h] with p hp
        exact ⟨fun _ => h.le, fun _ => hp.le⟩
      · filter_upwards [hf'.eventually_lt_const h] with p hp
        exact ⟨fun h' => absurd h' (not_le.2 hp), fun h' => absurd h' (not_le.2 h)⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [near continuous_fst rfl h1, near continuous_snd rfl h2] with p e1 e2
    have e : q ∈ qd p.1 p.2 ↔ q ∈ qd p₀.1 p₀.2 := by simp only [qd, mem_prod, mem_Ioc, e1, e2]
    by_cases h : q ∈ qd p₀.1 p₀.2
    · rw [indicator_of_mem h, indicator_of_mem (e.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (e.1 h')]

/-- The power at a corner. -/
lemma corner_pow {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1) : ((Real.cosh s - 1) / 2) ^ ((1 : ℝ) / 8) ≤ s ^ ((1 : ℝ) / 4) := by
  have a1 := Real.cosh_le_exp_half_sq s
  have a2 := Real.exp_bound_div_one_sub_of_interval (show 0 ≤ s ^ 2 / 2 by positivity) (show s ^ 2 / 2 < 1 by nlinarith)
  have a3 : 1 / (1 - s ^ 2 / 2) ≤ 1 + s ^ 2 := by
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1 - s ^ 2 by nlinarith)]
  have a4 : (Real.cosh s - 1) / 2 ≤ s ^ 2 := by nlinarith [sq_nonneg s]
  have a5 : 0 ≤ (Real.cosh s - 1) / 2 := by have := Real.one_le_cosh s; linarith
  calc _ ≤ (s ^ 2) ^ ((1 : ℝ) / 8) := Real.rpow_le_rpow a5 a4 (by norm_num)
    _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]; norm_num

/-- A bound by a power of `s` gives the bound at both corners. -/
lemma corner_of_row {F : ℝ × ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ p ∈ closedStrip, p.1 ≤ 1 → |F p| ≤ C * p.1 ^ ((1 : ℝ) / 4)) {t₀ : ℝ}
    {p : ℝ × ℝ} (hp : p ∈ closedStrip) (hd : dist p (0, t₀) ≤ 1) : |F p| ≤ C * dist p (0, t₀) ^ ((1 : ℝ) / 4) := by
  have h0 : 0 ≤ p.1 := hp.1
  have h1 : p.1 ≤ dist p (0, t₀) := by
    rw [Prod.dist_eq]
    refine le_trans ?_ (le_max_left _ _)
    rw [Real.dist_eq, sub_zero]; exact le_abs_self _
  exact (h p hp (h1.trans hd)).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h0 h1 (by norm_num)) hC)

end HalfStrip
