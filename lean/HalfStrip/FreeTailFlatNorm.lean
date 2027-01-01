/-
The norms of the flattened pair, and a convergence criterion: if `u_δ → f` at almost every point and the norms do not exceed the norm of `f`, then
`u_δ → f` in the norm.
-/
import HalfStrip.FreeTailFlatTail
import HalfStrip.FreeTailFlatDual

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval ENNReal

/-- Convergence of the functions and a bound for the norms give convergence in `L²` with a weight. -/
theorem tendsto_of_norm_le {α : Type*} [MeasurableSpace α] {μ : Measure α} {f r : α → ℝ} {u : ℝ → α → ℝ} (hf : Measurable f) (hr : Measurable r)
    (hu : ∀ δ, Measurable (u δ)) (r0 : ∀ x, 0 ≤ r x) (hfin : ∫⁻ x, ENNReal.ofReal (f x ^ 2 * r x) ∂μ < ⊤)
    (hle : ∀ δ > 0, ∫⁻ x, ENNReal.ofReal (u δ x ^ 2 * r x) ∂μ ≤ ∫⁻ x, ENNReal.ofReal (f x ^ 2 * r x) ∂μ)
    (hl : ∀ᵐ x ∂μ, Tendsto (fun δ => u δ x) (𝓝 0) (𝓝 (f x))) :
    Tendsto (fun δ => ∫⁻ x, ENNReal.ofReal ((u δ x - f x) ^ 2 * r x) ∂μ) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_seq_tendsto fun d hd => ?_
  have hd0 : ∀ᶠ n in atTop, 0 < d n := hd.eventually self_mem_nhdsWithin
  have hd1 : Tendsto d atTop (𝓝 0) := hd.mono_right nhdsWithin_le_nhds
  set A := ∫⁻ x, ENNReal.ofReal (f x ^ 2 * r x) ∂μ
  have hsum : ∀ᶠ n in atTop, ∫⁻ x, ENNReal.ofReal ((u (d n) x - f x) ^ 2 * r x) ∂μ + ∫⁻ x, ENNReal.ofReal ((u (d n) x + f x) ^ 2 * r x) ∂μ ≤ 4 * A := by
    filter_upwards [hd0] with n hn
    have hun := hu (d n)
    rw [← lintegral_add_left (by fun_prop)]
    have e : ∀ x, ENNReal.ofReal ((u (d n) x - f x) ^ 2 * r x) + ENNReal.ofReal ((u (d n) x + f x) ^ 2 * r x) =
        2 * ENNReal.ofReal (u (d n) x ^ 2 * r x) + 2 * ENNReal.ofReal (f x ^ 2 * r x) := by
      intro x
      have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
      have p1 := mul_nonneg (sq_nonneg (u (d n) x)) (r0 x)
      have p2 := mul_nonneg (sq_nonneg (f x)) (r0 x)
      rw [h2, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_mul zero_le_two, ← ENNReal.ofReal_add (mul_nonneg (sq_nonneg _) (r0 x)) (mul_nonneg (sq_nonneg _) (r0 x)),
        ← ENNReal.ofReal_add (by linarith) (by linarith)]
      congr 1
      ring
    simp_rw [e]
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
    calc _ ≤ 2 * A + 2 * A := by gcongr; exact hle _ hn
      _ = 4 * A := by rw [← add_mul]; norm_num
  have hfat : 4 * A ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal ((u (d n) x + f x) ^ 2 * r x) ∂μ) atTop := by
    refine le_trans (le_of_eq ?_) (lintegral_liminf_le fun n => by have := hu (d n); fun_prop)
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, ← lintegral_const_mul _ (by fun_prop)]
    refine lintegral_congr_ae ?_
    filter_upwards [hl] with x hx
    rw [← ENNReal.ofReal_mul (by norm_num)]
    have h1 : Tendsto (fun n => ENNReal.ofReal ((u (d n) x + f x) ^ 2 * r x)) atTop (𝓝 (ENNReal.ofReal ((f x + f x) ^ 2 * r x))) :=
      ENNReal.tendsto_ofReal ((((hx.comp hd1).add_const _).pow 2).mul_const _)
    rw [h1.liminf_eq]
    congr 1
    ring
  have hAfin : 4 * A ≠ ⊤ := ENNReal.mul_ne_top (by simp) hfin.ne
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne (4 * A) 0 with h0 | h0
  · filter_upwards [hsum] with n hn
    rw [h0] at hn
    exact (le_self_add.trans hn).trans (zero_le)
  · have hlt : 4 * A - ε < 4 * A := ENNReal.sub_lt_self hAfin h0 hε.ne'
    filter_upwards [hsum, eventually_lt_of_lt_liminf (hlt.trans_le hfat)] with n hn h2
    by_contra hc
    have h3 := ENNReal.add_lt_add (not_le.1 hc) h2
    exact absurd (h3.trans_le hn) (not_lt.2 le_add_tsub)

variable {a c lam δ : ℝ} {f k : ℝ × ℝ → ℝ}

theorem lintegral_band {F : ℝ × ℝ → ℝ≥0∞} (hF : Measurable F) (c : ℝ) : ∫⁻ p in band c, F p = ∫⁻ v in Ioo (-c) c, ∫⁻ U, F (U, v) := by
  rw [band, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  exact lintegral_prod_symm' _ hF

theorem measurable_wall (c : ℝ) : Measurable (wall c) := (continuous_wall c).measurable

theorem wall_pos {v : ℝ} (hv : v ∈ Ioo (-c) c) : 0 < wall c v := Real.sqrt_pos.2 (by nlinarith [hv.1, hv.2])

theorem split_f (x U v : ℝ) : ENNReal.ofReal (x ^ 2 / (bra U * wall c v)) = ENNReal.ofReal (x ^ 2 / bra U) * ENNReal.ofReal (1 / wall c v) := by
  rw [← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (bra_pos U).le)]
  congr 1
  rw [div_mul_div_comm, mul_one]

theorem split_k (x U v : ℝ) : ENNReal.ofReal (x ^ 2 * (bra U * wall c v)) = ENNReal.ofReal (bra U * x ^ 2) * ENNReal.ofReal (wall c v) := by
  rw [← ENNReal.ofReal_mul (mul_nonneg (bra_pos U).le (sq_nonneg _))]
  congr 1
  ring

theorem slices_f (hf : Measurable f) (h : ∫⁻ p in band c, ENNReal.ofReal (f p ^ 2 / (bra p.1 * wall c p.2)) < ⊤) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫⁻ U, ENNReal.ofReal (f (U, v) ^ 2 / bra U) < ⊤ := by
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f p ^ 2 / (bra p.1 * wall c p.2)) := by fun_prop
  rw [lintegral_band hF] at h
  filter_upwards [ae_lt_top hF.lintegral_prod_left' h.ne, ae_restrict_mem measurableSet_Ioo] with v h1 hv
  simp only [split_f] at h1
  rw [lintegral_mul_const _ (by fun_prop)] at h1
  exact ENNReal.lt_top_of_mul_ne_top_left h1.ne (by simpa using wall_pos hv)

theorem slices_k (hk : Measurable k) (h : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫⁻ U, ENNReal.ofReal (bra U * k (U, v) ^ 2) < ⊤ := by
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) := by fun_prop
  rw [lintegral_band hF] at h
  filter_upwards [ae_lt_top hF.lintegral_prod_left' h.ne, ae_restrict_mem measurableSet_Ioo] with v h1 hv
  simp only [split_k] at h1
  rw [lintegral_mul_const _ (by fun_prop)] at h1
  exact ENNReal.lt_top_of_mul_ne_top_left h1.ne (by simpa using wall_pos hv)

theorem memLp_slice {g : ℝ → ℝ} (hg : Measurable g) (h : ∫⁻ U, ENNReal.ofReal (bra U * g U ^ 2) < ⊤) : MemLp g 2 := by
  rw [memLp_two_iff_integrable_sq hg.aestronglyMeasurable]
  refine integrable_of_lintegral (hg.pow_const 2).aestronglyMeasurable (fun U => sq_nonneg _) (lt_of_le_of_lt (lintegral_mono fun U => ?_) h)
  exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (sq_nonneg _) (one_le_bra U))

/-- `k` is integrable on boxes. -/
theorem integrableOn_k (hc : 0 < c) (hk : Measurable k) (h : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤) (B : ℝ) :
    IntegrableOn k (box a B c c) := by
  have hw := measurable_wall c
  have hb := continuous_bra.measurable
  have hsub : box a B c c ⊆ band c := prod_mono_left (subset_univ _)
  have h1 : IntegrableOn (fun p => k p ^ 2 * (bra p.1 * wall c p.2)) (box a B c c) := by
    have : IntegrableOn (fun p => k p ^ 2 * (bra p.1 * wall c p.2)) (band c) :=
      integrable_of_lintegral (by fun_prop : Measurable _).aestronglyMeasurable
        (fun p => mul_nonneg (sq_nonneg _) (mul_nonneg (bra_pos _).le (Real.sqrt_nonneg _))) h
    exact this.mono_set hsub
  have h2 : IntegrableOn (fun v => 1 / wall c v) (Ioo (-c) c) := by
    have h3 : IntegrableOn (fun v => 1 / wall c v) (Ioc (-c) c) := by
      refine intervalIntegral.integrableOn_deriv_of_nonneg (g := fun v => Real.arcsin (v / c)) (by fun_prop) (fun v hv => ?_)
        fun v _ => div_nonneg zero_le_one (Real.sqrt_nonneg _)
      have e1 : v / c ≠ -1 := by
        intro h; rw [div_eq_iff hc.ne'] at h; linarith [hv.1]
      have e2 : v / c ≠ 1 := by
        intro h; rw [div_eq_iff hc.ne'] at h; linarith [hv.2]
      refine ((Real.hasDerivAt_arcsin e1 e2).comp v ((hasDerivAt_id v).div_const c)).congr_deriv ?_
      have e3 : wall c v = c * √(1 - (v / c) ^ 2) := by
        rw [wall, show c ^ 2 - v ^ 2 = c ^ 2 * (1 - (v / c) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
      rw [e3]
      field_simp
    exact h3.mono_set Ioo_subset_Ioc_self
  have h4 : IntegrableOn (fun p : ℝ × ℝ => 1 / wall c p.2) (box a B c c) := by
    rw [IntegrableOn, restrict_box]
    exact Integrable.comp_snd h2 _
  refine Integrable.mono' (h1.add h4) hk.aestronglyMeasurable ((ae_restrict_iff' (measurableSet_box _ _ _ _)).2 (Eventually.of_forall fun p hp => ?_))
  have w0 := wall_pos hp.2
  have b1 := one_le_bra p.1
  rw [Pi.add_apply, Real.norm_eq_abs]
  have e1 : k p ^ 2 * wall c p.2 ≤ k p ^ 2 * (bra p.1 * wall c p.2) := by
    refine mul_le_mul_of_nonneg_left (le_mul_of_one_le_left w0.le b1) (sq_nonneg _)
  have e2 : k p ^ 2 * wall c p.2 + 1 / wall c p.2 - |k p| = ((2 * wall c p.2 * |k p| - 1) ^ 2 + 3) / (4 * wall c p.2) := by
    field_simp
    rw [← sq_abs (k p)]
    ring
  have e3 : 0 ≤ ((2 * wall c p.2 * |k p| - 1) ^ 2 + 3) / (4 * wall c p.2) := by positivity
  linarith

end HalfStrip.FreeTail.Flat
