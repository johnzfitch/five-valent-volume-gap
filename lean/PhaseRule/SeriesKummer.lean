/-
The quotients of Pochhammer symbols that occur in the Kummer series at infinity, and the growth of the series.
-/
import PhaseRule.SeriesCoeff
import PhaseRule.SeriesPoisson

namespace PhaseRule.Series

open Complex Filter Topology

/-- `(A)_n / (C)_n (n + 1)^{C - A}`. -/
noncomputable def ratio (A C : ℂ) (n : ℕ) : ℂ :=
  (ascPochhammer ℂ n).eval A / (ascPochhammer ℂ n).eval C * ((n + 1 : ℝ) : ℂ) ^ (C - A)

lemma tendsto_shift_cpow (s : ℂ) : Tendsto (fun n : ℕ => (((n + 2 : ℝ) / n : ℝ) : ℂ) ^ s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => (n + 2 : ℝ) / n) atTop (𝓝 1) := by
    have h2 : Tendsto (fun n : ℕ => 1 + 2 * (n : ℝ)⁻¹) atTop (𝓝 1) := by
      simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2 |>.const_add 1
    refine h2.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    field_simp
  have h3 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ s) 1 := by
    refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
    simp
  have h4 := h3.tendsto.comp h1
  rwa [ofReal_one, one_cpow] at h4

lemma tendsto_ratio {A C : ℂ} (hC : ∀ n : ℕ, C ≠ -n) : Tendsto (ratio A C) atTop (𝓝 (Gamma C / Gamma A)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := ((tendsto_scaled A).div (tendsto_scaled C) (inv_ne_zero (Gamma_ne_zero hC))).mul (tendsto_shift_cpow (C - A))
  rw [show (Gamma A)⁻¹ / (Gamma C)⁻¹ * 1 = Gamma C / Gamma A by rw [mul_one, div_inv_eq_mul, mul_comm, div_eq_mul_inv]] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : ∀ s : ℂ, (n : ℂ) ^ s ≠ 0 := fun s => by simp [cpow_eq_zero_iff, hn]
  have h2 : (((n + 1 : ℕ) + 1 : ℝ) : ℂ) ^ (C - A) = (((n + 2 : ℝ) / n : ℝ) : ℂ) ^ (C - A) * (n : ℂ) ^ (C - A) := by
    have h3 := mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ (n + 2 : ℝ) / n) n.cast_nonneg (C - A)
    rw [ofReal_natCast] at h3
    rw [← h3, ← ofReal_natCast, ← ofReal_mul, div_mul_cancel₀ _ hnr]
    push_cast
    ring_nf
  have h4 : (n : ℂ) ^ (C - A) = (n : ℂ) ^ C / (n : ℂ) ^ A := cpow_sub _ _ hn'
  have := hc A
  have := hc C
  simp only [Pi.div_apply]
  rw [ratio, h2, h4, eval_eq_scaled _ hn, eval_eq_scaled _ hn, mul_div_mul_comm, mul_div_mul_right _ _ hf]
  field_simp

lemma rpow_sq_le {x σ : ℝ} (hx : 0 < x) {k : ℕ} (hk : 2 * |σ| ≤ k) : (x ^ σ) ^ 2 ≤ 1 + x ^ k + (x⁻¹) ^ k := by
  rw [← Real.rpow_natCast (x ^ σ) 2, ← Real.rpow_mul hx.le]
  have h1 : 0 < x ^ k := by positivity
  have h2 : 0 < (x⁻¹) ^ k := by positivity
  have h3 := le_abs_self σ
  have h4 := neg_abs_le σ
  rcases le_total 1 x with h | h
  · have := Real.rpow_le_rpow_of_exponent_le h (show σ * (2 : ℕ) ≤ (k : ℝ) by push_cast; linarith)
    rw [Real.rpow_natCast] at this
    exact this.trans (by linarith)
  · have := Real.rpow_le_rpow_of_exponent_ge hx h (show -(k : ℝ) ≤ σ * (2 : ℕ) by push_cast; linarith)
    rw [Real.rpow_neg hx.le, Real.rpow_natCast, ← inv_pow] at this
    exact this.trans (by linarith)

/-- The deviation of the scaled coefficient from its limit. -/
noncomputable def dev (A C : ℂ) (v : ℝ) (n : ℕ) : ℂ := ratio A C n * (((n + 1 : ℝ) / v : ℝ) : ℂ) ^ (A - C) - Gamma C / Gamma A

lemma dev_bound {A C : ℂ} (hC : ∀ n : ℕ, C ≠ -n) : ∃ M ≥ 0, ∃ k : ℕ, 1 ≤ k ∧ ∀ v ≥ (1 : ℝ), ∀ n, ‖dev A C v n‖ ^ 2 ≤ M * dom k v n := by
  obtain ⟨Q, hQ⟩ := (tendsto_ratio (A := A) hC).norm.bddAbove_range
  obtain ⟨k, hk⟩ := exists_nat_ge (2 * |(A - C).re|)
  refine ⟨2 * Q ^ 2 + 2 * ‖Gamma C / Gamma A‖ ^ 2, by positivity, k + 1, by omega, fun v hv n => ?_⟩
  have hx : 0 < (n + 1 : ℝ) / v := by positivity
  have h1 : ‖ratio A C n‖ ≤ Q := hQ ⟨n, rfl⟩
  have h2 := rpow_sq_le hx (hk.trans (by push_cast; linarith : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ)))
  have h3 : 1 ≤ dom (k + 1) v n := by
    have : 0 ≤ ((n + 1) / v) ^ (k + 1) + (v / (n + 1)) ^ (k + 1) := by positivity
    unfold dom
    linarith
  rw [inv_div] at h2
  change _ ≤ dom (k + 1) v n at h2
  have h4 : ‖dev A C v n‖ ≤ Q * ((n + 1 : ℝ) / v) ^ (A - C).re + ‖Gamma C / Gamma A‖ := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx]
    gcongr
  calc ‖dev A C v n‖ ^ 2 ≤ (Q * ((n + 1 : ℝ) / v) ^ (A - C).re + ‖Gamma C / Gamma A‖) ^ 2 := by gcongr
    _ ≤ 2 * (Q * ((n + 1 : ℝ) / v) ^ (A - C).re) ^ 2 + 2 * ‖Gamma C / Gamma A‖ ^ 2 := by
      nlinarith [sq_nonneg (Q * ((n + 1 : ℝ) / v) ^ (A - C).re - ‖Gamma C / Gamma A‖)]
    _ = 2 * Q ^ 2 * (((n + 1 : ℝ) / v) ^ (A - C).re) ^ 2 + 2 * ‖Gamma C / Gamma A‖ ^ 2 * 1 := by ring
    _ ≤ 2 * Q ^ 2 * dom (k + 1) v n + 2 * ‖Gamma C / Gamma A‖ ^ 2 * dom (k + 1) v n := by gcongr
    _ = _ := by ring

lemma dev_local {A C : ℂ} (hC : ∀ n : ℕ, C ≠ -n) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η > 0, ∀ᶠ v : ℝ in atTop, ∀ n : ℕ, |n - v| ≤ η * v → ‖dev A C v n‖ ≤ δ := by
  have hc : ContinuousAt (fun q : ℂ × ℝ => q.1 * (q.2 : ℂ) ^ (A - C)) (Gamma C / Gamma A, 1) := by
    refine continuousAt_fst.mul (ContinuousAt.cpow (by fun_prop) continuousAt_const ?_)
    simp
  obtain ⟨ρ, hρ, h1⟩ := Metric.continuousAt_iff.1 hc δ hδ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (tendsto_ratio (A := A) hC) ρ hρ
  refine ⟨min (ρ / 2) (1 / 2), by positivity, ?_⟩
  filter_upwards [eventually_gt_atTop 0, eventually_gt_atTop (2 / ρ), eventually_ge_atTop (2 * N : ℝ)] with v hv hv1 hv2 n hn
  have h2 : (n : ℝ) ≥ N := by
    have := mul_le_mul_of_nonneg_right (min_le_right (ρ / 2) (1 / 2)) hv.le
    linarith [(abs_le.1 hn).1]
  have h3 : |(n + 1 : ℝ) / v - 1| < ρ := by
    have h4 : (n + 1 : ℝ) / v - 1 = (n + 1 - v) / v := by field_simp
    have h5 := mul_le_mul_of_nonneg_right (min_le_left (ρ / 2) (1 / 2)) hv.le
    rw [div_lt_iff₀ hρ] at hv1
    rw [h4, abs_div, abs_of_pos hv, div_lt_iff₀ hv]
    calc |(n + 1 - v : ℝ)| = |(n - v) + 1| := by ring_nf
      _ ≤ |(n - v : ℝ)| + |1| := abs_add_le _ _
      _ < ρ * v := by rw [abs_one]; linarith
  have h6 := h1 (x := (ratio A C n, (n + 1 : ℝ) / v)) (by
    rw [Prod.dist_eq]
    exact max_lt (hN n (by exact_mod_cast h2)) h3)
  rw [dist_eq_norm] at h6
  simpa [dev] using h6.le

lemma dev_term {A C : ℂ} {v : ℝ} (hv : 0 < v) (n : ℕ) : (poi v n : ℂ) * dev A C v n + poi v n * (Gamma C / Gamma A) =
    ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (C - A) * ((ascPochhammer ℂ n).eval A / ((ascPochhammer ℂ n).eval C * n.factorial) * (v : ℂ) ^ n) := by
  have hx : 0 < (n + 1 : ℝ) / v := by positivity
  have hx' : (((n + 1 : ℝ) / v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have h1 : ((n + 1 : ℝ) : ℂ) ^ (C - A) = (((n + 1 : ℝ) / v : ℝ) : ℂ) ^ (C - A) * (v : ℂ) ^ (C - A) := by
    rw [← mul_cpow_ofReal_nonneg hx.le hv.le, ← ofReal_mul, div_mul_cancel₀ _ hv.ne']
  have h2 : (((n + 1 : ℝ) / v : ℝ) : ℂ) ^ (C - A) * (((n + 1 : ℝ) / v : ℝ) : ℂ) ^ (A - C) = 1 := by
    rw [← cpow_add _ _ hx']; simp
  rw [← mul_add, dev, sub_add_cancel, ratio, h1]
  calc _ = (poi v n : ℂ) * ((ascPochhammer ℂ n).eval A / (ascPochhammer ℂ n).eval C) * (v : ℂ) ^ (C - A) *
        ((((n + 1 : ℝ) / v : ℝ) : ℂ) ^ (C - A) * (((n + 1 : ℝ) / v : ℝ) : ℂ) ^ (A - C)) := by ring
    _ = _ := by
      rw [h2, poi, div_mul_eq_div_div]
      push_cast
      ring

/-- The growth of the Kummer series, with the coefficients written out. -/
theorem kummer_tendsto {A C : ℂ} (hC : ∀ n : ℕ, C ≠ -n) :
    Tendsto (fun v : ℝ => ((Real.exp (-v) : ℝ) : ℂ) * (v : ℂ) ^ (C - A) *
      ∑' n : ℕ, (ascPochhammer ℂ n).eval A / ((ascPochhammer ℂ n).eval C * n.factorial) * (v : ℂ) ^ n) atTop (𝓝 (Gamma C / Gamma A)) := by
  obtain ⟨M, hM, k, hk, hbd⟩ := dev_bound (A := A) hC
  obtain ⟨hs, hlim⟩ := tendsto_poi_average hk hM ((eventually_ge_atTop 1).mono hbd) fun δ hδ => dev_local hC hδ
  refine ((hlim.add_const (Gamma C / Gamma A)).congr' ?_).trans_eq (by rw [zero_add])
  filter_upwards [hs, eventually_gt_atTop 0] with v h1 hv
  have h2 : HasSum (fun n => (poi v n : ℂ) * (Gamma C / Gamma A)) (Gamma C / Gamma A) := by
    simpa using (Complex.hasSum_ofReal.2 (hasSum_poi v)).mul_right (Gamma C / Gamma A)
  rw [← tsum_mul_left, ← (h1.hasSum.add h2).tsum_eq]
  exact tsum_congr fun n => dev_term hv n

end PhaseRule.Series
