/-
The left end, part 33: a combination of the functions of part 32, read as a function of `s` with `z = e^{-s}`, is on `(Y, Y + 1)` at least a constant times
`e^{-DY}` in the norm of `L²`, uniformly.
-/
import PrescribedMean.LeftGerm
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Normed.Module.FiniteDimension

namespace PrescribedMean.LeftTail

open MeasureTheory Filter Topology Set LeftGerm

variable {n D : ℕ} {G : Fin n → ℝ → ℝ}

/-- The exponential sum. -/
noncomputable def es (c : Fin D → ℝ) (s : ℝ) : ℝ := ∑ i, c i * Real.exp (-s) ^ (i + 1 : ℕ)

theorem es_cont : Continuous fun p : (Fin D → ℝ) × ℝ => es p.1 p.2 := by unfold es; fun_prop

theorem es_cont' (c : Fin D → ℝ) : Continuous (es c) := by unfold es; fun_prop

/-- An exponential sum that vanishes on `[0, 1]` has no coefficients. -/
theorem es_zero {c : Fin D → ℝ} (h : ∀ s ∈ Icc (0 : ℝ) 1, es c s = 0) : c = 0 := by
  set P : Polynomial ℝ := ∑ i : Fin D, Polynomial.monomial (i + 1 : ℕ) (c i) with hP
  have h1 : P = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot P (Infinite.mono ?_ ((Icc_infinite (zero_lt_one' ℝ)).image (f := fun s => Real.exp (-s)) ?_))
    · rintro _ ⟨s, hs, rfl⟩
      change P.eval _ = 0
      rw [← h s hs, hP, es, Polynomial.eval_finsetSum]
      simp only [Polynomial.eval_monomial]
    · intro x _ y _ hxy
      have := Real.exp_injective hxy
      linarith
  ext i
  have h2 : P.coeff (i + 1) = c i := by
    rw [hP, Polynomial.finsetSum_coeff, Finset.sum_eq_single i (fun j _ hj => by
      rw [Polynomial.coeff_monomial, ite_eq_right (fun h => hj (Fin.ext (by omega)))]) (fun h => (h (Finset.mem_univ _)).elim), Polynomial.coeff_monomial, ite_eq_left rfl]
  rw [← h2, h1]; rfl

/-- The norm of an exponential sum. -/
theorem es_low : ∃ m > 0, ∀ c : Fin D → ℝ, m * ‖c‖ ^ 2 ≤ ∫ s in (0 : ℝ)..1, es c s ^ 2 := by
  set q : (Fin D → ℝ) → ℝ := fun c => ∫ s in (0 : ℝ)..1, es c s ^ 2 with hq
  have hqc : Continuous q := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (es_cont.pow 2) 0 1
  have hpos : ∀ c, c ≠ 0 → 0 < q c := fun c hc => by
    by_contra hcon
    refine hc (es_zero fun s hs => ?_)
    by_contra hs0
    refine hcon (intervalIntegral.integral_pos zero_lt_one ((es_cont' c).pow 2).continuousOn (fun x _ => sq_nonneg _) ⟨s, hs, by positivity⟩)
  have hsm : ∀ (r : ℝ) (c : Fin D → ℝ), q (r • c) = r ^ 2 * q c := fun r c => by
    rw [hq]; simp only; rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [es, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring
  rcases (Metric.sphere (0 : Fin D → ℝ) 1).eq_empty_or_nonempty with h0 | hne
  · refine ⟨1, one_pos, fun c => ?_⟩
    have : c = 0 := by
      by_contra hc
      have : ‖c‖⁻¹ • c ∈ Metric.sphere (0 : Fin D → ℝ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hc)]
      rw [h0] at this; exact this
    rw [this, norm_zero]
    exact (by norm_num : (1 : ℝ) * 0 ^ 2 = 0).le.trans (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _)
  · obtain ⟨c₀, h1, h2⟩ := (isCompact_sphere (0 : Fin D → ℝ) 1).exists_isMinOn hne hqc.continuousOn
    have hc0 : c₀ ≠ 0 := fun h => by rw [h] at h1; simp at h1
    refine ⟨q c₀, hpos _ hc0, fun c => ?_⟩
    rcases eq_or_ne c 0 with rfl | hc
    · rw [norm_zero]
      exact (by ring : q c₀ * 0 ^ 2 = 0).le.trans (intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _)
    · have hn : ‖c‖ ≠ 0 := norm_ne_zero_iff.2 hc
      have h3 : q c₀ ≤ q (‖c‖⁻¹ • c) := h2 (by rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn])
      rw [hsm] at h3
      calc _ ≤ (‖c‖⁻¹ ^ 2 * q c) * ‖c‖ ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
        _ = q c := by field_simp

/-- **The lower bound.** -/
theorem tail (hG : ∀ j, AnalyticAt ℝ (G j) 0) (h0 : ∀ j, G j 0 = 0) (hD : LinearMap.ker (T G D) = ⊥) :
    ∃ c > 0, ∃ Y₀ > 0, ∀ Y ≥ Y₀, ∀ a, ContinuousOn (fun s => ga G a (Real.exp (-(Y + s)))) (Icc 0 1) →
      c * Real.exp (-(D * Y)) ^ 2 * ‖a‖ ^ 2 ≤ ∫ s in (0 : ℝ)..1, ga G a (Real.exp (-(Y + s))) ^ 2 := by
  obtain ⟨m, hm, h1⟩ := es_low (D := D)
  obtain ⟨C, hC, δ, hδ, h2⟩ := taylor_ga hG h0 D
  obtain ⟨K, hK, h3⟩ := (T G D).exists_antilipschitzWith hD
  have hTa : ∀ a, ‖a‖ ≤ K * ‖T G D a‖ := fun a => by simpa using h3.le_mul_dist a 0
  have hK' : (0 : ℝ) < K := hK
  set c := m / (8 * (K : ℝ) ^ 2) with hc
  have hc0 : 0 < c := by positivity
  -- the choice of the threshold
  have ht : Tendsto (fun Y : ℝ => Real.exp (-Y)) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero
  have ht2 : Tendsto (fun Y : ℝ => C ^ 2 * Real.exp (-Y) ^ 2) atTop (𝓝 0) := by simpa using (ht.pow 2).const_mul (C ^ 2)
  obtain ⟨Y₁, hY₁⟩ := eventually_atTop.1 ((ht.eventually (gt_mem_nhds hδ)).and (ht2.eventually (gt_mem_nhds hc0)))
  refine ⟨c, hc0, max Y₁ 1, by positivity, fun Y hY a hcont => ?_⟩
  obtain ⟨h4, h5⟩ := hY₁ Y ((le_max_left _ _).trans hY)
  have hY0 : 0 < Y := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hY)
  set e := Real.exp (-Y) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := by rw [he, ← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  have heD : Real.exp (-(D * Y)) = e ^ D := by rw [he, ← Real.exp_nat_mul]; congr 1; ring
  set b : Fin D → ℝ := fun i => T G D a i * e ^ (i + 1 : ℕ) with hb
  have hbn : e ^ D * ‖T G D a‖ ≤ ‖b‖ := by
    rw [← le_div_iff₀' (by positivity)]
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
    rw [le_div_iff₀' (by positivity)]
    refine le_trans ?_ (norm_le_pi_norm b i)
    rw [hb]; simp only; rw [norm_mul, norm_pow, Real.norm_of_nonneg he0.le, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one he0.le he1 (by omega)) (norm_nonneg _)
  have h6 : ∀ s ∈ Icc (0 : ℝ) 1, es b s ^ 2 / 2 - (C * ‖a‖ * e ^ (D + 1)) ^ 2 ≤ ga G a (Real.exp (-(Y + s))) ^ 2 := fun s hs => by
    have e1 : Real.exp (-(Y + s)) = e * Real.exp (-s) := by rw [he, ← Real.exp_add]; congr 1; ring
    have e2 : Real.exp (-(Y + s)) ≤ e := Real.exp_le_exp.2 (by linarith [hs.1])
    have h7 := h2 a (Real.exp (-(Y + s))) (by rw [abs_of_pos (Real.exp_pos _)]; exact e2.trans_lt h4)
    have e3 : ∑ i, T G D a i * Real.exp (-(Y + s)) ^ (i + 1 : ℕ) = es b s := by
      rw [es]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [e1, mul_pow, hb]; ring
    rw [e3, abs_of_pos (Real.exp_pos _)] at h7
    have h8 : |ga G a (Real.exp (-(Y + s))) - es b s| ≤ C * ‖a‖ * e ^ (D + 1) :=
      h7.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le e2 _) (by positivity))
    have h9 := sq_le_sq' (neg_le_of_abs_le h8) (le_of_abs_le h8)
    nlinarith [sq_nonneg (2 * ga G a (Real.exp (-(Y + s))) - es b s)]
  have h10 : (∫ s in (0 : ℝ)..1, (es b s ^ 2 / 2 - (C * ‖a‖ * e ^ (D + 1)) ^ 2)) ≤ ∫ s in (0 : ℝ)..1, ga G a (Real.exp (-(Y + s))) ^ 2 :=
    intervalIntegral.integral_mono_on zero_le_one (((((es_cont' b).pow 2).div_const 2).sub continuous_const).intervalIntegrable _ _)
      (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le zero_le_one]; exact hcont.pow 2)) h6
  refine le_trans ?_ h10
  have hi1 : IntervalIntegrable (fun s => es b s ^ 2 / 2) volume 0 1 := (((es_cont' b).pow 2).div_const 2).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun _ : ℝ => (C * ‖a‖ * e ^ (D + 1)) ^ 2) volume 0 1 := continuous_const.intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_div, intervalIntegral.integral_const, sub_zero, one_smul]
  have h11 : m * ((e ^ D) ^ 2 * (‖a‖ ^ 2 / K ^ 2)) ≤ ∫ s in (0 : ℝ)..1, es b s ^ 2 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hm.le) (h1 b)
    have h12 : ‖a‖ / K ≤ ‖T G D a‖ := by rw [div_le_iff₀' hK']; exact hTa a
    calc _ = (e ^ D * (‖a‖ / K)) ^ 2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) ((mul_le_mul_of_nonneg_left h12 (by positivity)).trans hbn) 2
  have h13 : (C * ‖a‖ * e ^ (D + 1)) ^ 2 ≤ c * ((e ^ D) ^ 2 * ‖a‖ ^ 2) := by
    calc _ = (C ^ 2 * e ^ 2) * ((e ^ D) ^ 2 * ‖a‖ ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h5.le (by positivity)
  have h14 : m * ((e ^ D) ^ 2 * (‖a‖ ^ 2 / K ^ 2)) = 8 * (c * ((e ^ D) ^ 2 * ‖a‖ ^ 2)) := by rw [hc]; field_simp
  have h15 : 0 ≤ c * ((e ^ D) ^ 2 * ‖a‖ ^ 2) := by positivity
  rw [heD]; nlinarith

end PrescribedMean.LeftTail
