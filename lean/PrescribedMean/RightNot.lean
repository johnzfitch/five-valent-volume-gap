/-
The right end, part 5: `right_impossible`, `right_cost`, `right_not_onto`.
-/
import PrescribedMean.RightCost

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- A smooth unit bump. -/
theorem exists_bump : ∃ η : ℝ → ℝ, ContDiff ℝ ∞ η ∧ tsupport η ⊆ Ioo 0 1 ∧ ∫ x, η x ^ 2 = 1 := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun x => f x ^ 2) := by
    have := f.hasCompactSupport.mul_right (f' := f)
    exact (show (fun x => f x ^ 2) = f * f from funext fun x => pow_two (f x)) ▸ this
  have hi : Integrable (fun x => f x ^ 2) := (f.continuous.pow 2).integrable_of_hasCompactSupport hc
  have h0 : 0 < ∫ x, f x ^ 2 := by
    refine (f.continuous.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero hc (fun x => sq_nonneg _) (x := 1 / 2) ?_
    rw [show f (1 / 2) = 1 from f.eventuallyEq_one.self_of_nhds]; norm_num
  refine ⟨fun x => (√(∫ x, f x ^ 2))⁻¹ * f x, contDiff_const.mul f.contDiff, ?_, ?_⟩
  · refine (tsupport_mul_subset_right (f := fun _ => (√(∫ x, f x ^ 2))⁻¹) (g := f)).trans ?_
    rw [f.tsupport_eq, Real.closedBall_eq_Icc]
    intro x hx
    simp only [f, mem_Icc] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · simp only [mul_pow]
    rw [integral_const_mul, inv_pow, Real.sq_sqrt h0.le, inv_mul_cancel₀ h0.ne']

/-- The series. -/
noncomputable def ser (Y : ℝ) (η : ℝ → ℝ) (s : ℝ) : ℝ := ∑' j : ℕ, 1 / (j + 1 : ℝ) * η (s - Y + 2 * (j + 1))

variable {η : ℝ → ℝ}

theorem ser_index (h2 : tsupport η ⊆ Ioo 0 1) {Y s : ℝ} {i j : ℕ} (hi : s - Y + 2 * ((i : ℝ) + 1) ∈ Ioo (0 : ℝ) 1) (hj : j ≠ i) : η (s - Y + 2 * ((j : ℝ) + 1)) = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun h => hj ?_
  have h' := h2 h
  have a1 : (j : ℝ) < i + 1 := by linarith [h'.2, hi.1]
  have a2 : (i : ℝ) < j + 1 := by linarith [h'.1, hi.2]
  have a3 : j < i + 1 := by exact_mod_cast a1
  have a4 : i < j + 1 := by exact_mod_cast a2
  omega

theorem ser_single (h2 : tsupport η ⊆ Ioo 0 1) (Y s : ℝ) : ∃ i : ℕ, ∀ j ≠ i, η (s - Y + 2 * ((j : ℝ) + 1)) = 0 := by
  by_cases h : ∃ i : ℕ, η (s - Y + 2 * ((i : ℝ) + 1)) ≠ 0
  · obtain ⟨i, hi⟩ := h
    exact ⟨i, fun j hj => ser_index h2 (h2 (subset_tsupport _ hi)) hj⟩
  · push Not at h; exact ⟨0, fun j _ => h j⟩

theorem ser_eq (h2 : tsupport η ⊆ Ioo 0 1) {Y s : ℝ} {i : ℕ} (hi : s ∈ Ioo (Y - 2 * ((i : ℝ) + 1)) (Y - 2 * ((i : ℝ) + 1) + 1)) :
    ser Y η s = 1 / (i + 1 : ℝ) * η (s - (Y - 2 * ((i : ℝ) + 1))) := by
  rw [ser, tsum_eq_single i fun j hj => by rw [ser_index h2 ⟨by linarith [hi.1], by linarith [hi.2]⟩ hj, mul_zero]]
  congr 2; ring

theorem memLp_ser (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) (h3 : ∫ x, η x ^ 2 = 1) (Y : ℝ) : MemLp (ser Y η) 2 volume := by
  let f : ℕ → ℝ → ℝ := fun j s => 1 / (j + 1 : ℝ) * η (s - Y + 2 * (j + 1))
  have hfm : ∀ j, Measurable (f j) := fun j => (continuous_const.mul (h1.continuous.comp (by fun_prop))).measurable
  have hs : ∀ s, HasSum (fun j => f j s) (ser Y η s) := fun s => by
    obtain ⟨i, hi⟩ := ser_single h2 Y s
    exact (summable_of_ne_finset_zero (s := {i}) fun j hj => by simp only [f]; rw [hi j (by simpa using hj), mul_zero]).hasSum
  have hm : Measurable (ser Y η) := measurable_of_tendsto_metrizable (fun n => Finset.measurable_fun_sum (Finset.range n) fun j _ => hfm j)
    (tendsto_pi_nhds.2 fun s => (hs s).tendsto_sum_nat)
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by simp) (by simp) hm.aestronglyMeasurable]
  have e1 : ∀ s, ‖ser Y η s‖ₑ ^ (2 : ℝ≥0∞).toReal = ∑' j, ‖f j s‖ₑ ^ (2 : ℝ≥0∞).toReal := fun s => by
    obtain ⟨i, hi⟩ := ser_single h2 Y s
    have hi' : ∀ j ≠ i, f j s = 0 := fun j hj => by simp only [f]; rw [hi j hj, mul_zero]
    rw [tsum_eq_single i fun j hj => by rw [hi' j hj]; simp, show ser Y η s = f i s from tsum_eq_single i hi']
  simp only [e1]
  rw [lintegral_tsum fun j => ((hfm j).enorm.pow_const _).aemeasurable]
  have hcs : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (h2.trans Ioo_subset_Icc_self)
  have hηi : Integrable fun x => η x ^ 2 := (h1.continuous.memLp_of_hasCompactSupport hcs).integrable_sq
  have e2 : ∀ j : ℕ, ∫⁻ s, ‖f j s‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal ((1 / (j + 1 : ℝ)) ^ 2) := fun j => by
    have a1 : ∀ s, ‖f j s‖ₑ ^ (2 : ℝ≥0∞).toReal = ENNReal.ofReal ((1 / (j + 1 : ℝ)) ^ 2 * η (s - (Y - 2 * (j + 1))) ^ 2) := fun s => by
      rw [show s - (Y - 2 * ((j : ℝ) + 1)) = s - Y + 2 * (j + 1) by ring, ← mul_pow, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by simp)]
      congr 1; simp only [f, Real.norm_eq_abs, ENNReal.toReal_ofNat, Real.rpow_two, sq_abs]
    simp only [a1]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hηi.comp_sub_right _).const_mul _) (Eventually.of_forall fun s => by positivity), integral_const_mul,
      integral_sub_right_eq_self (fun x => η x ^ 2), h3, mul_one]
  simp only [e2]
  have h4 : Summable fun j : ℕ => (1 / (j + 1 : ℝ)) ^ 2 := by
    have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 2))
    refine this.congr fun j => by push_cast; rw [div_pow, one_pow]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) h4]
  exact ENNReal.ofReal_lt_top

/-- The series is not a mean, on every set that contains `(-∞, Y)`. -/
theorem ser_impossible (lam : ℤ) (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) (h3 : ∫ x, η x ^ 2 = 1) (Y : ℝ) {K : Set ℝ} (hK : MeasurableSet K) (hY : Iio Y ⊆ K) :
    ∃ h : Rad K, h =ᵐ[volume.restrict K] ser Y η ∧ h ∉ means (rightGraph lam) K := by
  have hm := (memLp_ser h1 h2 h3 Y).restrict K
  refine ⟨hm.toLp _, hm.coeFn_toLp, ?_⟩
  rintro ⟨Z, hZ, hZm⟩
  obtain ⟨C, hC, hb⟩ := norm_ge lam h1 h2 h3
  have key : ∀ j : ℕ, 1 + Y ≤ j → 1 ≤ C * Real.exp (Y / 2) * ‖Z‖ * (((j : ℝ) + 1) ^ 1 * Real.exp (-((j : ℝ) + 1))) := fun j hj => by
    have hj0 : (0 : ℝ) < j + 1 := by positivity
    have := hb (Y - 2 * ((j : ℝ) + 1)) (by linarith) K _ Z (1 / (j + 1 : ℝ)) hK (fun s hs => hY (show s < Y by linarith [hs.2])) (by
      filter_upwards [hm.coeFn_toLp] with s hs hs'
      rw [hs, ser_eq h2 hs']) hZ hZm
    rw [abs_of_pos (by positivity), div_le_iff₀ hj0] at this
    refine this.trans (le_of_eq ?_)
    rw [show (Y - 2 * ((j : ℝ) + 1)) / 2 = Y / 2 + -((j : ℝ) + 1) by ring, Real.exp_add]; ring
  have ht : Tendsto (fun j : ℕ => C * Real.exp (Y / 2) * ‖Z‖ * (((j : ℝ) + 1) ^ 1 * Real.exp (-((j : ℝ) + 1)))) atTop (𝓝 (C * Real.exp (Y / 2) * ‖Z‖ * 0)) :=
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at ht
  have := ge_of_tendsto ht ((tendsto_natCast_atTop_atTop.eventually_ge_atTop (1 + Y)).mono key)
  linarith

/-- An impossible mean. -/
theorem right_impossible (k : ℤ) (Y : ℝ) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) (h3 : ∫ x, η x ^ 2 = 1) :
    ∃ h : Rad (Iio Y), h =ᵐ[volume.restrict (Iio Y)] (fun s => ∑' j : ℕ, 1 / (j + 1 : ℝ) * η (s - Y + 2 * (j + 1))) ∧
      h ∉ means (rightGraph (2 * k)) (Iio Y) :=
  ser_impossible _ h1 h2 h3 Y measurableSet_Iio subset_rfl

/-- The means on the whole right end are not everything. -/
theorem right_not_onto (k : ℤ) : means (rightGraph (2 * k)) univ ≠ univ := by
  obtain ⟨η, h1, h2, h3⟩ := exists_bump
  obtain ⟨h, -, hh⟩ := ser_impossible (2 * k) h1 h2 h3 0 MeasurableSet.univ (subset_univ _)
  exact fun e => hh (e ▸ mem_univ h)

theorem means_ne_univ (k : ℤ) (Y : ℝ) : means (rightGraph (2 * k)) (Iio Y) ≠ univ := by
  obtain ⟨η, h1, h2, h3⟩ := exists_bump
  obtain ⟨h, -, hh⟩ := ser_impossible (2 * k) h1 h2 h3 Y measurableSet_Iio subset_rfl
  exact fun e => hh (e ▸ mem_univ h)

/-- The costs at the right end grow at least like `e^{-S / 2}` as `S → -∞`. -/
theorem right_cost (k : ℤ) (Y : ℝ) : ∃ c > 0, ∃ S₀ < Y, ∀ S ≤ S₀, ENNReal.ofReal (c * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) (Ioo S Y) ∧
    ENNReal.ofReal (c * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) (Ioi S) := by
  obtain ⟨η, h1, h2, h3⟩ := exists_bump
  obtain ⟨C, hC, hb⟩ := norm_ge (2 * k) h1 h2 h3
  have hcs : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (h2.trans Ioo_subset_Icc_self)
  have main : ∀ S ≤ (-1 : ℝ), ∀ K : Set ℝ, MeasurableSet K → Ioo S (S + 1) ⊆ K → ENNReal.ofReal (C⁻¹ * Real.exp (-S / 2)) ≤ cost (rightGraph (2 * k)) K := by
    intro S hS K hK hSK
    have hφ : MemLp (fun s => η (s - S)) 2 volume := (h1.continuous.memLp_of_hasCompactSupport hcs).comp_measurePreserving (measurePreserving_sub_right volume S)
    have hm := hφ.restrict K
    have hz' : ∀ s, s ∉ K → η (s - S) = 0 := fun s hs => image_eq_zero_of_notMem_tsupport fun h => hs (hSK ⟨by linarith [(h2 h).1], by linarith [(h2 h).2]⟩)
    have hn : ‖hm.toLp _‖ = 1 := by
      have : ‖hm.toLp _‖ ^ 2 = 1 := by
        have e : ∫ s in K, η (s - S) ^ 2 = 1 := by
          rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by rw [hz' s hs]; simp), integral_sub_right_eq_self (fun x => η x ^ 2) S, h3]
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← e]
        refine integral_congr_ae ?_
        filter_upwards [hm.coeFn_toLp] with s hs
        rw [hs]; simp [pow_two]
      nlinarith [norm_nonneg (hm.toLp _)]
    refine le_trans ?_ (le_iSup₂ (f := fun (h : Rad K) (_ : h ∈ {h : Rad K | ‖h‖ = 1}) => leastNorm (rightGraph (2 * k)) K h) (hm.toLp _) hn)
    refine le_iInf₂ fun Z hZ => ?_
    have := hb S hS K _ Z 1 hK hSK (by filter_upwards [hm.coeFn_toLp] with s hs _; rw [hs, one_mul]) hZ.1 hZ.2
    rw [← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_one] at this
    calc C⁻¹ * Real.exp (-S / 2) = C⁻¹ * Real.exp (-S / 2) * 1 := (mul_one _).symm
      _ ≤ C⁻¹ * Real.exp (-S / 2) * (C * Real.exp (S / 2) * ‖Z‖) := by gcongr
      _ = (C⁻¹ * C) * (Real.exp (-S / 2) * Real.exp (S / 2)) * ‖Z‖ := by ring
      _ = ‖Z‖ := by rw [inv_mul_cancel₀ hC.ne', ← Real.exp_add, show -S / 2 + S / 2 = 0 by ring, Real.exp_zero]; ring
  refine ⟨C⁻¹, by positivity, min (-1) (Y - 1), (min_le_right _ _).trans_lt (by linarith), fun S hS => ⟨?_, ?_⟩⟩
  · exact main S (hS.trans (min_le_left _ _)) _ measurableSet_Ioo (Ioo_subset_Ioo_right (by linarith [hS.trans (min_le_right _ _)]))
  · exact main S (hS.trans (min_le_left _ _)) _ measurableSet_Ioi Ioo_subset_Ioi_self

end PrescribedMean.Right
