/-
The right end, part 16: the mean over the angle as a bounded operator `av K : L²(cylinder) → L²(K)`, and a criterion for surjectivity by approximate solutions.
-/
import PrescribedMean.RightBasic
import HalfStrip.CornerSchur
import HalfStrip.CornerOp
import Mathlib.Analysis.Normed.Operator.Fredholm.Open

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner
open scoped ContDiff ENNReal

theorem ofReal_sq' (x : ℝ) : ENNReal.ofReal (x ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [← sq_abs, ENNReal.ofReal_pow (abs_nonneg _), Real.enorm_eq_ofReal_abs]

/-- The Cauchy-Schwarz inequality for a slice; no integrability is needed. -/
theorem slice_cs' (f : ℝ → ℝ) (hf : AEStronglyMeasurable f (volume.restrict (Ioo 0 Real.pi))) :
    ENNReal.ofReal (((∫ t in Ioo 0 Real.pi, f t) / √Real.pi) ^ 2) ≤ ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (f t ^ 2) := by
  have h1 : ‖∫ t in Ioo 0 Real.pi, f t‖ₑ ^ 2 ≤ ENNReal.ofReal Real.pi * ∫⁻ t in Ioo 0 Real.pi, ENNReal.ofReal (f t ^ 2) := by
    refine (pow_le_pow_left' (enorm_integral_le_lintegral_enorm _) 2).trans ?_
    refine (sq_lintegral_le (w := fun _ => 1) hf.enorm aemeasurable_const (.of_forall fun x => ⟨one_ne_zero, ENNReal.one_ne_top⟩)).trans (le_of_eq ?_)
    simp [ofReal_sq']
  have h2 : ENNReal.ofReal Real.pi ≠ 0 := by simpa using Real.pi_pos
  rw [div_pow, Real.sq_sqrt Real.pi_pos.le, ENNReal.ofReal_div_of_pos Real.pi_pos, ofReal_sq']
  exact ENNReal.div_le_of_le_mul' h1

theorem slice_int {h : ℝ × ℝ → ℝ} (hh : MemLp h 2 μc) : ∀ᵐ s, IntegrableOn (fun t => h (s, t)) (Ioo 0 Real.pi) := by
  have h1 := hh.integrable_sq
  have h2 := hh.aestronglyMeasurable
  rw [μc_eq] at h1 h2
  filter_upwards [h1.prod_right_ae, h2.prodMk_left] with s a1 a2
  exact ((memLp_two_iff_integrable_sq a2).2 a1).integrable one_le_two

theorem exists_av (K : Set ℝ) : ∃ A : Cyl univ →L[ℝ] Rad K, (∀ Z, IsMean K Z (A Z)) ∧ ‖A‖ ≤ 1 := by
  refine exists_clm (μ := μc) (ν := volume.restrict K) (fun h s => (∫ t in Ioo 0 Real.pi, h (s, t)) / √Real.pi) zero_le_one (fun h hh => ?_) (fun h h' hh hh' => ?_) (fun a h hh => ?_)
    (fun h h' hh => ?_) fun h hh => ?_
  · have h2 := hh.aestronglyMeasurable
    rw [μc_eq] at h2
    simpa only [div_eq_mul_inv] using ((h2.integral_prod_right').mul_const (√Real.pi)⁻¹).restrict
  · refine ae_restrict_of_ae ?_
    filter_upwards [slice_int hh, slice_int hh'] with s a1 a2
    rw [integral_add a1 a2, add_div]
  · exact .of_forall fun s => by simp only; rw [integral_const_mul, mul_div_assoc]
  · refine ae_restrict_of_ae ?_
    rw [μc_eq] at hh
    filter_upwards [Measure.ae_ae_of_ae_prod hh] with s a1
    rw [integral_congr_ae a1]
  · have h2 := hh.aestronglyMeasurable
    rw [μc_eq] at h2
    rw [μc_eq, one_pow, ENNReal.ofReal_one, one_mul, lintegral_prod _ (by fun_prop)]
    refine (setLIntegral_le_lintegral K _).trans (lintegral_mono_ae ?_)
    filter_upwards [h2.prodMk_left] with s a2 using slice_cs' _ a2

/-- The mean. -/
noncomputable def av (K : Set ℝ) : Cyl univ →L[ℝ] Rad K := (exists_av K).choose

theorem av_mean (K : Set ℝ) (Z : Cyl univ) : IsMean K Z (av K Z) := (exists_av K).choose_spec.1 Z

theorem isMean_iff {K : Set ℝ} {Z : Cyl univ} {h : Rad K} : IsMean K Z h ↔ av K Z = h :=
  ⟨fun h1 => Lp.ext ((av_mean K Z).trans h1.symm), fun h => h ▸ av_mean K Z⟩

theorem means_eq (G : Submodule ℝ (Cyl univ × Cyl univ)) (K : Set ℝ) : means G K = ((zeroModes G).map (av K).toLinearMap : Set (Rad K)) := by
  ext h
  constructor
  · rintro ⟨Z, hZ, hm⟩; exact ⟨Z, hZ, isMean_iff.1 hm⟩
  · rintro ⟨Z, hZ, hm⟩; exact ⟨Z, hZ, isMean_iff.2 hm⟩

/-- Approximate solutions with a bound give solutions with a bound. -/
theorem solve_approx {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y] [NormedSpace ℝ Y] (A : E →L[ℝ] Y) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ y, ∃ x, ‖x‖ ≤ C * ‖y‖ ∧ ‖y - A x‖ ≤ 1 / 2 * ‖y‖) (y : Y) : ∃ x, A x = y ∧ ‖x‖ ≤ 2 * C * ‖y‖ := by
  choose f hf1 hf2 using h
  let r : ℕ → Y := fun n => (fun y => y - A (f y))^[n] y
  have hr0 : r 0 = y := rfl
  have hr1 : ∀ n, r (n + 1) = r n - A (f (r n)) := fun n => Function.iterate_succ_apply' _ _ _
  have hr : ∀ n, ‖r n‖ ≤ (1 / 2) ^ n * ‖y‖ := fun n => by
    induction n with
    | zero => simp [hr0]
    | succ n ih => rw [hr1, pow_succ']; exact (hf2 _).trans (by rw [mul_assoc]; gcongr)
  have hb : ∀ n, ‖f (r n)‖ ≤ C * ‖y‖ * (1 / 2) ^ n := fun n => (hf1 _).trans (by calc C * ‖r n‖ ≤ C * ((1 / 2) ^ n * ‖y‖) := by gcongr; exact hr n
                                                                                 _ = _ := by ring)
  have hg : HasSum (fun n : ℕ => C * ‖y‖ * (1 / 2 : ℝ) ^ n) (C * ‖y‖ * 2) := hasSum_geometric_two.mul_left _
  have hs : Summable fun n => f (r n) := Summable.of_norm_bounded hg.summable hb
  refine ⟨∑' n, f (r n), ?_, (tsum_of_norm_bounded hg hb).trans (le_of_eq (by ring))⟩
  have h1 : HasSum (fun n => A (f (r n))) (A (∑' n, f (r n))) := hs.hasSum.mapL A
  have h2 : ∀ n, ∑ i ∈ Finset.range n, A (f (r i)) = y - r n := fun n => by
    induction n with
    | zero => simp [hr0]
    | succ n ih => rw [Finset.sum_range_succ, ih, hr1]; abel
  have h3 : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero_norm hr ?_
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const ‖y‖
    rwa [zero_mul] at this
  refine tendsto_nhds_unique h1.tendsto_sum_nat ?_
  simp only [h2]
  simpa using tendsto_const_nhds.sub h3

end PrescribedMean.Right
