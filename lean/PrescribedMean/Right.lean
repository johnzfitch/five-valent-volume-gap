/-
The right end, part 21: `right_interior`. Every function on a compact interval inside the right end is the mean of a zero mode, with a bound. The other theorems for the right end:
`no_zeroModes_right` (`RightOdd.lean`), `right_dense` (`RightDense.lean`), `right_impossible`, `right_cost` and `right_not_onto` (`RightNot.lean`).
-/
import PrescribedMean.RightOnto

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

theorem norm_toLp_eq {α : Type*} [MeasurableSpace α] {μ : Measure α} {F : α → ℝ} (hF : MemLp F 2 μ) : ‖hF.toLp F‖ = √(∫ x, F x ^ 2 ∂μ) := by
  rw [@norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
  filter_upwards [hF.coeFn_toLp] with p hp
  rw [hp]; simp [pow_two]

theorem av_ae {K : Set ℝ} {F : ℝ × ℝ → ℝ} (hF : MemLp F 2 μc) : av K (hF.toLp F) =ᵐ[volume.restrict K] fun s => (∫ t in Ioo 0 Real.pi, F (s, t)) / √Real.pi := by
  have h1 : ∀ᵐ p ∂(volume.prod (volume.restrict (Ioo 0 Real.pi)) : Measure (ℝ × ℝ)), hF.toLp F p = F p := by
    rw [← μc_eq]; exact hF.coeFn_toLp
  filter_upwards [av_mean K (hF.toLp F), ae_restrict_of_ae (Measure.ae_ae_of_ae_prod h1)] with s a1 a2
  rw [a1, integral_congr_ae a2]

theorem approx_mean {σ : ℤ} (hσ : σ ^ 2 = 1) (n : ℕ) {a b : ℝ} (hab : a < b) : ∃ C, 0 ≤ C ∧ ∀ h : Rad (Icc a b), ∃ Z ∈ zeroModes (rightGraph (2 * (σ * n))), ‖Z‖ ≤ C * ‖h‖ ∧
    ‖h - av (Icc a b) Z‖ ≤ 1 / 2 * ‖h‖ := by
  have hl : 0 < √(b - a) := Real.sqrt_pos.2 (by linarith)
  obtain ⟨C, hC, hA⟩ := approx_cont (k := n) (abs_sign hσ) (show a < b + 1 by linarith) (show 0 < 1 / (5 * √(b - a)) by positivity)
  obtain ⟨χ, -, hχ, hχ1, hχ0, hχb, -⟩ := exists_cut
  refine ⟨C * (5 / 4), by positivity, fun h => ?_⟩
  by_cases hh : h = 0
  · exact ⟨0, zero_mem _, by simp [hh], by simp [hh]⟩
  have hn : 0 < ‖h‖ := norm_pos_iff.2 hh
  have hf : MemLp ((Icc a b).indicator h) 2 volume := (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).2 (Lp.memLp h)
  obtain ⟨φ', -, hφ'1, hφ'c, hφ'2⟩ := hf.exists_hasCompactSupport_eLpNorm_sub_le (by simp) (show ENNReal.ofReal (‖h‖ / 4) ≠ 0 by simpa using hn)
  have hd := hf.sub hφ'2
  have hd1 : ‖hd.toLp _‖ ≤ ‖h‖ / 4 := by
    rw [Lp.norm_toLp]; exact ENNReal.toReal_le_of_le_ofReal (by positivity) hφ'1
  have hfn : ‖hf.toLp _‖ = ‖h‖ := by
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet, Lp.norm_def]
  have hφ'n : ‖hφ'2.toLp _‖ ≤ 5 / 4 * ‖h‖ := by
    have e : hφ'2.toLp _ = hf.toLp _ - hd.toLp _ := by rw [← MemLp.toLp_sub]; congr 1; funext s; simp
    rw [e]; refine (norm_sub_le _ _).trans ?_
    rw [hfn]; linarith
  let φ : ℝ → ℝ := fun s => χ (s - b) * φ' s
  have hφc : Continuous φ := (hχ.continuous.comp (continuous_id.sub continuous_const)).mul hφ'c
  have hφle : ∀ s, |φ s| ≤ |φ' s| := fun s => by simp only [φ]; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hχb _)
  have hφ2 : MemLp φ 2 volume := hφ'2.mono hφc.aestronglyMeasurable (Eventually.of_forall hφle)
  have hφK : ∀ s ≤ b, φ s = φ' s := fun s hs => by simp only [φ]; rw [hχ1 _ (by linarith), one_mul]
  have hφn : √(∫ s, φ s ^ 2) ≤ 5 / 4 * ‖h‖ := by
    refine (Real.sqrt_le_sqrt ?_).trans ((norm_toLp_eq hφ'2).symm.le.trans hφ'n)
    refine integral_mono hφ2.integrable_sq hφ'2.integrable_sq fun s => ?_
    simp only
    rw [← sq_abs, ← sq_abs (φ' s)]; exact pow_le_pow_left₀ (abs_nonneg _) (hφle s) 2
  obtain ⟨g, hg, hm, h1, h2⟩ := hA φ hφc hφ2 fun s hs => by simp only [φ]; rw [hχ0 _ (by linarith), zero_mul]
  refine ⟨hm.toLp _, ZZ_mem hσ hg hm, ?_, ?_⟩
  · rw [norm_toLp_eq]
    calc _ ≤ √(C ^ 2 * ∫ s, φ s ^ 2) := Real.sqrt_le_sqrt h1
      _ = C * √(∫ s, φ s ^ 2) := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hC]
      _ ≤ C * (5 / 4 * ‖h‖) := by gcongr
      _ = _ := by ring
  · have hr := hφ2.restrict (Icc a b)
    have b1 : ‖h - hr.toLp _‖ ≤ ‖h‖ / 4 := by
      refine le_trans ?_ hd1
      have hdr := hd.restrict (Icc a b)
      have e : h - hr.toLp _ = hdr.toLp _ := by
        refine Lp.ext ?_
        filter_upwards [Lp.coeFn_sub h (hr.toLp _), hr.coeFn_toLp, hdr.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with s a1 a2 a3 a4
        rw [a1, a3]; simp only [Pi.sub_apply]; rw [a2, indicator_of_mem a4, hφK s a4.2]
      rw [e, Lp.norm_toLp, Lp.norm_toLp]
      exact ENNReal.toReal_mono hd.ne (eLpNorm_mono_measure _ Measure.restrict_le_self)
    have b2 : ‖hr.toLp _ - av (Icc a b) (hm.toLp _)‖ ≤ ‖h‖ / 4 := by
      set N := √(∫ s, φ s ^ 2)
      have hN : 0 ≤ N := Real.sqrt_nonneg _
      set D := hr.toLp _ - av (Icc a b) (hm.toLp _)
      have c1 : ∀ᵐ s ∂volume.restrict (Icc a b), |D s| ≤ 1 / (5 * √(b - a)) * N := by
        filter_upwards [Lp.coeFn_sub (hr.toLp _) (av (Icc a b) (hm.toLp _)), hr.coeFn_toLp, av_ae (K := Icc a b) hm, ae_restrict_mem measurableSet_Icc] with s a1 a2 a3 a4
        rw [a1]; simp only [Pi.sub_apply]; rw [a2, a3, mean_ZZ hg]
        exact h2 s ⟨a4.1, a4.2.trans (by linarith)⟩
      have c2 : ‖D‖ ^ 2 ≤ (√(b - a) * (1 / (5 * √(b - a)) * N)) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        calc _ ≤ ∫ _ in Icc a b, (1 / (5 * √(b - a)) * N) ^ 2 := by
              refine integral_mono_of_nonneg (Eventually.of_forall fun s => real_inner_self_nonneg) (integrable_const _) ?_
              filter_upwards [c1] with s hs
              have := pow_le_pow_left₀ (abs_nonneg _) hs 2
              rw [sq_abs] at this
              simpa [pow_two] using this
          _ = _ := by rw [mul_pow (√(b - a)), Real.sq_sqrt (by linarith)]; simp [hab.le]
      have c3 := (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 c2
      have c4 : √(b - a) * (1 / (5 * √(b - a)) * N) = N / 5 := by field_simp
      rw [c4] at c3
      linarith
    calc _ = ‖(h - hr.toLp _) + (hr.toLp _ - av (Icc a b) (hm.toLp _))‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖h‖ / 4 + ‖h‖ / 4 := (norm_add_le _ _).trans (add_le_add b1 b2)
      _ = _ := by ring

/-- For integral common spin every function on a compact interval is the mean of a zero mode at the right end, with a bound. -/
theorem right_interior (k : ℤ) {a b : ℝ} (hab : a < b) :
    means (rightGraph (2 * k)) (Icc a b) = univ ∧ cost (rightGraph (2 * k)) (Icc a b) < ⊤ := by
  obtain ⟨σ, n, hσ, rfl⟩ := exists_sign k
  obtain ⟨C, hC, hA⟩ := approx_mean hσ n hab
  let E := zeroModes (rightGraph (2 * (σ * n)))
  have hE : IsClosed (E : Set (Cyl univ)) := Submodule.isClosed_orthogonal _
  have : CompleteSpace E := hE.completeSpace_coe
  have key := solve_approx (E := E) ((av (Icc a b)).comp E.subtypeL) hC fun y => by
    obtain ⟨Z, hZ, h1, h2⟩ := hA y
    exact ⟨⟨Z, hZ⟩, h1, h2⟩
  refine ⟨eq_univ_of_forall fun h => ?_, ?_⟩
  · obtain ⟨Z, hZ, -⟩ := key h
    exact ⟨Z, Z.2, isMean_iff.2 hZ⟩
  · refine lt_of_le_of_lt (iSup₂_le fun h hh => ?_) (ENNReal.ofReal_lt_top (r := 2 * C))
    obtain ⟨Z, hZ, hZn⟩ := key h
    refine (iInf₂_le (Z : Cyl univ) ⟨Z.2, isMean_iff.2 hZ⟩).trans ?_
    rw [show ‖h‖ = 1 from hh, mul_one] at hZn
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal hZn

end PrescribedMean.Right
