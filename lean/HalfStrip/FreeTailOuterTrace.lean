/-
The outer part of a tail, 29: the multiplier on almost every line, and the trace at `v = c`.
-/
import HalfStrip.FreeTailOuterRep

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology FourierTransform
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ}

theorem im_fam {F φ : ℝ → ℝ} (hF : LocallyIntegrable F) (hφ : Continuous φ) (hs : HasCompactSupport φ) : Integrable fun U => φ U * F U := by
  simpa only [smul_eq_mul] using hF.integrable_smul_left_of_hasCompactSupport hφ hs

/-- A function with the right pairings is the image under the multiplier. -/
theorem isMul_of_pairing {a : ℝ → ℂ} (ha : Measurable a) {M : ℝ} (hM : ∀ ξ, ‖a ξ‖ ≤ M) {g u : ℝ → ℝ} (hg : MemLp (fun U => (g U : ℂ)) 2) (hu : LocallyIntegrable u)
    (h : ∀ q, ∃ φ : ℝ → ℝ, IsMul (fun ξ => starRingEnd ℂ (a ξ)) (fam q) φ ∧ ∫ U, u U * fam q U = ∫ U, g U * φ U) : IsMul a g u := by
  set A := hg.toLp _ with hA
  have hh : MemLp (fun ξ => a ξ * (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) ξ) 2 := by
    refine MemLp.of_le_mul (c := M) (Lp.memLp (𝓕 A)) (ha.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun ξ => ?_)
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hM ξ) (norm_nonneg _)
  set B : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ (hh.toLp _) with hB
  have eB : (𝓕 B : Lp ℂ 2 (volume : Measure ℝ)) =ᵐ[volume] fun ξ => a ξ * (𝓕 A : Lp ℂ 2 (volume : Measure ℝ)) ξ := by
    rw [hB, FourierTransform.fourier_fourierInv_eq]; exact hh.coeFn_toLp
  have lB : LocallyIntegrable B := (Lp.memLp B).locallyIntegrable (by norm_num)
  have l1 : LocallyIntegrable fun U => (B U).re := fun x => (lB x).imp fun _ hs => ⟨hs.1, hs.2.re⟩
  have l2 : LocallyIntegrable fun U => (B U).im := fun x => (lB x).imp fun _ hs => ⟨hs.1, hs.2.im⟩
  have key : ∀ q, ∫ U, (fam q U : ℂ) * B U = ((∫ U, fam q U * u U : ℝ) : ℂ) := by
    intro q
    obtain ⟨φ, ⟨A', B', hA', hB', e'⟩, hφ⟩ := h q
    have := pair_core eB e'
    rw [inner_real hA' (EventuallyEq.refl _ _), inner_real hB' hg.coeFn_toLp] at this
    have h2 : ∫ U, fam q U * u U = ∫ U, φ U * g U := by simpa only [mul_comm] using hφ
    rw [this, h2, ← integral_complex_ofReal]; push_cast; rfl
  have iB : ∀ q, Integrable fun U => (fam q U : ℂ) * B U := by
    intro q
    simpa only [Complex.real_smul] using lB.integrable_smul_left_of_hasCompactSupport (fam_smooth q).continuous (fam_supp q)
  have z1 := fam_zero (l1.sub hu) fun q => by
    have e1 : ∫ U, fam q U * (B U).re = ∫ U, fam q U * u U := by
      have := congrArg Complex.re (key q)
      rw [← RCLike.re_eq_complex_re, ← integral_re (iB q)] at this
      simpa using this
    have e2 : ∀ U, fam q U * ((fun U => (B U).re) - u) U = fam q U * (B U).re - fam q U * u U := fun U => by simp only [Pi.sub_apply]; ring
    simp only [e2]
    rw [integral_sub (im_fam l1 (fam_smooth q).continuous (fam_supp q)) (im_fam hu (fam_smooth q).continuous (fam_supp q)), e1, sub_self]
  have z2 := fam_zero l2 fun q => by
    have := congrArg Complex.im (key q)
    rw [← RCLike.im_eq_complex_im, ← integral_im (iB q)] at this
    simpa using this
  refine ⟨A, B, hg.coeFn_toLp, ?_, eB⟩
  filter_upwards [z1, z2] with U h1 h2
  simp only [Pi.sub_apply, Pi.zero_apply] at h1 h2
  exact Complex.ext (by simp; linarith) (by simp [h2])

theorem wall_sq {v : ℝ} (hv : v ∈ Ioo (-c) c) : wall c v ^ 2 = c ^ 2 - v ^ 2 := Real.sq_sqrt (by linarith [sq_le_of_mem hv])

theorem lip_conj {a : ℝ → ℂ} {M : NNReal} (h : LipschitzWith M a) : LipschitzWith M fun ξ => starRingEnd ℂ (a ξ) := by
  intro x y
  have : edist (starRingEnd ℂ (a x)) (starRingEnd ℂ (a y)) = edist (a x) (a y) := (RCLike.conjLIE (K := ℂ)).edist_map _ _
  rw [this]; exact h x y

/-- The function of the outer multiplier with the conjugate symbol, on the line `v = const`. -/
theorem exists_out (hδ : 0 < δ) {M : NNReal} {v : ℝ} (hv : v ∈ Ioo (-c) c) (h1 : ∀ ξ, ‖flat δ (wall c v) ξ‖ ≤ M) (h2 : LipschitzWith M (outer (wall c v) (flat δ (wall c v))))
    {ψ : ℝ → ℝ} (c1 : ContDiff ℝ ∞ ψ) (c2 : HasCompactSupport ψ) :
    IsMul (fun ξ => starRingEnd ℂ (outer (wall c v) (flat δ (wall c v)) ξ)) ψ fun U => (2 * Real.pi)⁻¹ * (mult (c ^ 2 - v ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re := by
  obtain ⟨b, i⟩ := fourier_test c1 c2
  have hM : ∀ ξ, ‖outer (wall c v) (flat δ (wall c v)) ξ‖ ≤ M := fun ξ => by
    unfold outer; split_ifs
    · exact h1 ξ
    · rw [norm_zero]; exact M.2
  obtain ⟨φ, m, e⟩ := exists_symbol (lip_conj h2).continuous.measurable (M := M) (fun ξ => by rw [RCLike.norm_conj]; exact hM ξ) (fun ξ => by rw [outer_neg]) b i
  have : φ = fun U => (2 * Real.pi)⁻¹ * (mult (c ^ 2 - v ^ 2) (mu δ) (fun U => (ψ U : ℂ)) U).re := by
    ext U; rw [← wall_sq hv]; exact outer_formula hδ (wall_pos hv).le i h2.continuous.measurable hM e U
  rwa [this] at m

/-- The integral of `1/(c - v)` diverges, so a continuous function that is small in the mean near `c` vanishes at `c`. -/
theorem trace_zero (hc : 0 < c) {D : ℝ → ℝ} (hD : ContinuousOn D (Icc (-c) c)) (h : ∫⁻ v in Ioo (-c) c, ENNReal.ofReal (D v ^ 2 * (wall c v ^ 3)⁻¹) < ⊤) : D c = 0 := by
  by_contra hne
  have hd : 0 < |D c| / 2 := by positivity
  have hcont : ContinuousWithinAt D (Icc (-c) c) c := hD c ⟨by linarith, le_rfl⟩
  have ev : ∀ᶠ v in 𝓝[Icc (-c) c] c, |D c| / 2 < |D v| := hcont.abs.eventually_const_lt (by linarith [abs_pos.mpr hne])
  obtain ⟨η, η0, hη⟩ := Metric.mem_nhdsWithin_iff.mp ev
  set a := max (c - η) 0 with ha
  have ac : a < c := max_lt (by linarith) hc
  have a0 : 0 ≤ a := le_max_right _ _
  have big : ∀ v ∈ Ioo a c, |D c| / 2 < |D v| := fun v hv => hη ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hv.1, hv.2, le_max_left (c - η) 0], by linarith [hv.1], hv.2.le⟩
  have I : IntegrableOn (fun v => (v - c)⁻¹) (Ioo a c) := by
    refine ⟨by fun_prop, ?_⟩
    have fin : ∫⁻ v in Ioo a c, ENNReal.ofReal (2 * c ^ 2 / (|D c| / 2) ^ 2) * ENNReal.ofReal (D v ^ 2 * (wall c v ^ 3)⁻¹) < ⊤ := by
      rw [lintegral_const_mul' _ _ (by simp)]
      exact ENNReal.mul_lt_top (by simp) ((lintegral_mono_set (Ioo_subset_Ioo_left (by linarith))).trans_lt h)
    refine (setLIntegral_mono' measurableSet_Ioo fun v hv => ?_).trans_lt fin
    have hv' : v ∈ Ioo (-c) c := ⟨by linarith [hv.1], hv.2⟩
    have w0 := wall_pos hv'
    have cv : 0 < c - v := by linarith [hv.2]
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), Real.norm_eq_abs, abs_inv, abs_sub_comm, abs_of_pos cv]
    refine ENNReal.ofReal_le_ofReal ?_
    have w3 : wall c v ^ 3 ≤ 2 * c ^ 2 * (c - v) := by
      have := wall_sq hv'
      have w1 := wall_le hc v
      have h5 : wall c v ^ 2 ≤ 2 * c * (c - v) := by nlinarith [hv.2]
      calc wall c v ^ 3 = wall c v * wall c v ^ 2 := by ring
        _ ≤ c * (2 * c * (c - v)) := by gcongr
        _ = _ := by ring
    have D2 : (|D c| / 2) ^ 2 ≤ D v ^ 2 := by rw [← sq_abs (D v)]; exact pow_le_pow_left₀ hd.le (big v hv).le 2
    calc (c - v)⁻¹ ≤ 2 * c ^ 2 * (wall c v ^ 3)⁻¹ := by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ cv]; linarith
      _ = 2 * c ^ 2 / (|D c| / 2) ^ 2 * ((|D c| / 2) ^ 2 * (wall c v ^ 3)⁻¹) := by field_simp
      _ ≤ _ := by gcongr
  have J : IntervalIntegrable (fun v => (v - c)⁻¹) volume a c := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ac.le]; exact I
  rcases intervalIntegrable_sub_inv_iff.mp J with h1 | h1
  · exact ac.ne h1
  · exact h1 right_mem_uIcc

end HalfStrip.FreeTail.Outer
