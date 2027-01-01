/-
The transform, part 7: products `η(y) b(t)` as vectors of `L²`, the derivative of a translated product, and the norms of finite sums over the frequencies.
-/
import WaveTransform.TransformTest
import ZeroWaves.WaveOvB

namespace WaveTransform.Vec

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves
open scoped ContDiff

variable {I : Set ℝ} {η b : ℝ → ℝ} {c d : ℝ}

theorem memLp (I : Set ℝ) (hη : Continuous η) (h0 : ∀ y, y ∉ Icc c d → η y = 0) (hb : Continuous b) : MemLp (fun p : ℝ × ℝ => η p.1 * b p.2) 2 (volume.restrict (cyl I)) := by
  have h1 : MemLp (fun p : ℝ × ℝ => η p.1 * b p.2) 2 (volume.restrict (univ ×ˢ Ioo 0 Real.pi)) := by
    have hm : MeasurableSet (Icc c d ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) := measurableSet_Icc.prod measurableSet_Ioo
    have hK : IsCompact (Icc c d ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
    have hc : Continuous fun p : ℝ × ℝ => η p.1 * b p.2 := by fun_prop
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    have hf : IsFiniteMeasure (volume.restrict (Icc c d ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ))) :=
      ⟨by simpa using (measure_mono (Set.prod_mono le_rfl Ioo_subset_Icc_self)).trans_lt hK.measure_lt_top⟩
    have h2 : MemLp (fun p : ℝ × ℝ => η p.1 * b p.2) 2 (volume.restrict (Icc c d ×ˢ Ioo 0 Real.pi)) := by
      refine MemLp.of_bound hc.aestronglyMeasurable C ?_
      filter_upwards [ae_restrict_mem hm] with p hp using hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
    refine MemLp.ae_eq ?_ (((memLp_indicator_iff_restrict hm.nullMeasurableSet).2 h2).restrict (univ ×ˢ Ioo 0 Real.pi))
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)] with p hp
    by_cases h : p.1 ∈ Icc c d
    · exact indicator_of_mem (show p ∈ Icc c d ×ˢ Ioo 0 Real.pi from ⟨h, hp.2⟩) _
    · rw [indicator_of_notMem fun h' => h h'.1, h0 _ h, zero_mul]
  exact h1.mono_measure (Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl)

open Classical in
/-- The vector `η(y) b(t)`. -/
noncomputable def vec (I : Set ℝ) (η b : ℝ → ℝ) : Cyl I :=
  if h : MemLp (fun p : ℝ × ℝ => η p.1 * b p.2) 2 (volume.restrict (cyl I)) then h.toLp _ else 0

theorem vec_ae (I : Set ℝ) (hη : Continuous η) (h0 : ∀ y, y ∉ Icc c d → η y = 0) (hb : Continuous b) : vec I η b =ᵐ[volume.restrict (cyl I)] fun p => η p.1 * b p.2 := by
  unfold vec
  rw [dite_eq_left (memLp I hη h0 hb)]
  exact MemLp.coeFn_toLp _

theorem norm_sq (z : Cyl I) : ‖z‖ ^ 2 = ∫ p in cyl I, z p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (.of_forall fun p => by simp [sq])

theorem norm_le (z : Cyl I) {K : Set (ℝ × ℝ)} (hK : MeasurableSet K) (hKv : volume K ≠ ⊤) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᵐ p ∂volume.restrict (cyl I), |z p| ≤ K.indicator (fun _ => C) p) : ‖z‖ ≤ C * √(volume.real K) := by
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [norm_sq, mul_pow, Real.sq_sqrt measureReal_nonneg]
  have hi : Integrable (K.indicator fun _ : ℝ × ℝ => C ^ 2) volume := (integrable_indicator_iff hK).2 (integrableOn_const hKv)
  calc _ ≤ ∫ p in cyl I, K.indicator (fun _ => C ^ 2) p := by
        refine integral_mono_ae (Lp.memLp z).integrable_sq hi.integrableOn ?_
        filter_upwards [h] with p hp
        by_cases h' : p ∈ K
        · rw [indicator_of_mem h'] at hp ⊢
          exact sq_le_sq' (abs_le.1 hp).1 (abs_le.1 hp).2
        · rw [indicator_of_notMem h'] at hp ⊢
          simp [abs_nonpos_iff.1 hp]
    _ ≤ ∫ p, K.indicator (fun _ => C ^ 2) p := setIntegral_le_integral hi (.of_forall fun p => indicator_nonneg (fun _ _ => sq_nonneg _) _)
    _ = _ := by rw [integral_indicator_const _ hK, smul_eq_mul, mul_comm]

theorem taylor (hη : ContDiff ℝ ∞ η) (h0 : ∀ y, y ∉ Icc c d → η y = 0) : ∃ M, 0 ≤ M ∧ ∀ x δ, |η (x + δ) - η x - δ * deriv η x| ≤ M * δ ^ 2 := by
  have hd : ContDiff ℝ ∞ (deriv η) := (contDiff_infty_iff_deriv.1 hη).2
  have hdd : Continuous (deriv (deriv η)) := (contDiff_infty_iff_deriv.1 hd).2.continuous
  have hs : HasCompactSupport η := HasCompactSupport.intro isCompact_Icc fun y hy => h0 y hy
  obtain ⟨M, hM⟩ := hdd.bounded_above_of_compact_support hs.deriv.deriv
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  refine ⟨M, hM0, fun x δ => ?_⟩
  have dη : ∀ y, HasDerivAt η (deriv η y) y := fun y => (hη.differentiable (by simp) y).hasDerivAt
  have l : ∀ y z, |deriv η y - deriv η z| ≤ M * |y - z| := fun y z => by
    simpa [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_deriv_le (fun u _ => hd.differentiable (by simp) u) (fun u _ => hM u) (mem_univ z) (mem_univ y)
  have hg : ∀ s, HasDerivAt (fun s => η (x + s) - η x - s * deriv η x) (deriv η (x + s) - deriv η x) s := fun s => by
    have := (((dη (x + s)).comp s ((hasDerivAt_id s).const_add x)).sub_const (η x)).sub ((hasDerivAt_id s).mul_const (deriv η x))
    simp only [mul_one, one_mul, id] at this
    exact this
  have := (convex_uIcc 0 δ).norm_image_sub_le_of_norm_hasDerivWithin_le (C := M * |δ|) (fun s _ => (hg s).hasDerivWithinAt) (fun s hs => ?_) left_mem_uIcc right_mem_uIcc
  · simp only [Real.norm_eq_abs, add_zero, sub_self, zero_mul, sub_zero] at this
    calc _ ≤ M * |δ| * |δ| := this
      _ = _ := by rw [mul_assoc, abs_mul_abs_self]; ring
  · rw [Real.norm_eq_abs]
    refine (l _ _).trans ?_
    rw [add_sub_cancel_left]
    have h1 : |s| ≤ |δ| := by simpa using abs_sub_left_of_mem_uIcc hs
    gcongr

/-- The derivative of a product that is translated with the speed `R`. -/
theorem deriv_vec (I : Set ℝ) (hη : ContDiff ℝ ∞ η) (h0 : ∀ y, y ∉ Icc c d → η y = 0) (hb : Continuous b) (R s : ℝ) :
    HasDerivAt (fun s => vec I (fun y => η (y - R * s)) b) (-R • vec I (fun y => deriv η (y - R * s)) b) s := by
  obtain ⟨M, hM, hT⟩ := taylor hη h0
  have hd : Continuous (deriv η) := (contDiff_infty_iff_deriv.1 hη).2.continuous
  have h0' : ∀ y, y ∉ Icc c d → deriv η y = 0 := fun y hy => by
    have : η =ᶠ[𝓝 y] fun _ => 0 := by filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with z hz using h0 z hz
    rw [this.deriv_eq, deriv_const]
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hb.continuousOn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 ⟨le_rfl, Real.pi_pos.le⟩)
  have a1 : ∀ s, vec I (fun y => η (y - R * s)) b =ᵐ[volume.restrict (cyl I)] fun p => η (p.1 - R * s) * b p.2 := fun s =>
    vec_ae (c := c + R * s) (d := d + R * s) I (hη.continuous.comp (by fun_prop)) (fun y hy => h0 _ fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩) hb
  have a2 : vec I (fun y => deriv η (y - R * s)) b =ᵐ[volume.restrict (cyl I)] fun p => deriv η (p.1 - R * s) * b p.2 :=
    vec_ae (c := c + R * s) (d := d + R * s) I (hd.comp (by fun_prop)) (fun y hy => h0' _ fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩) hb
  set K : Set (ℝ × ℝ) := Icc (c + R * s - |R|) (d + R * s + |R|) ×ˢ Icc 0 Real.pi
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  set L := M * R ^ 2 * B * √(volume.real K)
  have key : ∀ h : ℝ, |h| ≤ 1 → ‖vec I (fun y => η (y - R * (s + h))) b - vec I (fun y => η (y - R * s)) b - h • (-R • vec I (fun y => deriv η (y - R * s)) b)‖ ≤ L * |h| ^ 2 := by
    intro h hh
    refine (norm_le _ hK.measurableSet hK.measure_lt_top.ne (C := M * R ^ 2 * B * |h| ^ 2) (by positivity) ?_).trans (le_of_eq (by ring))
    have m : ∀ᵐ p ∂volume.restrict (cyl I), p.2 ∈ Ioo 0 Real.pi := by
      have : volume.restrict (cyl I) ≤ volume.restrict (univ ×ˢ Ioo 0 Real.pi) := Measure.restrict_mono (prod_mono (subset_univ _) le_rfl) le_rfl
      exact ae_mono this ((ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Ioo)).mono fun p hp => hp.2)
    filter_upwards [Lp.coeFn_sub (vec I (fun y => η (y - R * (s + h))) b - vec I (fun y => η (y - R * s)) b) (h • (-R • vec I (fun y => deriv η (y - R * s)) b)),
      Lp.coeFn_sub (vec I (fun y => η (y - R * (s + h))) b) (vec I (fun y => η (y - R * s)) b), Lp.coeFn_smul h (-R • vec I (fun y => deriv η (y - R * s)) b),
      Lp.coeFn_smul (-R) (vec I (fun y => deriv η (y - R * s)) b), a1 s, a1 (s + h), a2, m] with p e1 e2 e3 e4 e5 e6 e7 hp
    rw [e1, Pi.sub_apply, e2, Pi.sub_apply, e3, Pi.smul_apply, e4, Pi.smul_apply, e5, e6, e7, smul_eq_mul, smul_eq_mul]
    have e : η (p.1 - R * (s + h)) * b p.2 - η (p.1 - R * s) * b p.2 - h * (-R * (deriv η (p.1 - R * s) * b p.2)) =
        (η (p.1 - R * s + -(R * h)) - η (p.1 - R * s) - -(R * h) * deriv η (p.1 - R * s)) * b p.2 := by
      rw [show p.1 - R * (s + h) = p.1 - R * s + -(R * h) by ring]; ring
    have hRh : |R * h| ≤ |R| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hh
    rw [e]
    by_cases hp' : p ∈ K
    · rw [indicator_of_mem hp', abs_mul]
      calc _ ≤ M * (-(R * h)) ^ 2 * B := mul_le_mul (hT _ _) (hB _ (Ioo_subset_Icc_self hp)) (abs_nonneg _) (by positivity)
        _ = _ := by rw [sq_abs]; ring
    · rw [indicator_of_notMem hp']
      have hq : p.1 ∉ Icc (c + R * s - |R|) (d + R * s + |R|) := fun h' => hp' ⟨h', Ioo_subset_Icc_self hp⟩
      have g1 : p.1 - R * s ∉ Icc c d := fun h' => hq ⟨by linarith [h'.1, abs_nonneg R], by linarith [h'.2, abs_nonneg R]⟩
      have g2 : p.1 - R * s + -(R * h) ∉ Icc c d := fun h' => hq ⟨by linarith [h'.1, (abs_le.1 hRh).1], by linarith [h'.2, (abs_le.1 hRh).2]⟩
      rw [h0 _ g1, h0 _ g2, h0' _ g1]; simp
  rw [hasDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : ℝ => |h| ^ 2) (.of_bound L ?_) ?_
  · filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) one_pos] with h hh
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg |h|)]
    exact key h (by simpa using hh)
  · simp only [sq_abs]
    exact Asymptotics.isLittleO_pow_id one_lt_two

end WaveTransform.Vec
