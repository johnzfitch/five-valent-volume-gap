/-
The left end, part 7: the squared norms of the slices of `F`, `F_t` and `H F`, their relations and their derivatives in `s`.
-/
import FreeEnd.LeftEndGron

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal ContDiff

/-- The squared norm of a slice. -/
noncomputable def nsq (k : ℝ × ℝ → ℝ) (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..Real.pi, k (s, t) ^ 2

theorem nsq_nonneg (k : ℝ × ℝ → ℝ) (s : ℝ) : 0 ≤ nsq k s := intervalIntegral.integral_nonneg Real.pi_pos.le fun _ _ => sq_nonneg _

theorem nsq_int {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k closedStrip) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    IntegrableOn (nsq k) (Icc a b) ∧ ∫ s in a..b, nsq k s = ∫ p in Ioc a b ×ˢ Ioc 0 Real.pi, k p ^ 2 := by
  have h1 : IntegrableOn (fun p => k p ^ 2) (Ioc a b ×ˢ Ioc 0 Real.pi) := integrableOn_strip (S := b) (hk.pow 2)
    (prod_mono (fun x hx => ⟨ha.trans hx.1.le, hx.2⟩) Ioc_subset_Icc_self)
  have e : volume.restrict (Ioc a b ×ˢ Ioc 0 Real.pi) = (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc 0 Real.pi)) := by rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn, e] at h1
  have e2 : nsq k = fun s => ∫ t in Ioc 0 Real.pi, k (s, t) ^ 2 := funext fun s => intervalIntegral.integral_of_le Real.pi_pos.le
  rw [e, integral_prod _ h1, intervalIntegral.integral_of_le hab, integrableOn_Icc_iff_integrableOn_Ioc (by simp), e2]
  exact ⟨h1.integral_prod_left, rfl⟩

variable {F : ℝ × ℝ → ℝ}

theorem slice_cont {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k closedStrip) {s : ℝ} (hs : 0 ≤ s) : ContinuousOn (fun t => k (s, t)) (Icc 0 Real.pi) :=
  hk.comp (by fun_prop : Continuous fun t : ℝ => ((s, t) : ℝ × ℝ)).continuousOn fun _ ht => ⟨hs, ht⟩

theorem slice_ii {k : ℝ × ℝ → ℝ} (hk : ContinuousOn k closedStrip) {s : ℝ} (hs : 0 ≤ s) : IntervalIntegrable (fun t => k (s, t)) volume 0 Real.pi :=
  ((slice_cont hk hs).mono (by rw [uIcc_of_le Real.pi_pos.le])).intervalIntegrable

/-- Hölder continuity in `t`. -/
theorem hoelder (hF : ContDiff ℝ ∞ F) (s : ℝ) {a b : ℝ} (ha : a ∈ Icc 0 Real.pi) (hb : b ∈ Icc 0 Real.pi) :
    (F (s, b) - F (s, a)) ^ 2 ≤ |b - a| * nsq (ft F) s := by
  wlog hab : a ≤ b generalizing a b
  · rw [← neg_sub, neg_sq, abs_sub_comm]; exact this hb ha (le_of_not_ge hab)
  have hc : Continuous fun t => ft F (s, t) := by have := (ft_smooth hF).continuous; fun_prop
  have h1 := sq_integral_le hab (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self) ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  rw [← intervalIntegral.integral_of_le hab, f_sub hF] at h1
  rw [abs_of_nonneg (sub_nonneg.2 hab)]
  refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.2 hab))
  rw [nsq, intervalIntegral.integral_of_le Real.pi_pos.le]
  exact setIntegral_mono_set ((hc.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self) (.of_forall fun _ => sq_nonneg _)
    (Ioc_subset_Ioc ha.1 hb.2).eventuallyLE

theorem sq_le_ft (hF : ContDiff ℝ ∞ F) (h0' : ∀ s, 0 ≤ s → F (s, 0) = 0) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi) :
    F (s, t) ^ 2 ≤ Real.pi * nsq (ft F) s := by
  have h1 := hoelder hF s ⟨le_rfl, Real.pi_pos.le⟩ ht
  rw [h0' s hs, sub_zero, sub_zero, abs_of_nonneg ht.1] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right ht.2 (nsq_nonneg _ _))

/-- A value is bounded by the two norms of the slice. -/
theorem sq_le_avg (hF : ContDiff ℝ ∞ F) (s : ℝ) {t δ : ℝ} (ht : t ∈ Icc 0 Real.pi) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    F (s, t) ^ 2 ≤ 2 * δ * nsq (ft F) s + 2 / δ * nsq F s := by
  have hpi := Real.pi_gt_three
  set a := min t (Real.pi - δ) with ha
  have a1 : a ≤ t := min_le_left _ _
  have a2 : a ≤ Real.pi - δ := min_le_right _ _
  have a0 : 0 ≤ a := le_min ht.1 (by linarith)
  have a3 : t ≤ a + δ := by
    rcases min_choice t (Real.pi - δ) with h | h <;> rw [ha, h] <;> linarith [ht.2]
  have hc : Continuous fun x => F (s, x) := by have := hF.continuous; fun_prop
  have h1 : ∀ x ∈ Icc a (a + δ), F (s, t) ^ 2 ≤ 2 * δ * nsq (ft F) s + 2 * F (s, x) ^ 2 := fun x hx => by
    have h2 := hoelder hF s (a := x) (b := t) ⟨a0.trans hx.1, by linarith [hx.2]⟩ ht
    have h3 : |t - x| ≤ δ := abs_le.2 ⟨by linarith [hx.2], by linarith [hx.1]⟩
    have h4 := h2.trans (mul_le_mul_of_nonneg_right h3 (nsq_nonneg _ _))
    nlinarith [sq_nonneg (F (s, t) - 2 * F (s, x))]
  have h2 := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ a + δ) intervalIntegrable_const
    ((by fun_prop : Continuous fun x => 2 * δ * nsq (ft F) s + 2 * F (s, x) ^ 2).intervalIntegrable _ _) h1
  rw [intervalIntegral.integral_const, intervalIntegral.integral_add intervalIntegrable_const ((by fun_prop : Continuous fun x => 2 * F (s, x) ^ 2).intervalIntegrable _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, add_sub_cancel_left, smul_eq_mul, smul_eq_mul] at h2
  have h3 : ∫ x in a..(a + δ), F (s, x) ^ 2 ≤ nsq F s := intervalIntegral.integral_mono_interval a0 (by linarith) (by linarith)
    (.of_forall fun x => sq_nonneg _) ((hc.pow 2).intervalIntegrable _ _)
  have e : 2 * δ * nsq (ft F) s + 2 / δ * nsq F s = (δ * (2 * δ * nsq (ft F) s) + 2 * nsq F s) / δ := by field_simp
  rw [e, le_div_iff₀ hδ]
  linarith

theorem hasDerivAt_nsq_ft (hF : ContDiff ℝ ∞ F) (s : ℝ) :
    HasDerivAt (nsq (ft F)) (∫ t in (0 : ℝ)..Real.pi, 2 * ft F (s, t) * mx F (s, t)) s := by
  have h1 := (ft_smooth hF).continuous
  have h2 := (mx_smooth hF).continuous
  exact hasDerivAt_param (k := fun p => ft F p ^ 2) (k' := fun p => 2 * ft F p * mx F p) (by fun_prop) (by fun_prop) (fun s t => by
    exact ((hasDerivAt_mx hF s t).pow 2).congr_deriv (by simp)) _ _ _

/-- The derivative in `s`. -/
noncomputable def fs (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := fderiv ℝ F p (1, 0)

theorem fs_cont (hF : ContDiff ℝ ∞ F) : Continuous (fs F) := ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous

theorem hasDerivAt_fs (hF : ContDiff ℝ ∞ F) (s t : ℝ) : HasDerivAt (fun x => F (x, t)) (fs F (s, t)) s := by
  have h1 := (hF.differentiable (by simp) (s, t)).hasFDerivAt
  have h2 : HasDerivAt (fun x : ℝ => ((x, t) : ℝ × ℝ)) (1, 0) s := (hasDerivAt_id _).prodMk (hasDerivAt_const _ _)
  exact h1.comp_hasDerivAt (x := s) (f := fun x : ℝ => ((x, t) : ℝ × ℝ)) h2

theorem fs_eq (hF : ContDiff ℝ ∞ F) (h0' : ∀ s, 0 ≤ s → F (s, 0) = 0) {s : ℝ} (hs : 0 < s) (t : ℝ) : fs F (s, t) = ∫ b in (0 : ℝ)..t, mx F (s, b) := by
  have h1 := hasDerivAt_param (ft_smooth hF).continuous (mx_smooth hF).continuous (fun s t => hasDerivAt_mx hF s t) 0 t s
  refine (hasDerivAt_fs hF s t).unique (h1.congr_of_eventuallyEq ?_)
  filter_upwards [Ioi_mem_nhds hs] with x hx
  rw [f_sub hF, h0' x (le_of_lt hx), sub_zero]

theorem hasDerivAt_nsq (hF : ContDiff ℝ ∞ F) (s : ℝ) : HasDerivAt (nsq F) (∫ t in (0 : ℝ)..Real.pi, 2 * F (s, t) * fs F (s, t)) s := by
  have h1 := hF.continuous
  have h2 := fs_cont hF
  exact hasDerivAt_param (k := fun p => F p ^ 2) (k' := fun p => 2 * F p * fs F p) (by fun_prop) (by fun_prop) (fun s t => by
    exact ((hasDerivAt_fs hF s t).pow 2).congr_deriv (by simp)) _ _ _

end FreeEnd.LeftEnd
