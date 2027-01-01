/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the weight `sin(θ/2)^(s-1)` on `[0, 2π]` and the derivative under the
integral sign.
-/
import HearingSpins.PermTrace

namespace HearingSpins.Perm

open Complex Filter Topology Set MeasureTheory PhaseRule PhaseRule.Connection

/-- The weight. -/
noncomputable def wt (s θ : ℝ) : ℝ := Real.sin (θ / 2) ^ (s - 1)

theorem sin_nonneg' {θ : ℝ} (h : θ ∈ Icc 0 (2 * Real.pi)) : 0 ≤ Real.sin (θ / 2) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [h.1]) (by linarith [h.2])

theorem sin_pos' {θ : ℝ} (h : θ ∈ Ioo 0 (2 * Real.pi)) : 0 < Real.sin (θ / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [h.1]) (by linarith [h.2])

theorem wt_meas (s : ℝ) : Measurable (wt s) := (Real.measurable_sin.comp (measurable_id.div_const 2)).pow_const _

theorem wt_int_half {s : ℝ} (hs : 0 < s) : IntervalIntegrable (wt s) volume 0 Real.pi := by
  have hπ := Real.pi_pos
  have h1 : IntervalIntegrable (fun θ : ℝ => (1 / Real.pi) ^ (s - 1) * θ ^ (s - 1) + 1) volume 0 Real.pi :=
    ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _).add intervalIntegrable_const
  refine h1.mono_fun (wt_meas s).aestronglyMeasurable ?_
  rw [uIoc_of_le hπ.le]
  refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ => ?_)
  have h2 : 1 / Real.pi * θ ≤ Real.sin (θ / 2) := by
    have := Real.mul_le_sin (x := θ / 2) (by linarith [hθ.1]) (by linarith [hθ.2])
    calc _ = 2 / Real.pi * (θ / 2) := by ring
      _ ≤ _ := this
  have h3 : 0 < 1 / Real.pi * θ := mul_pos (by positivity) hθ.1
  have h4 : 0 < Real.sin (θ / 2) := h3.trans_le h2
  have h5 : 0 ≤ (1 / Real.pi) ^ (s - 1) * θ ^ (s - 1) := mul_nonneg (by positivity) (Real.rpow_nonneg hθ.1.le _)
  beta_reduce
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (a := wt s θ) (Real.rpow_nonneg h4.le _), abs_of_nonneg (by linarith)]
  rw [← Real.mul_rpow (by positivity) hθ.1.le] at h5 ⊢
  rcases le_total s 1 with h | h
  · have := Real.rpow_le_rpow_of_nonpos h3 h2 (by linarith : s - 1 ≤ 0)
    unfold wt; linarith
  · have := Real.rpow_le_one h4.le (Real.sin_le_one _) (by linarith : 0 ≤ s - 1)
    unfold wt; linarith

theorem wt_int {s : ℝ} (hs : 0 < s) : IntervalIntegrable (wt s) volume 0 (2 * Real.pi) := by
  have h1 := wt_int_half hs
  have h2 := h1.comp_sub_left (2 * Real.pi)
  have e : (fun x => wt s (2 * Real.pi - x)) = wt s := by
    funext x; unfold wt; rw [show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
  rw [e, show 2 * Real.pi - 0 = 2 * Real.pi by ring, show 2 * Real.pi - Real.pi = Real.pi by ring] at h2
  exact h1.trans h2.symm

/-- The weighted integral. -/
noncomputable def wi (s : ℝ) (g : ℝ → ℂ) : ℂ := ∫ θ in (0 : ℝ)..2 * Real.pi, (wt s θ : ℂ) * g θ

theorem wi_int {s : ℝ} (hs : 0 < s) {g : ℝ → ℂ} (hg : Continuous g) : IntervalIntegrable (fun θ => (wt s θ : ℂ) * g θ) volume 0 (2 * Real.pi) :=
  IntervalIntegrable.mul_continuousOn (f := fun θ => (wt s θ : ℂ)) ⟨(wt_int hs).1.ofReal, (wt_int hs).2.ofReal⟩ hg.continuousOn

/-- A family of functions of `θ` that is continuous jointly with the point of the right half-plane. -/
def JC (G : ℂ → ℝ → ℂ) : Prop := ContinuousOn (fun q : ℂ × ℝ => G q.1 q.2) (RH ×ˢ univ)

theorem JC.at {G : ℂ → ℝ → ℂ} (h : JC G) {w : ℂ} (hw : w ∈ RH) : Continuous (G w) :=
  ContinuousOn.comp_continuous (f := fun θ : ℝ => (w, θ)) h (by fun_prop) fun _ => ⟨hw, mem_univ _⟩

/-- The derivative under the integral. -/
theorem wi_deriv {s : ℝ} (hs : 0 < s) {G G' : ℂ → ℝ → ℂ} (h : JC G) (h' : JC G') (hd : ∀ w ∈ RH, ∀ θ, HasDerivAt (fun w => G w θ) (G' w θ) w) {w : ℂ} (hw : w ∈ RH) :
    HasDerivAt (fun w => wi s (G w)) (wi s (G' w)) w := by
  obtain ⟨ε, hε, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (isOpen_RH.mem_nhds hw)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall w ε).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).exists_bound_of_continuousOn
    (h'.mono (prod_mono hb (subset_univ _)))
  have hπ : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun w θ => (wt s θ : ℂ) * G w θ) (F' := fun w θ => (wt s θ : ℂ) * G' w θ)
    (bound := fun θ => |wt s θ| * M) (Metric.closedBall_mem_nhds w hε) ?_ (wi_int hs (h.at hw)) (wi_int hs (h'.at hw)).def'.aestronglyMeasurable ?_
    ((wt_int hs).abs.mul_const M) ?_).2
  · filter_upwards [isOpen_RH.mem_nhds hw] with z hz using (wi_int hs (h.at hz)).def'.aestronglyMeasurable
  · refine Eventually.of_forall fun θ hθ z hz => ?_
    rw [uIoc_of_le hπ] at hθ
    rw [norm_mul, norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hM (z, θ) ⟨hz, Ioc_subset_Icc_self hθ⟩) (abs_nonneg _)
  · exact Eventually.of_forall fun θ _ z hz => (hd z (hb hz) θ).const_mul _

end HearingSpins.Perm
