/-
The forward half of "Completeness of Separation", the free wall `t = π`: the one-dimensional facts.
-/
import Mathlib

namespace Separation.Free

open MeasureTheory Set Filter Topology

/-- A smooth function on the line that is zero for `t ≤ π - δ`, one at `t = π`, and zero for `t ≥ π + 2`. -/
noncomputable def psi (δ t : ℝ) : ℝ := Real.smoothTransition ((t - (Real.pi - δ)) / δ) * Real.smoothTransition (Real.pi + 2 - t)

variable {δ t : ℝ}

lemma psi_smooth (δ : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (psi δ) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const δ)).mul (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

lemma psi_low (hδ : 0 < δ) (h : t ≤ Real.pi - δ) : psi δ t = 0 := by
  unfold psi; rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le), zero_mul]
lemma psi_high (h : Real.pi + 2 ≤ t) : psi δ t = 0 := by
  unfold psi; rw [Real.smoothTransition.zero_of_nonpos (x := Real.pi + 2 - t) (by linarith), mul_zero]
lemma psi_pi (hδ : 0 < δ) : psi δ Real.pi = 1 := by
  unfold psi
  rw [sub_sub_cancel, div_self hδ.ne', Real.smoothTransition.one, Real.smoothTransition.one_of_one_le (by linarith), one_mul]
lemma psi_mem (δ t : ℝ) : 0 ≤ psi δ t ∧ psi δ t ≤ 1 :=
  ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _), mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
lemma psi_deriv (hδ : 0 < δ) (h : t ≤ Real.pi) : 0 ≤ deriv (psi δ) t := by
  have e : psi δ =ᶠ[𝓝 t] fun t => Real.smoothTransition ((t - (Real.pi - δ)) / δ) := by
    filter_upwards [Iio_mem_nhds (show t < Real.pi + 1 by linarith)] with x hx
    unfold psi; rw [Real.smoothTransition.one_of_one_le (x := Real.pi + 2 - x) (by linarith [mem_Iio.1 hx]), mul_one]
  rw [e.deriv_eq]
  exact Monotone.deriv_nonneg fun x y hxy => Real.smoothTransition.monotone (by gcongr)

/-- The end value of `h` is zero, if `h' = k` in the weak sense with the free end. -/
theorem end_zero {h k : ℝ → ℝ} (hh : Continuous h) (hk : Continuous k) (H : ∀ δ, 0 < δ → δ < 1 → ∫ t in Ioo 0 Real.pi, (h t * deriv (psi δ) t + k t * psi δ t) = 0) : h Real.pi = 0 := by
  by_contra h0
  have hη : 0 < |h Real.pi| / 3 := by positivity
  set η := |h Real.pi| / 3 with hηd
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn hk.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 ⟨le_rfl, Real.pi_pos.le⟩)
  obtain ⟨δ₁, h1, h2⟩ := Metric.continuousAt_iff.1 (hh.continuousAt (x := Real.pi)) η hη
  set δ := min (min (δ₁ / 2) (1 / 2)) (η / (K + 1)) with hδd
  have hδ : 0 < δ := lt_min (lt_min (by positivity) (by norm_num)) (by positivity)
  have b1 : δ ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have b2 : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have b3 : K * δ ≤ η := by
    have : δ * (K + 1) ≤ η := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  have hpi := Real.pi_gt_three
  have H1 := H δ hδ (by linarith)
  have cd : Continuous (deriv (psi δ)) := (psi_smooth δ).continuous_deriv (by simp)
  have cp : Continuous (psi δ) := (psi_smooth δ).continuous
  have z : ∀ t ∈ Ioo 0 Real.pi \ Ioo (Real.pi - δ) Real.pi, h t * deriv (psi δ) t + k t * psi δ t = 0 := fun t ht => by
    have hle : t ≤ Real.pi - δ := by by_contra hc; exact ht.2 ⟨not_le.1 hc, ht.1.2⟩
    have e : deriv (psi δ) t = 0 := by
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun x => ?_)
      rw [psi_low hδ hle]; exact (psi_mem δ x).1
    rw [e, psi_low hδ hle]; ring
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioo (Ioo_subset_Ioo_left (by linarith)) z, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)] at H1
  have f1 : ∫ t in (Real.pi - δ)..Real.pi, deriv (psi δ) t = 1 := by
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => ((psi_smooth δ).differentiable (by simp)) x) (cd.intervalIntegrable _ _), psi_pi hδ, psi_low hδ le_rfl, sub_zero]
  have f2 : ∫ t in (Real.pi - δ)..Real.pi, ((h Real.pi - h t) * deriv (psi δ) t - k t * psi δ t) = h Real.pi := by
    have e : (fun t => (h Real.pi - h t) * deriv (psi δ) t - k t * psi δ t) = fun t => h Real.pi * deriv (psi δ) t - (h t * deriv (psi δ) t + k t * psi δ t) := by funext t; ring
    have c1 : Continuous fun t => h Real.pi * deriv (psi δ) t := continuous_const.mul cd
    have c2 : Continuous fun t => h t * deriv (psi δ) t + k t * psi δ t := (hh.mul cd).add (hk.mul cp)
    rw [e, intervalIntegral.integral_sub (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), H1, intervalIntegral.integral_const_mul, f1]; ring
  have f3 : ‖∫ t in (Real.pi - δ)..Real.pi, ((h Real.pi - h t) * deriv (psi δ) t - k t * psi δ t)‖ ≤ ∫ t in (Real.pi - δ)..Real.pi, (η * deriv (psi δ) t + K) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) (ae_of_all _ fun t ht => ?_) (((continuous_const.mul cd).add continuous_const).intervalIntegrable _ _)
    have d1 := psi_deriv hδ ht.2
    have d2 := h2 (x := t) (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    rw [Real.dist_eq, abs_sub_comm] at d2
    have d3 := hK t ⟨by linarith [ht.1], ht.2⟩
    have d4 := psi_mem δ t
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul, Real.norm_of_nonneg d1]; exact mul_le_mul_of_nonneg_right d2.le d1
    · rw [norm_mul, Real.norm_of_nonneg d4.1]; exact (mul_le_mul d3 d4.2 d4.1 hK0).trans (mul_one K).le
  have c1 : Continuous fun t => η * deriv (psi δ) t := continuous_const.mul cd
  have c2 : Continuous fun _ : ℝ => K := continuous_const
  rw [f2, intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _), intervalIntegral.integral_const_mul, f1,
    intervalIntegral.integral_const, Real.norm_eq_abs, sub_sub_cancel, smul_eq_mul] at f3
  have : |h Real.pi| = 3 * η := by rw [hηd]; ring
  linarith

/-- A product with a function whose support stays inside the half-line. -/
lemma cut_cont {X : Type*} [TopologicalSpace X] {a : ℝ → ℝ} (ha : Continuous a) (hs : tsupport a ⊆ Ioi 0) {π : X → ℝ} (hπ : Continuous π) {v : X → ℝ} (hv : ContinuousOn v (π ⁻¹' Ioi 0)) :
    Continuous fun p => a (π p) * v p := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  by_cases hp : π p ∈ tsupport a
  · exact (ha.comp hπ).continuousAt.mul (hv.continuousAt ((isOpen_Ioi.preimage hπ).mem_nhds (hs hp)))
  · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [((isClosed_tsupport a).isOpen_compl.preimage hπ).mem_nhds hp] with q hq
    rw [image_eq_zero_of_notMem_tsupport hq, zero_mul]

/-- A function with weak derivative zero on the half-line is constant. -/
theorem const_of_weak {g : ℝ → ℝ} (hg : ContDiffOn ℝ 1 g (Ioi 0)) (H : ∀ a : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) a → HasCompactSupport a → tsupport a ⊆ Ioi 0 → ∫ s, deriv a s * g s = 0) :
    ∃ κ, ∀ s ∈ Ioi (0 : ℝ), g s = κ := by
  have cg' := hg.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl
  have hd := hg.differentiableOn one_ne_zero
  have h1 : ∀ᵐ s, s ∈ Ioi (0 : ℝ) → deriv g s = 0 := by
    refine isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (cg'.locallyIntegrableOn measurableSet_Ioi) fun a a1 a2 a3 => ?_
    have a1' : ContDiff ℝ (⊤ : ℕ∞) a := a1
    have ts : tsupport (deriv a) ⊆ tsupport a := closure_minimal support_deriv_subset (isClosed_tsupport a)
    have ca' : Continuous (deriv a) := a1'.continuous_deriv (by simp)
    have i1 : Integrable fun s => deriv a s * g s := (cut_cont ca' (ts.trans a3) continuous_id hg.continuousOn).integrable_of_hasCompactSupport (a2.deriv.mul_right)
    have i2 : Integrable fun s => a s * deriv g s := (cut_cont a1'.continuous a3 continuous_id cg').integrable_of_hasCompactSupport a2.mul_right
    have i3 : Integrable fun s => a s * g s := (cut_cont a1'.continuous a3 continuous_id hg.continuousOn).integrable_of_hasCompactSupport a2.mul_right
    have := integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := a) (u' := deriv g) (v' := deriv a)
      (fun x hx => (hd.differentiableAt (isOpen_Ioi.mem_nhds (a3 hx))).hasDerivAt) (fun x _ => ((a1'.differentiable (by simp)) x).hasDerivAt)
      (i1.congr (Eventually.of_forall fun s => mul_comm _ _)) (i2.congr (Eventually.of_forall fun s => mul_comm _ _)) (i3.congr (Eventually.of_forall fun s => mul_comm _ _))
    have h0 := H a a1' a2 a3
    simp only [mul_comm (deriv a _)] at h0
    rw [h0] at this
    simp only [smul_eq_mul, mul_comm (a _)]
    linarith
  have h2 : EqOn (deriv g) (fun _ => 0) (Ioi 0) := Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' measurableSet_Ioi).2 h1) isOpen_Ioi cg' continuousOn_const
  exact isOpen_Ioi.exists_is_const_of_deriv_eq_zero isPreconnected_Ioi hd h2

end Separation.Free
