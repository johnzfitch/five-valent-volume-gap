/-
Members of the domain that vanish near the two corners ("Four Outer Spins at Fixed Differences", Lemma 4.1): the mixed derivative is square
integrable on bounded strips, a smooth cutoff in `s` keeps the pair in the domain, and with support in bounded `s` the pair is a graph limit
of test functions.
-/
import HalfStrip.RegularGraph

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {m n lam c : ℝ} {closed : Prop}

/-- A continuous function that is zero almost everywhere in a part of the strip cut out by an open set is zero there. -/
theorem eq_zero_of_ae {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) {U : Set (ℝ × ℝ)} (hU : IsOpen U)
    (h : ∀ᵐ p ∂volume.restrict strip, p ∈ U → F p = 0) : ∀ p ∈ closedStrip, p ∈ U → F p = 0 := by
  have ho : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have h1 : EqOn F (fun _ => 0) (strip ∩ U) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ (ho.inter hU) (hF.mono (inter_subset_left.trans strip_subset_closedStrip))
      continuousOn_const
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left h, ae_restrict_mem (ho.inter hU).measurableSet] with p h1 h2
    exact h1 h2.2
  have hcl : closure strip = closedStrip := by rw [strip, closure_prod_eq, closure_Ioi, closure_Ioo Real.pi_pos.ne]; rfl
  exact fun p hp hpU => h1.of_subset_closure (t := closedStrip ∩ U) (hF.mono inter_subset_left) continuousOn_const
    (inter_subset_inter_left _ strip_subset_closedStrip)
    (fun x hx => by rw [inter_comm]; exact hU.inter_closure ⟨hx.2, hcl ▸ hx.1⟩) ⟨hp, hpU⟩

theorem isOpen_corners (r : ℝ) : IsOpen {p : ℝ × ℝ | dist p (0, 0) < r ∨ dist p (0, Real.pi) < r} :=
  (isOpen_lt (f := fun p : ℝ × ℝ => dist p (0, 0)) (by fun_prop) continuous_const).union
    (isOpen_lt (f := fun p : ℝ × ℝ => dist p (0, Real.pi)) (by fun_prop) continuous_const)

/-- Away from the corners the mixed derivative is square integrable on bounded strips. -/
theorem memLp_mixed {q : H × H} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → F p = 0) (S : ℝ) :
    MemLp (fun p => (q.2 p - potential m n lam c p * F p) / 2) 2 (volume.restrict (box S Real.pi)) := by
  obtain ⟨C, hC0, hC⟩ := exists_potential_bound m n lam c S hr
  obtain ⟨M, hM0, hM⟩ := exists_bound hF S
  have hG : MemLp (fun p => q.2 p) 2 (volume.restrict (box S Real.pi)) := (Lp.memLp q.2).mono_measure (restrict_box_le S)
  have hV : MemLp (fun p => potential m n lam c p * F p) 2 (volume.restrict (box S Real.pi)) := by
    refine MemLp.of_bound ((measurable_potential m n lam c).aestronglyMeasurable.mul (ContinuousOn.aesm_box hF S)) (C * M)
      ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h : dist p (0, 0) < r ∨ dist p (0, Real.pi) < r
    · rw [h0 p (box_subset_closedStrip S hp) h, abs_zero, mul_zero]; positivity
    · rw [not_or, not_lt, not_lt] at h
      exact mul_le_mul (hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩ h.1 h.2) (hM p hp) (abs_nonneg _) hC0
  simp only [div_eq_mul_inv]
  exact (hG.sub hV).mul_const _

theorem dprim_of_domain {q : H × H} {F : ℝ × ℝ → ℝ} (h : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi →
      IntegrableOn (fun p => q.2 p - potential m n lam c p * F p) (Ioc 0 s ×ˢ Ioc 0 t) ∧
        F (s, t) = 1 / 2 * ∫ p in Ioc 0 s ×ˢ Ioc 0 t, (q.2 p - potential m n lam c p * F p)) {s t : ℝ} (hs : 0 ≤ s)
    (ht : t ∈ Icc 0 Real.pi) : F (s, t) = dprim (fun p => (q.2 p - potential m n lam c p * F p) / 2) (s, t) := by
  rw [(h s t hs ht).2, ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun p => by ring)

/-- The cutoff in `s` of a pair of the domain with a locally square integrable mixed derivative. -/
theorem cut_domain {q : H × H} {F : ℝ × ℝ → ℝ} (h1 : ContinuousOn F closedStrip) (h2 : q.1 =ᵐ[volume.restrict strip] F)
    (h3 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) (h4 : ∀ s, 0 ≤ s → F (s, 0) = 0) (h4' : closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0)
    (h5 : ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ p ∈ closedStrip, (dist p (0, 0) ≤ 1 → |F p| ≤ C * dist p (0, 0) ^ α) ∧
      (dist p (0, Real.pi) ≤ 1 → |F p| ≤ C * dist p (0, Real.pi) ^ α))
    (h6 : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi →
      IntegrableOn (fun p => q.2 p - potential m n lam c p * F p) (Ioc 0 s ×ˢ Ioc 0 t) ∧
        F (s, t) = 1 / 2 * ∫ p in Ioc 0 s ×ˢ Ioc 0 t, (q.2 p - potential m n lam c p * F p))
    (hL : ∀ S, MemLp (fun p => (q.2 p - potential m n lam c p * F p) / 2) 2 (volume.restrict (box S Real.pi))) {a : ℝ} (ha : 0 ≤ a) :
    ∃ q₁ : H × H, InDomain m n lam c closed q₁ ∧ q₁.1 =ᵐ[volume.restrict strip] fun p => cutoff a p.1 * F p := by
  set V := potential m n lam c
  set h : ℝ × ℝ → ℝ := fun p => (q.2 p - V p * F p) / 2 with hh
  have hχ : ContDiff ℝ 1 (cutoff a) := contDiff_cutoff a (n := 1)
  have hd : Continuous (deriv (cutoff a)) := hχ.continuous_deriv le_rfl
  have hF : MemLp F 2 (volume.restrict strip) := (Lp.memLp q.1).ae_eq h2
  have hm1 : MemLp (fun p => cutoff a p.1 * F p) 2 (volume.restrict strip) :=
    memLp_two_of_bound hF (hχ.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => abs_cutoff_le a p.1)
  have hm2 : MemLp (fun p => cutoff a p.1 * q.2 p) 2 (volume.restrict strip) :=
    memLp_two_of_bound (Lp.memLp q.2) (hχ.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => abs_cutoff_le a p.1)
  have hm3 : MemLp (fun p => deriv (cutoff a) p.1 * sprim h p) 2 (volume.restrict strip) :=
    memLp_strip (S := a + 1) (memLp_fst_mul hd (memLp_sprim (by linarith) (hL _)))
      fun p hp => by rw [deriv_cutoff_zero hp, zero_mul]
  have hm4 := hm2.add (hm3.const_mul 2)
  refine ⟨(hm1.toLp _, hm4.toLp _), ⟨fun p => cutoff a p.1 * F p, (hχ.continuous.comp continuous_fst).continuousOn.mul h1, hm1.coeFn_toLp,
    fun t ht => by simp only [h3 t ht, mul_zero], fun s hs => by simp only [h4 s hs, mul_zero],
    fun hc s hs => by simp only [h4' hc s hs, mul_zero], ?_, fun s t hs ht => ?_⟩, hm1.coeFn_toLp⟩
  · obtain ⟨α, hα, C, hC⟩ := h5
    have : ∀ p, |cutoff a p.1 * F p| ≤ |F p| := fun p => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoff_le a p.1)
    exact ⟨α, hα, C, fun p hp => ⟨fun h => (this p).trans ((hC p hp).1 h), fun h => (this p).trans ((hC p hp).2 h)⟩⟩
  · have hle := (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht.2) le_rfl).trans (restrict_box_le s)
    have hLt : MemLp h 2 (volume.restrict (box s t)) := (hL s).mono_measure (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl)
    have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), 2 * (cutoff a p.1 * h p + deriv (cutoff a) p.1 * sprim h p) =
        hm4.toLp _ p - V p * (cutoff a p.1 * F p) := by
      filter_upwards [ae_mono hle hm4.coeFn_toLp] with p hp
      rw [hp]; simp only [hh, Pi.add_apply]; ring
    have hi : IntegrableOn (fun p => 2 * (cutoff a p.1 * h p + deriv (cutoff a) p.1 * sprim h p)) (box s t) :=
      (((memLp_fst_mul hχ.continuous hLt).add (memLp_fst_mul hd (memLp_sprim hs hLt))).integrable one_le_two).const_mul 2
    refine ⟨hi.congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_const_mul]
    have e1 := dprim_cutoff hχ hs hLt
    rw [show ∫ p in Ioc 0 s ×ˢ Ioc 0 t, (cutoff a p.1 * h p + deriv (cutoff a) p.1 * sprim h p) = cutoff a s * dprim h (s, t) from e1]
    change cutoff a s * F (s, t) = _
    rw [dprim_of_domain h6 hs ht]; ring

/-- A smooth function that is `1` up to `ρ` and `0` from `2 ρ` on. -/
noncomputable def dec (ρ x : ℝ) : ℝ := Real.smoothTransition (2 - x / ρ)

theorem contDiff_dec (ρ : ℝ) {k : ℕ∞} : ContDiff ℝ k (dec ρ) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.div_const _))

theorem dec_one {ρ x : ℝ} (hρ : 0 < ρ) (h : x ≤ ρ) : dec ρ x = 1 :=
  Real.smoothTransition.one_of_one_le (by have := (div_le_one hρ).2 h; linarith)

theorem dec_zero {ρ x : ℝ} (hρ : 0 < ρ) (h : 2 * ρ ≤ x) : dec ρ x = 0 :=
  Real.smoothTransition.zero_of_nonpos (by have := (le_div_iff₀ hρ).2 h; linarith)

theorem dist_corner_lt {p : ℝ × ℝ} {x r : ℝ} : dist p (0, x) < r ↔ |p.1| < r ∧ |p.2 - x| < r := by
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero]

/-- A weight `α(s) - φ(s) ψ(t)` that vanishes near the corners and is `α(s)` outside of the `r`-neighbourhoods of the corners. -/
theorem exists_weight {r : ℝ} (hr : 0 < r) : ∃ φ ψ : ℝ → ℝ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ (∀ s, 1 ≤ s → φ s = 0) ∧
    (∃ ρ > 0, ρ ≤ 1 ∧ ∀ p ∈ closedStrip, (dist p (0, 0) < ρ ∨ dist p (0, Real.pi) < ρ) → φ p.1 * ψ p.2 = 1) ∧
    ∀ p ∈ closedStrip, φ p.1 * ψ p.2 = 0 ∨ dist p (0, 0) < r ∨ dist p (0, Real.pi) < r := by
  set ρ := min r 1 / 4 with hρd
  have hρ : 0 < ρ := by have := lt_min hr one_pos; positivity
  have h1 : 4 * ρ ≤ r := by have := min_le_left r 1; linarith
  have h2 : 4 * ρ ≤ 1 := by have := min_le_right r 1; linarith
  have hpi := Real.pi_gt_three
  refine ⟨dec ρ, fun t => dec ρ t + dec ρ (Real.pi - t), contDiff_dec ρ (k := ⊤),
    (contDiff_dec ρ (k := ⊤)).add ((contDiff_dec ρ (k := ⊤)).comp (contDiff_const.sub contDiff_id)),
    fun s hs => dec_zero hρ (by linarith), ⟨ρ, hρ, by linarith, fun p hp h => ?_⟩, fun p hp => ?_⟩
  · simp only
    rcases h with h | h
    · obtain ⟨a1, a2⟩ := dist_corner_lt.1 h
      rw [abs_lt] at a1 a2
      rw [dec_one hρ a1.2.le, dec_one hρ (by linarith : p.2 ≤ ρ), dec_zero hρ (by linarith)]; norm_num
    · obtain ⟨a1, a2⟩ := dist_corner_lt.1 h
      rw [abs_lt] at a1 a2
      rw [dec_one hρ a1.2.le, dec_one hρ (by linarith : Real.pi - p.2 ≤ ρ), dec_zero hρ (by linarith)]; norm_num
  · have hp1 : 0 ≤ p.1 := hp.1
    have hp2 : 0 ≤ p.2 ∧ p.2 ≤ Real.pi := hp.2
    rcases le_or_gt (2 * ρ) p.1 with h | h
    · left; rw [dec_zero hρ h, zero_mul]
    rcases lt_or_ge p.2 (2 * ρ) with h' | h'
    · right; left
      exact dist_corner_lt.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    rcases lt_or_ge (Real.pi - p.2) (2 * ρ) with h'' | h''
    · right; right
      exact dist_corner_lt.2 ⟨abs_lt.2 ⟨by linarith, by linarith⟩, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · left; simp only [dec_zero hρ h', dec_zero hρ h'', add_zero, mul_zero]

end HalfStrip.Corner
