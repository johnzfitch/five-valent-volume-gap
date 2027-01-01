/-
The corner with two zero traces, part 15: the localised pair `(θ(s) θ(t) F, ℒ(θ(s) θ(t) F))` belongs to the domain.
-/
import HalfStrip.CornerLocal

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem ae_strip_mem : ∀ᵐ p ∂volume.restrict strip, p ∈ strip := ae_restrict_mem measurableSet_strip

theorem exists_local {m n lam c : ℝ} {closed : Prop} {q : H × H} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip)
    (hqF : q.1 =ᵐ[volume.restrict strip] F) (h3 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0) (h4 : ∀ s, 0 ≤ s → F (s, 0) = 0)
    (h5 : closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0)
    (h6 : ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ p ∈ closedStrip, (dist p (0, 0) ≤ 1 → |F p| ≤ C * dist p (0, 0) ^ α) ∧
      (dist p (0, Real.pi) ≤ 1 → |F p| ≤ C * dist p (0, Real.pi) ^ α)) {h : ℝ × ℝ → ℝ}
    (hh : ∀ p, h p = (q.2 p - potential m n lam c p * F p) / 2)
    (hI : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn h (box s t) ∧ F (s, t) = dprim h (s, t)) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hs : MemLp (sprim h) 2 (volume.restrict (box ρ ρ))) (ht : MemLp (tprimC h) 2 (volume.restrict (box ρ ρ))) :
    ∃ q₁ : H × H, InDomain m n lam c closed q₁ ∧ q₁.1 =ᵐ[volume.restrict strip] (fun p => thr ρ p.1 * thr ρ p.2 * F p) ∧
      q₁.2 =ᵐ[volume.restrict strip] fun p => 2 * cutH (thr ρ) (thr ρ) h p + potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * F p) := by
  have hpi := Real.pi_gt_three
  have hθ : ContDiff ℝ 1 (thr ρ) := contDiff_thr ρ (k := 1)
  have cθ := hθ.continuous
  have cθ' : Continuous (deriv (thr ρ)) := hθ.continuous_deriv le_rfl
  obtain ⟨D, hD0, hD⟩ := exists_deriv_thr hρ
  have c1 : Continuous fun p : ℝ × ℝ => thr ρ p.1 * thr ρ p.2 := by fun_prop
  have b1 : ∀ p : ℝ × ℝ, |thr ρ p.1 * thr ρ p.2| ≤ 1 := fun p => by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_thr_le _ _)).trans (abs_thr_le _ _)
  have hFL : MemLp F 2 (volume.restrict strip) := (Lp.memLp q.1).ae_eq hqF
  have hle := box_le_strip hρ1
  have hdp : ∀ p ∈ strip, dprim h p = F p := fun p hp => ((hI p.1 p.2 (le_of_lt hp.1) ⟨hp.2.1.le, hp.2.2.le⟩).2).symm
  have hz : ∀ p ∈ strip, p ∉ box ρ ρ → ρ < p.1 ∨ ρ < p.2 := fun p hp hB => by
    by_contra h'
    push Not at h'
    exact hB ⟨⟨hp.1, h'.1⟩, hp.2.1, h'.2⟩
  have m1 : MemLp (fun p => thr ρ p.1 * thr ρ p.2 * F p) 2 (volume.restrict strip) :=
    memLp_two_of_bound hFL c1.aestronglyMeasurable (.of_forall b1)
  have m2 : MemLp (fun p => thr ρ p.1 * thr ρ p.2 * q.2 p) 2 (volume.restrict strip) :=
    memLp_two_of_bound (Lp.memLp q.2) c1.aestronglyMeasurable (.of_forall b1)
  have m3 : MemLp (fun p => deriv (thr ρ) p.1 * thr ρ p.2 * sprim h p) 2 (volume.restrict strip) := by
    refine memLp_strip_of hρ1 (memLp_two_of_bound (C := D) hs (by fun_prop : Continuous fun p : ℝ × ℝ => deriv (thr ρ) p.1 * thr ρ p.2).aestronglyMeasurable
      (.of_forall fun p => ?_)) fun p hp hB => ?_
    · rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) (abs_thr_le _ _)).trans (hD _)
    · rcases hz p hp hB with h' | h'
      · rw [deriv_thr_zero hρ h']; ring
      · rw [thr_zero hρ h'.le]; ring
  have m4 : MemLp (fun p => thr ρ p.1 * deriv (thr ρ) p.2 * tprimC h p) 2 (volume.restrict strip) := by
    refine memLp_strip_of hρ1 (memLp_two_of_bound (C := D) ht (by fun_prop : Continuous fun p : ℝ × ℝ => thr ρ p.1 * deriv (thr ρ) p.2).aestronglyMeasurable
      (.of_forall fun p => ?_)) fun p hp hB => ?_
    · rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (abs_thr_le _ _)).trans (hD _)
    · rcases hz p hp hB with h' | h'
      · rw [thr_zero hρ h'.le]; ring
      · rw [deriv_thr_zero hρ h']; ring
  have m5 : MemLp (fun p => deriv (thr ρ) p.1 * deriv (thr ρ) p.2 * F p) 2 (volume.restrict strip) := by
    refine memLp_two_of_bound (C := D * D) hFL (by fun_prop : Continuous fun p : ℝ × ℝ => deriv (thr ρ) p.1 * deriv (thr ρ) p.2).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [abs_mul]; exact mul_le_mul (hD _) (hD _) (abs_nonneg _) hD0
  have hG : ∀ p ∈ strip, 2 * cutH (thr ρ) (thr ρ) h p + potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * F p) =
      thr ρ p.1 * thr ρ p.2 * q.2 p + 2 * (deriv (thr ρ) p.1 * thr ρ p.2 * sprim h p + thr ρ p.1 * deriv (thr ρ) p.2 * tprimC h p +
        deriv (thr ρ) p.1 * deriv (thr ρ) p.2 * F p) := fun p hp => by
    rw [cutH, hdp p hp, hh]; ring
  have m6 : MemLp (fun p => 2 * cutH (thr ρ) (thr ρ) h p + potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * F p)) 2 (volume.restrict strip) :=
    (m2.add (((m3.add m4).add m5).const_mul 2)).ae_eq (ae_strip_mem.mono fun p hp => (hG p hp).symm)
  refine ⟨(m1.toLp _, m6.toLp _), ⟨fun p => thr ρ p.1 * thr ρ p.2 * F p, c1.continuousOn.mul hF, m1.coeFn_toLp,
    fun t ht => by simp only [h3 t ht, mul_zero], fun s hs => by simp only [h4 s hs, mul_zero], fun hc s hs => by simp only [h5 hc s hs, mul_zero],
    ?_, fun s t hs ht => ?_⟩, m1.coeFn_toLp, m6.coeFn_toLp⟩
  · obtain ⟨α, hα, C, hC⟩ := h6
    have : ∀ p, |thr ρ p.1 * thr ρ p.2 * F p| ≤ |F p| := fun p => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (b1 p)
    exact ⟨α, hα, C, fun p hp => ⟨fun h => (this p).trans ((hC p hp).1 h), fun h => (this p).trans ((hC p hp).2 h)⟩⟩
  · obtain ⟨i1, e1⟩ := hI s t hs ht
    obtain ⟨i2, e2⟩ := dprim_cutH hθ hθ (p := (s, t)) i1
    have hle' := (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht.2) le_rfl).trans (restrict_box_le s)
    have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), 2 * cutH (thr ρ) (thr ρ) h p =
        m6.toLp _ p - potential m n lam c p * (thr ρ p.1 * thr ρ p.2 * F p) := by
      filter_upwards [ae_mono hle' m6.coeFn_toLp] with p hp
      rw [hp]; ring
    refine ⟨(i2.const_mul 2).congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_const_mul]
    change _ = 1 / 2 * (2 * dprim (cutH (thr ρ) (thr ρ) h) (s, t))
    rw [e2, ← e1]; ring

end HalfStrip.Corner
