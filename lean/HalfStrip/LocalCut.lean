/-
A smooth cutoff in `s` keeps a pair in the domain: `(χ F, χ G + 2 χ' F_t)` with `F_t = ∫₀ˢ F_{st}`. The domain is closed under differences.
-/
import HalfStrip.LocalMixed
import HalfStrip.LocalSlice
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A smooth function that is `1` up to `a` and `0` from `a + 1` on. -/
noncomputable def cutoff (a x : ℝ) : ℝ := Real.smoothTransition (a + 1 - x)

theorem contDiff_cutoff (a : ℝ) {n : ℕ∞} : ContDiff ℝ n (cutoff a) :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id)

theorem cutoff_one {a x : ℝ} (h : x ≤ a) : cutoff a x = 1 := Real.smoothTransition.one_of_one_le (by linarith)

theorem cutoff_zero {a x : ℝ} (h : a + 1 ≤ x) : cutoff a x = 0 := Real.smoothTransition.zero_of_nonpos (by linarith)

theorem abs_cutoff_le (a x : ℝ) : |cutoff a x| ≤ 1 := by
  rw [cutoff, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem deriv_cutoff_zero {a x : ℝ} (h : a + 1 < x) : deriv (cutoff a) x = 0 := by
  have : cutoff a =ᶠ[𝓝 x] fun _ => 0 := (eventually_gt_nhds h).mono fun y hy => cutoff_zero hy.le
  rw [this.deriv_eq, deriv_const]

theorem memLp_strip {f : ℝ × ℝ → ℝ} {S : ℝ} (hf : MemLp f 2 (volume.restrict (box S Real.pi))) (h0 : ∀ p, S < p.1 → f p = 0) :
    MemLp f 2 (volume.restrict strip) := by
  have h1 : MemLp ((box S Real.pi).indicator f) 2 (volume.restrict strip) := by
    rw [memLp_indicator_iff_restrict (measurableSet_box _ _).nullMeasurableSet, Measure.restrict_restrict (measurableSet_box _ _)]
    exact hf.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)
  refine h1.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
  by_cases h : p.1 ≤ S
  · exact indicator_of_mem (show p ∈ box S Real.pi from ⟨⟨hp.1, h⟩, hp.2.1, hp.2.2.le⟩) f
  · rw [h0 p (not_le.1 h)]; exact indicator_of_notMem (fun h' => h h'.1.2) f

theorem rpow_le_min {x a b : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) (ha : 0 < a) (hb : 0 < b) : x ^ a ≤ x ^ min a b :=
  Real.rpow_le_rpow_of_exponent_ge' h0 h1 (lt_min ha hb).le (min_le_left _ _)

theorem InDomain.sub {m n lam c : ℝ} {closed : Prop} {q q' : H × H} (h : InDomain m n lam c closed q) (h' : InDomain m n lam c closed q') :
    InDomain m n lam c closed (q - q') := by
  obtain ⟨F, a1, a2, a3, a4, a5, ⟨α, hα, C, a6⟩, a7⟩ := h
  obtain ⟨F', b1, b2, b3, b4, b5, ⟨β, hβ, C', b6⟩, b7⟩ := h'
  refine ⟨fun p => F p - F' p, a1.sub b1, ?_, fun t ht => by simp only [a3 t ht, b3 t ht, sub_zero],
    fun s hs => by simp only [a4 s hs, b4 s hs, sub_zero], fun hc s hs => by simp only [a5 hc s hs, b5 hc s hs, sub_zero],
    ⟨min α β, lt_min hα hβ, |C| + |C'|, fun p hp => ⟨fun h1 => ?_, fun h1 => ?_⟩⟩, fun s t hs ht => ?_⟩
  · filter_upwards [Lp.coeFn_sub q.1 q'.1, a2, b2] with p h1 h2 h3
    rw [Prod.fst_sub, h1, Pi.sub_apply, h2, h3]
  · have d1 := rpow_le_min dist_nonneg h1 hα hβ
    have d2 := rpow_le_min dist_nonneg h1 hβ hα
    rw [min_comm] at d2
    calc _ ≤ |F p| + |F' p| := abs_sub _ _
      _ ≤ |C| * dist p (0, 0) ^ α + |C'| * dist p (0, 0) ^ β := by
        gcongr
        · exact ((a6 p hp).1 h1).trans (by gcongr; exact le_abs_self _)
        · exact ((b6 p hp).1 h1).trans (by gcongr; exact le_abs_self _)
      _ ≤ _ := by rw [add_mul]; gcongr
  · have d1 := rpow_le_min dist_nonneg h1 hα hβ
    have d2 := rpow_le_min dist_nonneg h1 hβ hα
    rw [min_comm] at d2
    calc _ ≤ |F p| + |F' p| := abs_sub _ _
      _ ≤ |C| * dist p (0, Real.pi) ^ α + |C'| * dist p (0, Real.pi) ^ β := by
        gcongr
        · exact ((a6 p hp).2 h1).trans (by gcongr; exact le_abs_self _)
        · exact ((b6 p hp).2 h1).trans (by gcongr; exact le_abs_self _)
      _ ≤ _ := by rw [add_mul]; gcongr
  · have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), (q.2 p - potential m n lam c p * F p) - (q'.2 p - potential m n lam c p * F' p) =
        (q - q').2 p - potential m n lam c p * (F p - F' p) := by
      filter_upwards [ae_mono ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)) (Lp.coeFn_sub q.2 q'.2)] with p h1
      rw [Prod.snd_sub, h1, Pi.sub_apply]; ring
    obtain ⟨i1, e1⟩ := a7 s t hs ht
    obtain ⟨i2, e2⟩ := b7 s t hs ht
    refine ⟨(i1.sub i2).congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_sub i1 i2]
    simp only [e1, e2]; ring

/-- The cutoff of a pair of the domain. -/
theorem exists_cut {lam c : ℝ} {q : H × H} (hq : InDomain 0 (1 / 2) lam c False q) : ∃ F : ℝ × ℝ → ℝ, ContinuousOn F closedStrip ∧
    q.1 =ᵐ[volume.restrict strip] F ∧ (∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi →
      F (s, t) = dprim (fun p => (q.2 p - potential 0 (1 / 2) lam c p * F p) / 2) (s, t)) ∧
    (∀ S, 0 ≤ S → MemLp (fun p => (q.2 p - potential 0 (1 / 2) lam c p * F p) / 2) 2 (volume.restrict (box S Real.pi))) ∧
    ∀ a : ℝ, 0 ≤ a → ∃ q₁ : H × H, InDomain 0 (1 / 2) lam c False q₁ ∧ q₁.1 =ᵐ[volume.restrict strip] (fun p => cutoff a p.1 * F p) ∧
      q₁.2 =ᵐ[volume.restrict strip] fun p => cutoff a p.1 * q.2 p +
        2 * (deriv (cutoff a) p.1 * sprim (fun p => (q.2 p - potential 0 (1 / 2) lam c p * F p) / 2) p) := by
  obtain ⟨F, h1, h2, h3, h4, -, h5, h6⟩ := hq
  set V := potential 0 (1 / 2) lam c
  set h : ℝ × ℝ → ℝ := fun p => (q.2 p - V p * F p) / 2 with hh
  have hL : ∀ S, 0 ≤ S → MemLp h 2 (volume.restrict (box S Real.pi)) := fun S hS => exists_mixed h1 hS h6
  have hdp : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → F (s, t) = dprim h (s, t) := fun s t hs ht => by
    rw [(h6 s t hs ht).2, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun p => by simp only [hh]; ring)
  refine ⟨F, h1, h2, hdp, hL, fun a ha => ?_⟩
  have hχ : ContDiff ℝ 1 (cutoff a) := contDiff_cutoff a (n := 1)
  have hd : Continuous (deriv (cutoff a)) := hχ.continuous_deriv le_rfl
  have hF : MemLp F 2 (volume.restrict strip) := (Lp.memLp q.1).ae_eq h2
  have hm1 : MemLp (fun p => cutoff a p.1 * F p) 2 (volume.restrict strip) :=
    memLp_two_of_bound hF (hχ.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => abs_cutoff_le a p.1)
  have hm2 : MemLp (fun p => cutoff a p.1 * q.2 p) 2 (volume.restrict strip) :=
    memLp_two_of_bound (Lp.memLp q.2) (hχ.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => abs_cutoff_le a p.1)
  have hm3 : MemLp (fun p => deriv (cutoff a) p.1 * sprim h p) 2 (volume.restrict strip) :=
    memLp_strip (S := a + 1) (memLp_fst_mul hd (memLp_sprim (by linarith) (hL _ (by linarith))))
      fun p hp => by rw [deriv_cutoff_zero hp, zero_mul]
  have hm4 := hm2.add (hm3.const_mul 2)
  refine ⟨(hm1.toLp _, hm4.toLp _), ⟨fun p => cutoff a p.1 * F p, (hχ.continuous.comp continuous_fst).continuousOn.mul h1, hm1.coeFn_toLp,
    fun t ht => by simp only [h3 t ht, mul_zero], fun s hs => by simp only [h4 s hs, mul_zero], fun h => h.elim, ?_, fun s t hs ht => ?_⟩,
    hm1.coeFn_toLp, hm4.coeFn_toLp⟩
  · obtain ⟨α, hα, C, hC⟩ := h5
    have : ∀ p, |cutoff a p.1 * F p| ≤ |F p| := fun p => by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (abs_cutoff_le a p.1)
    exact ⟨α, hα, C, fun p hp => ⟨fun h => (this p).trans ((hC p hp).1 h), fun h => (this p).trans ((hC p hp).2 h)⟩⟩
  · have hle := (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht.2) le_rfl).trans (restrict_box_le s)
    have hLt : MemLp h 2 (volume.restrict (box s t)) := (hL s hs).mono_measure (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl)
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
    rw [hdp s t hs ht]; ring

end HalfStrip.Corner
