/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a function of one variable on `(0, ∞)` with a locally integrable weak derivative is almost everywhere
a primitive (du Bois-Reymond).
-/
import Mathlib

namespace LevelCrossing.ThirdOne

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {z a : ℝ → ℝ}

theorem int_on (ha : LocallyIntegrableOn a (Ioi 0)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : IntervalIntegrable a volume x y := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le (min_le_max (a := x) (b := y)) |>.2 ?_) |>.mono_set ?_
  · exact (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).1 ha _ (fun s hs => (lt_min hx hy).trans_le hs.1) isCompact_Icc
  · rw [uIcc_of_le (min_le_max (a := x) (b := y))]; rfl

theorem test_int (hz : LocallyIntegrableOn z (Ioi 0)) {ζ : ℝ → ℝ} (c1 : Continuous ζ) (c2 : HasCompactSupport ζ) (c3 : tsupport ζ ⊆ Ioi 0) :
    Integrable fun s => ζ s * z s := by
  have h1 : IntegrableOn z (tsupport ζ) := (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).1 hz _ c3 c2
  have h2 : IntegrableOn (fun s => ζ s * z s) (tsupport ζ) := h1.continuousOn_mul c1.continuousOn c2
  refine (integrableOn_iff_integrable_of_support_subset fun s hs => subset_tsupport ζ fun h => hs ?_).1 h2
  simp only [h, zero_mul]

/-- The support of a test function on `(0, ∞)`, with room for the point one. -/
theorem supp {η : ℝ → ℝ} (h2 : HasCompactSupport η) (h3 : tsupport η ⊆ Ioi 0) : ∃ x y : ℝ, 0 < x ∧ x ≤ 1 ∧ 1 ≤ y ∧ ∀ s, s ∉ Ioo x y → η s = 0 := by
  have hc : IsCompact (insert 1 (tsupport η)) := IsCompact.insert h2 1
  obtain ⟨x, hx⟩ := hc.exists_isLeast (insert_nonempty _ _)
  obtain ⟨y, hy⟩ := hc.exists_isGreatest (insert_nonempty _ _)
  have hx0 : 0 < x := by rcases hx.1 with h | h; · rw [h]; exact one_pos
                         · exact h3 h
  have hx1 : x ≤ 1 := hx.2 (mem_insert _ _)
  have hy1 : 1 ≤ y := hy.2 (mem_insert _ _)
  refine ⟨x / 2, y + 1, by linarith, by linarith, by linarith, fun s hs => image_eq_zero_of_notMem_tsupport fun h => hs ⟨?_, ?_⟩⟩
  · have := hx.2 (mem_insert_of_mem _ h); linarith
  · have := hy.2 (mem_insert_of_mem _ h); linarith

theorem whole {η : ℝ → ℝ} {x y : ℝ} (hxy : x ≤ y) (h : ∀ s, s ∉ Ioo x y → η s = 0) : ∫ s, η s = ∫ s in x..y, η s := by
  rw [intervalIntegral.integral_of_le hxy, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => h s fun h' => hs (Ioo_subset_Ioc_self h')]

theorem deriv_zero {η : ℝ → ℝ} {x y : ℝ} (h : ∀ s, s ∉ Ioo x y → η s = 0) {s : ℝ} (hs : s ∉ Icc x y) : deriv η s = 0 := by
  have h1 : η =ᶠ[𝓝 s] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with u hu using h u fun h' => hu (Ioo_subset_Icc_self h')
  rw [h1.deriv_eq, deriv_const]

/-- Integration by parts against a primitive. -/
theorem parts (ha : LocallyIntegrableOn a (Ioi 0)) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : HasCompactSupport η) (h3 : tsupport η ⊆ Ioi 0) :
    ∫ s, deriv η s * (∫ u in (1 : ℝ)..s, a u) = -∫ s, η s * a s := by
  obtain ⟨x, y, hx, hx1, hy1, hz⟩ := supp h2 h3
  have hxy := hx1.trans hy1
  have hi : IntervalIntegrable a volume x y := int_on ha hx (by linarith)
  have hP := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 1) (by rw [uIcc_of_le hxy]; exact ⟨hx1, hy1⟩)
  have hη : AbsolutelyContinuousOnInterval η x y := (h1.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have h4 := hη.integral_mul_deriv_eq_deriv_mul hP
  rw [hz x (fun h => lt_irrefl _ h.1), hz y (fun h => lt_irrefl _ h.2)] at h4
  have e1 : ∫ s, deriv η s * (∫ u in (1 : ℝ)..s, a u) = ∫ s in x..y, deriv η s * (∫ u in (1 : ℝ)..s, a u) := by
    rw [intervalIntegral.integral_of_le hxy, ← integral_Icc_eq_integral_Ioc, setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => ?_]
    rw [deriv_zero hz hs, zero_mul]
  have e2 : ∫ s, η s * a s = ∫ s in x..y, η s * deriv (fun s => ∫ u in (1 : ℝ)..s, a u) s := by
    rw [whole hxy fun s hs => by rw [hz s hs, zero_mul]]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hi.ae_hasDerivAt_integral] with s hs hs'
    rw [(hs (uIoc_subset_uIcc hs') 1 (by rw [uIcc_of_le hxy]; exact ⟨hx1, hy1⟩)).deriv]
  rw [e1, e2, h4]; ring

/-- A function that is orthogonal to all derivatives of test functions is constant. -/
theorem const (hz : LocallyIntegrableOn z (Ioi 0))
    (H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioi 0 → ∫ s, deriv η s * z s = 0) : ∃ c, ∀ᵐ s, s ∈ Ioi (0 : ℝ) → z s = c := by
  let b : ContDiffBump (2 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩
  set β : ℝ → ℝ := b.normed volume with hβ
  have b1 : ContDiff ℝ ∞ β := b.contDiff_normed
  have b2 : HasCompactSupport β := b.hasCompactSupport_normed
  have b3 : tsupport β ⊆ Ioi 0 := by
    rw [hβ, b.tsupport_normed_eq]
    intro s hs
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have := (abs_le.1 hs).1
    show (0 : ℝ) < s
    have h1 : b.rOut = 1 := rfl
    rw [h1] at this; linarith
  have b4 : ∫ s, β s = 1 := b.integral_normed
  have hint : ∀ ζ : ℝ → ℝ, ContDiff ℝ ∞ ζ → HasCompactSupport ζ → tsupport ζ ⊆ Ioi 0 → Integrable fun s => ζ s * z s := fun ζ c1 c2 c3 =>
    test_int hz c1.continuous c2 c3
  refine ⟨∫ s, β s * z s, ?_⟩
  set c := ∫ s, β s * z s with hc
  have key := isOpen_Ioi.ae_eq_zero_of_integral_contDiff_smul_eq_zero (f := fun s => z s - c) (U := Ioi (0 : ℝ))
    (hz.sub (locallyIntegrableOn_const c)) fun ζ c1 c2 c3 => by
      set m := ∫ s, ζ s with hm
      set θ : ℝ → ℝ := fun s => ζ s - m * β s with hθ
      have t1 : ContDiff ℝ ∞ θ := c1.sub (contDiff_const.mul b1)
      obtain ⟨x, y, hx, hx1, hy1, hzz⟩ := supp c2 c3
      obtain ⟨x', y', hx', hx1', hy1', hzz'⟩ := supp b2 b3
      set u := min x x' with hu
      set v := max y y' with hv
      have hu0 : 0 < u := lt_min hx hx'
      have huv : u ≤ v := (min_le_left _ _).trans (hx1.trans (hy1.trans (le_max_left _ _)))
      have t2 : ∀ s, s ∉ Ioo u v → θ s = 0 := fun s hs => by
        have h1 := hzz s fun h => hs ⟨(min_le_left _ _).trans_lt h.1, h.2.trans_le (le_max_left _ _)⟩
        have h2 := hzz' s fun h => hs ⟨(min_le_right _ _).trans_lt h.1, h.2.trans_le (le_max_right _ _)⟩
        simp only [hθ, h1, h2]; ring
      have iζ : Integrable ζ := c1.continuous.integrable_of_hasCompactSupport c2
      have iβ : Integrable β := b1.continuous.integrable_of_hasCompactSupport b2
      have t3 : ∫ s, θ s = 0 := by
        rw [hθ, integral_sub iζ (iβ.const_mul m), integral_const_mul, b4]; ring
      let η : ℝ → ℝ := fun s => ∫ w in u..s, θ w
      have d1 : ∀ s, HasDerivAt η (θ s) s := fun s =>
        intervalIntegral.integral_hasDerivAt_right (t1.continuous.intervalIntegrable _ _) t1.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
          t1.continuous.continuousAt
      have d2 : deriv η = θ := funext fun s => (d1 s).deriv
      have d3 : ContDiff ℝ ∞ η := contDiff_infty_iff_deriv.2 ⟨fun s => (d1 s).differentiableAt, by rw [d2]; exact t1⟩
      have d4 : ∀ s, s ∉ Icc u v → η s = 0 := fun s hs => by
        rcases lt_or_ge s u with h | h
        · refine intervalIntegral.integral_zero_ae (.of_forall fun w hw => t2 w fun h' => ?_)
          rw [uIoc_of_ge h.le] at hw
          exact absurd h'.1 (not_lt.2 hw.2)
        · have hsv : v ≤ s := by by_contra h'; exact hs ⟨h, (not_le.1 h').le⟩
          show ∫ w in u..s, θ w = 0
          rw [← t3, whole (huv.trans hsv) fun w hw => t2 w fun h' => hw ⟨h'.1, h'.2.trans_le hsv⟩]
      have d5 : tsupport η ⊆ Icc u v := closure_minimal (fun s hs => by by_contra h; exact hs (d4 s h)) isClosed_Icc
      have h5 := H η d3 (HasCompactSupport.of_support_subset_isCompact isCompact_Icc ((subset_tsupport η).trans d5))
        (d5.trans fun s hs => hu0.trans_le hs.1)
      rw [d2] at h5
      have i1 := hint ζ c1 c2 c3
      have i2 := hint β b1 b2 b3
      have e : ∀ s, θ s * z s = ζ s * z s - m * (β s * z s) := fun s => by simp only [hθ]; ring
      simp only [e] at h5
      rw [integral_sub i1 (i2.const_mul m), integral_const_mul, ← hc] at h5
      have e' : ∀ s, ζ s • (z s - c) = ζ s * z s - ζ s * c := fun s => by simp only [smul_eq_mul]; ring
      simp only [e']
      rw [integral_sub i1 (iζ.mul_const c), integral_mul_const, ← hm]
      linarith
  filter_upwards [key] with s hs h0
  linarith [hs h0]

/-- **The weak derivative gives a primitive.** -/
theorem weak_ftc (hz : LocallyIntegrableOn z (Ioi 0)) (ha : LocallyIntegrableOn a (Ioi 0))
    (H : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioi 0 → ∫ s, deriv η s * z s = ∫ s, η s * a s) :
    ∃ c, ∀ᵐ s, s ∈ Ioi (0 : ℝ) → z s = c - ∫ u in (1 : ℝ)..s, a u := by
  have hP : ContinuousOn (fun s => ∫ u in (1 : ℝ)..s, a u) (Ioi 0) := fun s hs => by
    have hs0 : (0 : ℝ) < s := hs
    have h1 : IntervalIntegrable a volume (min 1 s / 2) (max 1 s + 1) := int_on ha (by positivity) (by positivity)
    have h2 := intervalIntegral.continuousOn_primitive_interval' h1 (a := 1) (by
      rw [uIcc_of_le (by have := min_le_max (a := 1) (b := s); have : 0 < min 1 s := lt_min one_pos hs0; linarith)]
      have : 0 < min 1 s := lt_min one_pos hs0
      exact ⟨by linarith [min_le_left 1 s], by linarith [le_max_left 1 s]⟩)
    rw [uIcc_of_le (by have := min_le_max (a := 1) (b := s); have : 0 < min 1 s := lt_min one_pos hs0; linarith)] at h2
    refine (h2.continuousAt (Icc_mem_nhds ?_ ?_)).continuousWithinAt
    · have : 0 < min 1 s := lt_min one_pos hs0
      linarith [min_le_right 1 s]
    · linarith [le_max_right 1 s]
  have hPl := hP.locallyIntegrableOn (μ := volume) measurableSet_Ioi
  obtain ⟨c, hc⟩ := const (hz.add hPl) fun η h1 h2 h3 => by
    have h4 := H η h1 h2 h3
    have h5 := parts ha h1 h2 h3
    have d1 : Continuous (deriv η) := (h1.of_le (by simp) : ContDiff ℝ 1 η).continuous_deriv le_rfl
    have d2 : HasCompactSupport (deriv η) := h2.deriv
    have d3 : tsupport (deriv η) ⊆ Ioi 0 := (tsupport_deriv_subset ).trans h3
    have i1 := test_int hz d1 d2 d3
    have i2 := test_int hPl d1 d2 d3
    simp only [Pi.add_apply, mul_add]
    rw [integral_add i1 i2, h4, h5]; ring
  refine ⟨c, ?_⟩
  filter_upwards [hc] with s hs h0
  have := hs h0
  simp only [Pi.add_apply] at this
  linarith

end LevelCrossing.ThirdOne
