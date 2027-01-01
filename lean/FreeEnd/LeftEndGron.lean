/-
The left end, part 6: a parametric derivative, Gronwall's inequality for a nonnegative function with an integrable forcing, and the squared norms
of the slices of a test function with their derivatives in `s`.
-/
import FreeEnd.LeftEndNear

namespace FreeEnd.LeftEnd

open MeasureTheory Set HalfStrip HalfStrip.Corner
open scoped ENNReal ContDiff

theorem hasDerivAt_param {k k' : ℝ × ℝ → ℝ} (hk : Continuous k) (hk' : Continuous k') (h : ∀ s t, HasDerivAt (fun x => k (x, t)) (k' (s, t)) s)
    (a b s : ℝ) : HasDerivAt (fun s => ∫ t in a..b, k (s, t)) (∫ t in a..b, k' (s, t)) s := by
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := s - 1) (b := s + 1)).prod (isCompact_uIcc (a := a) (b := b))).exists_bound_of_continuousOn hk'.continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun s t => k (s, t)) (F' := fun s t => k' (s, t)) (bound := fun _ => C)
    (s := Metric.ball s 1) (Metric.ball_mem_nhds s one_pos) (.of_forall fun x => (by fun_prop : Continuous fun t => k (x, t)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun t => k (s, t)).intervalIntegrable _ _) (by fun_prop : Continuous fun t => k' (s, t)).aestronglyMeasurable
    (.of_forall fun t ht x hx => hC (x, t) ⟨?_, uIoc_subset_uIcc ht⟩) intervalIntegrable_const (.of_forall fun t _ x _ => h x t)).2
  rw [Metric.mem_ball, Real.dist_eq] at hx
  have := abs_lt.1 hx
  constructor <;> linarith [this.1, this.2]

/-- Gronwall's inequality forwards. -/
theorem gron {z z' g K k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hz : ∀ s, HasDerivAt z (z' s) s) (hK : ∀ s, HasDerivAt K (k s) s)
    (hKm : ∀ s ∈ Icc a b, K a ≤ K s) (hg0 : ∀ s, 0 ≤ g s) (hg : IntegrableOn g (Icc a b)) (h : ∀ s ∈ Ioo a b, z' s ≤ k s * z s + g s) :
    z b ≤ Real.exp (K b - K a) * (z a + ∫ s in a..b, g s) := by
  have hd : ∀ s, HasDerivAt (fun s => z s * Real.exp (K a - K s)) (z' s * Real.exp (K a - K s) + z s * (Real.exp (K a - K s) * (-k s))) s := fun s =>
    (hz s).mul (((hK s).const_sub (K a)).exp)
  have h1 := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (φ := g) hab (fun s _ => (hd s).continuousAt.continuousWithinAt)
    (fun s _ => (hd s).hasDerivWithinAt) hg fun s hs => by
      have e1 : Real.exp (K a - K s) ≤ 1 := Real.exp_le_one_iff.2 (sub_nonpos.2 (hKm s (Ioo_subset_Icc_self hs)))
      have e2 := Real.exp_pos (K a - K s)
      have h2 := h s hs
      calc _ = Real.exp (K a - K s) * (z' s - k s * z s) := by ring
        _ ≤ Real.exp (K a - K s) * g s := mul_le_mul_of_nonneg_left (by linarith) e2.le
        _ ≤ _ := mul_le_of_le_one_left (hg0 s) e1
  simp only [sub_self, Real.exp_zero, mul_one] at h1
  have e : z b = Real.exp (K b - K a) * (z b * Real.exp (K a - K b)) := by
    rw [mul_left_comm, ← Real.exp_add]; simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le

/-- Gronwall's inequality in both directions, with a constant coefficient. -/
theorem gron_two {z z' g : ℝ → ℝ} {a b l : ℝ} (hl : 0 ≤ l) (hz0 : ∀ s, 0 ≤ z s) (hz : ∀ s, HasDerivAt z (z' s) s) (hg0 : ∀ s, 0 ≤ g s)
    (hg : IntegrableOn g (Icc a b)) (h : ∀ s ∈ Ioo a b, |z' s| ≤ l * z s + g s) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    z s ≤ Real.exp (l * (b - a)) * (z t + ∫ x in a..b, g x) := by
  have hab : a ≤ b := hs.1.trans hs.2
  have fin : ∀ {c d J : ℝ}, d - c ≤ b - a → J ≤ ∫ x in a..b, g x → Real.exp (l * d - l * c) * (z t + J) ≤ Real.exp (l * (b - a)) * (z t + ∫ x in a..b, g x) := by
    intro c d J h1 h2
    have h3 : 0 ≤ ∫ x in a..b, g x := intervalIntegral.integral_nonneg hab fun x _ => hg0 x
    have h4 := hz0 t
    calc _ ≤ Real.exp (l * d - l * c) * (z t + ∫ x in a..b, g x) := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (by positivity)
          nlinarith
  have sub : ∀ {c d : ℝ}, a ≤ c → c ≤ d → d ≤ b → ∫ x in c..d, g x ≤ ∫ x in a..b, g x := fun h1 h2 h3 => by
    refine intervalIntegral.integral_mono_interval h1 h2 h3 (.of_forall fun x => hg0 x) ?_
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hg
  rcases le_total t s with hts | hts
  · refine (gron (k := fun _ => l) (K := fun x => l * x) hts hz (fun x => by simpa using (hasDerivAt_id x).const_mul l)
      (fun x hx => mul_le_mul_of_nonneg_left hx.1 hl) hg0 (hg.mono_set (Icc_subset_Icc ht.1 hs.2)) fun x hx =>
        (le_abs_self _).trans (h x ⟨ht.1.trans_lt hx.1, hx.2.trans_le hs.2⟩)).trans (fin (by linarith [ht.1, hs.2]) (sub ht.1 hts hs.2))
  · have h1 := gron (z := fun x => z (-x)) (z' := fun x => -z' (-x)) (g := fun x => g (-x)) (k := fun _ => l) (K := fun x => l * x) (neg_le_neg hts)
      (fun x => by simpa [Function.comp_def] using (hz (-x)).scomp x (hasDerivAt_neg x)) (fun x => by simpa using (hasDerivAt_id x).const_mul l)
      (fun x hx => mul_le_mul_of_nonneg_left hx.1 hl) (fun x => hg0 _) (by
        have h2 := ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage (MeasurableEquiv.neg ℝ).measurableEmbedding).2
          (hg.mono_set (Icc_subset_Icc hs.1 ht.2))
        refine h2.mono_set fun x hx => ?_
        exact ⟨by linarith [hx.2], by linarith [hx.1]⟩)
      fun x hx => (neg_le_abs _).trans (h (-x) ⟨by linarith [hx.2, hs.1], by linarith [hx.1, ht.2]⟩)
    simp only [neg_neg, intervalIntegral.integral_comp_neg] at h1
    refine h1.trans ?_
    have h2 := fin (c := -t) (d := -s) (by linarith [ht.2, hs.1]) (sub hs.1 hts ht.2)
    exact h2

end FreeEnd.LeftEnd
