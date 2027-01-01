/-
The left end, part 31: the obstructions, and the consequences of unique continuation: every function on a bounded interval is a mean, at finite cost.
-/
import PrescribedMean.LeftAna

namespace PrescribedMean.LeftObs

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftCount LeftWhole LeftAna

variable {m n : ℕ}

theorem exp_neg_mem {s : ℝ} (hs : 0 < s) : Real.exp (-s) ∈ Ico (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, (Real.exp_lt_exp.2 (by linarith : -s < 0)).trans_eq Real.exp_zero⟩

theorem comp_ana {G : ℝ → ℝ} (hG : ∀ z ∈ Ico (0 : ℝ) 1, AnalyticAt ℝ G z) {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ (fun s => G (Real.exp (-s))) s := by
  have h1 : AnalyticAt ℝ (fun s : ℝ => Real.exp (-s)) s := analyticAt_id.neg.rexp
  exact AnalyticAt.comp_of_eq (hG _ (exp_neg_mem hs)) h1 rfl

theorem obstruction (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : ∀ f ∈ means (leftGraph m (2 * n)) (Ioi 0), inner ℝ f h = 0) : ∃ g, IsObstruction h g := by
  obtain ⟨G, h1, h2, h3⟩ := ana hmn (mem_Nn_of hmn hh)
  exact ⟨G, h1 0 ⟨le_rfl, zero_lt_one⟩, h2, fun s => G (Real.exp (-s)), h3, fun s hs => comp_ana h1 hs, Eventually.of_forall fun _ => rfl⟩

/-- **Unique continuation.** -/
theorem uniq (hmn : m ≤ n) {h : Rad (Ioi 0)} (hh : h ∈ Nn m (2 * n)) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (h0 : ∀ᵐ s ∂volume.restrict (Ioo a b), h s = 0) : h = 0 := by
  obtain ⟨G, h1, h2, h3⟩ := ana hmn hh
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_lt hx.1
  have h4 : (fun s => G (Real.exp (-s))) =ᵐ[volume.restrict (Ioo a b)] fun _ => (0 : ℝ) := by
    filter_upwards [h0, ae_mono (Measure.restrict_mono hsub le_rfl) h3] with s a1 a2
    rw [← a2, a1]
  have h5 : EqOn (fun s => G (Real.exp (-s))) (fun _ => (0 : ℝ)) (Ioo a b) :=
    Measure.eqOn_open_of_ae_eq h4 isOpen_Ioo (fun s hs => (comp_ana h1 (hsub hs)).continuousAt.continuousWithinAt) continuousOn_const
  set c := (a + b) / 2 with hc
  have hcm : c ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have h6 : ∀ᶠ z in 𝓝 (Real.exp (-c)), G z = 0 := by
    have hl : ContinuousAt (fun z => -Real.log z) (Real.exp (-c)) := (Real.continuousAt_log (Real.exp_pos _).ne').neg
    have hl2 : -Real.log (Real.exp (-c)) = c := by rw [Real.log_exp, neg_neg]
    filter_upwards [hl.preimage_mem_nhds (by rw [hl2]; exact Ioo_mem_nhds hcm.1 hcm.2), Ioi_mem_nhds (Real.exp_pos (-c))] with z hz hz0
    have := h5 hz
    simp only [neg_neg] at this
    rwa [Real.exp_log hz0] at this
  have h7 := AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := G) (U := Ico (0 : ℝ) 1) h1 isPreconnected_Ico (exp_neg_mem (hsub hcm)) h6
  refine Lp.ext ?_
  filter_upwards [h3, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ))), ae_restrict_mem measurableSet_Ioi] with s a1 a2 a3
  rw [a1, a2]; exact h7 (exp_neg_mem a3)

theorem uniq' (hmn : m ≤ n) {K : Set ℝ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hK : Disjoint (Ioo a b) K) :
    ∀ h ∈ Nn m (2 * n), (∀ᵐ s ∂volume.restrict (Ioi 0), s ∉ K → h s = 0) → h = 0 := fun h hh h0 => by
  refine uniq hmn hh ha hab ?_
  have hsub : Ioo a b ⊆ Ioi (0 : ℝ) := fun x hx => ha.trans_lt hx.1
  filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) h0, ae_restrict_mem measurableSet_Ioo] with s a1 a2
  exact a1 (disjoint_left.1 hK a2)

theorem bounded (hmn : m ≤ n) {Y : ℝ} (hY : 0 < Y) :
    means (leftGraph m (2 * n)) (Ioo 0 Y) = univ ∧ cost (leftGraph m (2 * n)) (Ioo 0 Y) < ⊤ :=
  finite_of hmn measurableSet_Ioo (fun _ hx => hx.1) (uniq' hmn hY.le (lt_add_one Y) (disjoint_left.2 fun _ h1 h2 => lt_asymm h1.1 h2.2))

theorem interior (hmn : m ≤ n) {a b : ℝ} (ha : 0 < a) (_hab : a < b) :
    means (leftGraph m (2 * n)) (Icc a b) = univ ∧ cost (leftGraph m (2 * n)) (Icc a b) < ⊤ :=
  finite_of hmn measurableSet_Icc (fun _ hx => ha.trans_le hx.1) (uniq' hmn le_rfl ha (disjoint_left.2 fun _ h1 h2 => not_lt.2 h2.1 h1.2))

end PrescribedMean.LeftObs
