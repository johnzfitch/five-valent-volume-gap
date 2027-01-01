/-
A pair of the domain that vanishes near both corners and has support in bounded `s` is a graph limit of test functions (Lemma 4.1 of
`patterns.tex`).
-/
import HalfStrip.RegularCut

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

variable {m n lam c : ℝ} {closed : Prop}

/-- If the double primitive of `h` is zero from `s = b` on, then `h` is zero there. -/
theorem ae_zero_of_dprim_zero {b : ℝ} {h : ℝ × ℝ → ℝ} (hL : ∀ S, IntegrableOn h (box S Real.pi))
    (h0 : ∀ s t, b ≤ s → t ∈ Icc 0 Real.pi → dprim h (s, t) = 0) : ∀ᵐ p ∂volume.restrict strip, b < p.1 → h p = 0 := by
  have hU : MeasurableSet {p : ℝ × ℝ | p.1 ≤ b} := measurableSet_le (by fun_prop) (by fun_prop)
  have h1 : ∀ N : ℕ, h =ᵐ[volume.restrict (box N Real.pi)] {p : ℝ × ℝ | p.1 ≤ b}.indicator h := fun N => by
    refine ae_eq_of_dprim N.cast_nonneg Real.pi_pos.le (hL N) ((hL N).indicator hU) fun s hs t ht => ?_
    have e : box s t ∩ {p : ℝ × ℝ | p.1 ≤ b} = box (min s b) t := by
      ext p; simp only [box, mem_inter_iff, mem_prod, mem_Ioc, mem_ofPred_eq, le_min_iff]; tauto
    have e1 : dprim ({p : ℝ × ℝ | p.1 ≤ b}.indicator h) (s, t) = dprim h (min s b, t) := by
      simp only [dprim]; rw [setIntegral_indicator hU, e]
    rw [e1]
    rcases le_total s b with h2 | h2
    · rw [min_eq_left h2]
    · rw [min_eq_right h2, h0 s t h2 ht, h0 b t le_rfl ht]
  filter_upwards [ae_all_iff.2 fun N : ℕ => box_strip (h1 N), ae_restrict_mem measurableSet_strip] with p h2 h3 h4
  obtain ⟨N, hN⟩ := exists_nat_ge p.1
  rw [h2 N ⟨⟨h3.1, hN⟩, h3.2.1, h3.2.2.le⟩]
  exact indicator_of_notMem (s := {p : ℝ × ℝ | p.1 ≤ b}) (fun h5 => absurd h5 (not_le.2 h4)) h

theorem regular_local_aux {q : H × H} (hq : InDomain m n lam c closed q)
    (hr : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q.1 p = 0) {s₀ : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q.1 p = 0) : q ∈ stripGraph m n lam c closed := by
  obtain ⟨F, hF, hqF, -, -, hw, -, hI⟩ := hq
  obtain ⟨r, hr, hrq⟩ := hr
  have hpi := Real.pi_pos
  have hFr : ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → F p = 0 :=
    eq_zero_of_ae hF (isOpen_corners r) (by filter_upwards [hqF, hrq] with p h1 h2 h3; rw [← h1]; exact h2 h3)
  have hFs : ∀ p ∈ closedStrip, s₀ < p.1 → F p = 0 :=
    eq_zero_of_ae hF (U := {p | s₀ < p.1}) (isOpen_lt (by fun_prop) (by fun_prop))
      (by filter_upwards [hqF, h0] with p h1 h2 h3; rw [← h1]; exact h2 (le_of_lt h3))
  set h : ℝ × ℝ → ℝ := fun p => (q.2 p - potential m n lam c p * F p) / 2 with hh
  have hL : ∀ S, MemLp h 2 (volume.restrict (box S Real.pi)) := memLp_mixed hF hr hFr
  have hd : ∀ {s t : ℝ}, 0 ≤ s → t ∈ Icc 0 Real.pi → F (s, t) = dprim h (s, t) := fun hs ht => dprim_of_domain hI hs ht
  set a := max s₀ 1 with ha
  have ha1 : 1 ≤ a := le_max_right _ _
  have hS : 0 ≤ a + 1 := by linarith
  obtain ⟨φ, ψ, hφ, hψ, hφ0, ⟨ρ, hρ, hρ1, h1⟩, h2⟩ := exists_weight hr
  have hα : ContDiff ℝ ∞ (cutoff a) := contDiff_cutoff a (n := ⊤)
  -- the weight and its bounds
  have hθc : Continuous fun p : ℝ × ℝ => cutoff a p.1 - φ p.1 * ψ p.2 :=
    (hα.continuous.comp continuous_fst).sub ((hφ.continuous.comp continuous_fst).mul (hψ.continuous.comp continuous_snd))
  have hθ0 : ∀ p ∈ closedStrip, (dist p (0, 0) < ρ ∨ dist p (0, Real.pi) < ρ) → cutoff a p.1 - φ p.1 * ψ p.2 = 0 := fun p hp h => by
    have : p.1 < ρ := (abs_lt.1 (h.elim (fun h => (dist_corner_lt.1 h).1) fun h => (dist_corner_lt.1 h).1)).2
    rw [h1 p hp h, cutoff_one (by linarith), sub_self]
  have hθF : ∀ p ∈ closedStrip, (cutoff a p.1 - φ p.1 * ψ p.2) * F p = F p := fun p hp => by
    rcases h2 p hp with h | h
    · rcases le_or_gt p.1 a with h' | h'
      · rw [h, cutoff_one h', sub_zero, one_mul]
      · rw [hFs p hp ((le_max_left _ _).trans_lt h'), mul_zero]
    · rw [hFr p hp h, mul_zero]
  obtain ⟨M, hM0, hM⟩ := exists_bound hθc.continuousOn (a + 1)
  obtain ⟨C, hC0, hC⟩ := exists_potential_bound m n lam c (a + 1) hρ
  have hVθ : ∀ p ∈ box (a + 1) Real.pi, |potential m n lam c p * (cutoff a p.1 - φ p.1 * ψ p.2)| ≤ C * M := fun p hp => by
    by_cases h : dist p (0, 0) < ρ ∨ dist p (0, Real.pi) < ρ
    · rw [hθ0 p (box_subset_closedStrip _ hp) h, mul_zero, abs_zero]; positivity
    · rw [not_or, not_lt, not_lt] at h
      rw [abs_mul]
      exact mul_le_mul (hC p ⟨Ioc_subset_Icc_self hp.1, Ioc_subset_Icc_self hp.2⟩ h.1 h.2) (hM p hp) (abs_nonneg _) hC0
  have up : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ 1 f := fun hf => hf.of_le (by exact_mod_cast le_top)
  obtain ⟨K, hK⟩ := exists_weight_op hS hpi.le (up hα) (up hφ) (up hψ)
  obtain ⟨Ψ, hΨ⟩ := exists_regular_op (m := m) (n := n) (lam := lam) (c := c) hS hM0 (mul_nonneg hC0 hM0) hθc.measurable hM hVθ K
  -- the mixed derivative as an element of `L²`
  set u := (hL (a + 1)).toLp h with hu
  have hue : u =ᵐ[volume.restrict (box (a + 1) Real.pi)] h := (hL (a + 1)).coeFn_toLp
  have hud : ∀ s ∈ Icc 0 (a + 1), ∀ t ∈ Icc 0 Real.pi, dprim u (s, t) = F (s, t) := fun s hs t ht => by
    rw [dprim_congr hue hs.2 ht.2, hd hs.1 ht]
  have hKu : K u =ᵐ[volume.restrict (box (a + 1) Real.pi)] h := by
    refine ae_eq_of_dprim hS hpi.le ((Lp.memLp _).integrable one_le_two) ((hL _).integrable one_le_two) fun s hs t ht => ?_
    rw [hK u s hs t ht, hud s hs t ht, ← hd hs.1 ht]
    exact hθF (s, t) ⟨hs.1, ht⟩
  have hmem := regular_op_mem (closed := closed) hS hα hφ hψ (fun s hs => cutoff_zero hs) (fun s hs => hφ0 s (by linarith))
    ⟨ρ, hρ, hθ0⟩ hK hΨ u fun hc s hs => by rw [hud s hs _ ⟨hpi.le, le_rfl⟩, hw hc s hs.1]
  have hz := ae_zero_of_dprim_zero (b := a + 1) (fun S => (hL S).integrable one_le_two) fun s t hs ht => by
    rw [← hd (hS.trans hs) ht]
    exact hFs (s, t) ⟨hS.trans hs, ht⟩ (by have := le_max_left s₀ 1; simp only; linarith)
  have hθd : ∀ p ∈ box (a + 1) Real.pi, (cutoff a p.1 - φ p.1 * ψ p.2) * dprim u p = F p := fun p hp => by
    have := hud p.1 ⟨hp.1.1.le, hp.1.2⟩ p.2 ⟨hp.2.1.le, hp.2.2⟩
    rw [show dprim u p = F p from this, hθF p (box_subset_closedStrip _ hp)]
  have hout : ∀ p ∈ strip, p ∉ box (a + 1) Real.pi → a + 1 < p.1 := fun p hp h =>
    not_le.1 fun h5 => h ⟨⟨hp.1, h5⟩, hp.2.1, hp.2.2.le⟩
  have hF0 : ∀ p ∈ strip, a + 1 < p.1 → F p = 0 := fun p hp h => hFs p (strip_subset_closedStrip hp) (by
    have := le_max_left s₀ 1; linarith)
  have : Ψ u = q := by
    refine Prod.ext (Lp.ext ?_) (Lp.ext ?_)
    · filter_upwards [(hΨ u).1, hqF, ae_restrict_mem measurableSet_strip] with p b1 b2 b3
      rw [b1, b2]
      by_cases hp : p ∈ box (a + 1) Real.pi
      · rw [indicator_of_mem hp, hθd p hp]
      · rw [indicator_of_notMem hp, hF0 p b3 (hout p b3 hp)]
    · filter_upwards [(hΨ u).2, box_strip hKu, hz, ae_restrict_mem measurableSet_strip] with p b1 b2 b3 b4
      have e : q.2 p = 2 * h p + potential m n lam c p * F p := by simp only [hh]; ring
      rw [b1, e]
      by_cases hp : p ∈ box (a + 1) Real.pi
      · rw [indicator_of_mem hp, hθd p hp, b2 hp]
      · rw [indicator_of_notMem hp, b3 (hout p b4 hp), hF0 p b4 (hout p b4 hp)]; ring
  rwa [this] at hmem

theorem regular_split_aux {q : H × H} (hq : InDomain m n lam c closed q)
    (hr : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q.1 p = 0) {s₁ : ℝ} (hs : 0 < s₁) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ InDomain m n lam c closed q₁ ∧ InDomain m n lam c closed q₂ ∧
      (∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₁.1 p = 0) ∧
      (∃ s₀, ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q₁.1 p = 0) ∧ ∀ᵐ p ∂volume.restrict strip, p.1 < s₁ → q₂.1 p = 0 := by
  obtain ⟨r, hr, hrq⟩ := hr
  obtain ⟨F, hF, hqF, h3, h4, hw, h5, hI⟩ := id hq
  have hFr : ∀ p ∈ closedStrip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → F p = 0 :=
    eq_zero_of_ae hF (isOpen_corners r) (by filter_upwards [hqF, hrq] with p h1 h2 h3; rw [← h1]; exact h2 h3)
  obtain ⟨q₁, h1, h2⟩ := cut_domain hF hqF h3 h4 hw h5 hI (memLp_mixed hF hr hFr) hs.le
  refine ⟨q₁, q - q₁, (add_sub_cancel _ _).symm, h1, InDomain.sub hq h1, ⟨r, hr, ?_⟩, ⟨s₁ + 1, ?_⟩, ?_⟩
  · filter_upwards [h2, ae_restrict_mem measurableSet_strip] with p h3 h4 h5
    rw [h3, hFr p (strip_subset_closedStrip h4) h5, mul_zero]
  · filter_upwards [h2] with p h3 h4
    rw [h3, cutoff_zero h4, zero_mul]
  · filter_upwards [h2, hqF, Lp.coeFn_sub q.1 q₁.1] with p h3 h4 h5 h6
    rw [Prod.fst_sub, h5, Pi.sub_apply, h3, h4, cutoff_one h6.le, one_mul, sub_self]

end HalfStrip.Corner
