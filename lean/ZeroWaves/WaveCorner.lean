/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the left end at `c = 0`: a pair of the domain with bounded support in `s` is in the closed graph. The two
statements at the corner `(0, π)` are those of `HalfStrip`, with the support of the part at the corner.
-/
import HalfStrip.FreeCornerData
import HalfStrip.Domain

namespace ZeroWaves.Corn

open MeasureTheory Set Filter Topology HalfStrip.Corner
open HalfStrip HalfStrip.FreeCorner

theorem corner_closed_sup (n : ℕ) {m lam c : ℝ} {q : H × H} (hq : InDomain m n lam c True q)
    (h0 : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q.1 p = 0) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m n lam c True ∧ InDomain m n lam c True q₂ ∧
      (∀ᵐ p ∂volume.restrict strip, 2 ≤ p.1 → q₁.1 p = 0) ∧
      ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₂.1 p = 0 := by
  obtain ⟨T, hT1, -, hTT, hT⟩ := exists_reflection
  obtain ⟨r₀, hr₀, h0⟩ := h0
  obtain ⟨p₁, p₂, hp, h1, h2, h3, r, hr, h4⟩ := corner_closed n ((hT m n lam c).1 q hq) one_pos
  have hback : ∀ x : ℝ, - -x = x := neg_neg
  refine ⟨T p₁, T p₂, ?_, ?_, ?_, ?_, min (min r₀ r) 1, lt_min (lt_min hr₀ hr) one_pos, ?_⟩
  · rw [← map_add, ← hp, hTT]
  · simpa only [hback] using (hT n m (-lam) c).2 p₁ h1
  · simpa only [hback] using (hT n m (-lam) c).1 p₂ h2
  · filter_upwards [hT1 p₁, ae_reflect h3, ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioo)] with p a1 a2 a3 a4
    rw [a1]
    refine a2 ?_
    rw [Prod.dist_eq, Real.dist_eq, sub_zero]
    exact (by linarith [le_abs_self p.1] : (1 : ℝ) ≤ |p.1|).trans (le_max_left _ _)
  · have hq' : T p₂ = q - T p₁ := by rw [eq_sub_iff_add_eq, add_comm, ← map_add, ← hp, hTT]
    have h5 : (T p₂).1 =ᵐ[volume.restrict strip] fun p => q.1 p - (T p₁).1 p := by
      rw [hq']
      exact Lp.coeFn_sub q.1 (T p₁).1
    filter_upwards [h0, h5, hT1 p₁, hT1 p₂, ae_reflect h3, ae_reflect h4] with p e1 e2 e3 e4 e5 e6 hp
    rcases hp with hp | hp
    · rw [e2, e1 (hp.trans_le ((min_le_left _ _).trans (min_le_left _ _))), e3, e5 ?_, sub_zero]
      rw [dist_reflect]
      have h7 := dist_triangle ((0, 0) : ℝ × ℝ) p (0, Real.pi)
      have h8 : dist ((0, 0) : ℝ × ℝ) (0, Real.pi) = Real.pi := by simp [Prod.dist_eq, Real.pi_pos.le, abs_of_pos Real.pi_pos]
      have h9 := hp.trans_le (min_le_right _ _)
      rw [dist_comm p] at h9
      linarith [Real.pi_gt_three]
    · rw [e4, e6]
      rw [dist_reflect]
      exact hp.trans_le ((min_le_left _ _).trans (min_le_right _ _))

theorem corner_free_sup {h m : ℕ} {lam c : ℝ} {q : H × H} (hq : InDomain m (h + 1 / 2) lam c False q)
    (h0 : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q.1 p = 0) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m (h + 1 / 2) lam c False ∧ InDomain m (h + 1 / 2) lam c False q₂ ∧
      (∀ᵐ p ∂volume.restrict strip, 2 ≤ p.1 → q₁.1 p = 0) ∧
      ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₂.1 p = 0 := by
  obtain ⟨F, hF, hqF, h3, h4, -, h5, h6⟩ := id hq
  obtain ⟨r, hr, h0⟩ := h0
  have hpi := Real.pi_gt_three
  have hF0 : ∀ p ∈ closedStrip, dist p (0, 0) < r → F p = 0 :=
    eq_zero_of_ae hF (U := {p | dist p (0, 0) < r}) (isOpen_lt (by fun_prop) continuous_const)
      (by filter_upwards [hqF, h0] with p h1 h2 h3; rw [← h1]; exact h2 h3)
  set g := mixed h m lam c q.2 F with hgd
  have hg : ∀ S, ∀ T < Real.pi, MemLp g 2 (volume.restrict (box S T)) := fun S T hT => memLp_mixed_below hF hr hF0 S hT
  have hd : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → F (s, t) = dprim g (s, t) := fun s t hs ht => dprim_of_domain h6 hs ht
  have hg1 : ∀ S, 0 ≤ S → IntegrableOn g (box S Real.pi) := fun S hS => (h6 S Real.pi hS ⟨by linarith, le_rfl⟩).1.div_const 2
  have hu : ∀ S, MemLp (topData h g F) 2 (volume.restrict (box S Real.pi)) := memLp_topData hF hg
  obtain ⟨Ψ, hΨ⟩ := exists_corner_op h m lam c
  set q₁ := Ψ ((hu 2).toLp _) with hq₁
  obtain ⟨e1, e2⟩ := hΨ ((hu 2).toLp _) (topData h g F) (by
    filter_upwards [(hu 2).coeFn_toLp] with p hp
    rw [hp]
    rcases lt_or_ge p.2 (3 / 2) with h7 | h7
    · rw [topData_low h7, mul_zero]
    · rw [upper_one h7, one_mul])
  have hχ : ContDiff ℝ 1 (cutoff 1) := contDiff_cutoff 1 (n := 1)
  have hχd : Continuous (deriv (cutoff 1)) := hχ.continuous_deriv le_rfl
  have hθ : Continuous wcut := (contDiff_wcut (n := 1)).continuous
  have hR : ∀ p ∈ strip, rop h (topData h g F) p = wcut p.2 * F p := fun p hp => rop_topData hg hd hg1 hp.1 hp.2.1 hp.2.2
  -- the localised function
  set F₁ : ℝ × ℝ → ℝ := fun p => cutoff 1 p.1 * (wcut p.2 * F p) with hF₁
  have hF₁c : ContinuousOn F₁ closedStrip :=
    (hχ.continuous.comp continuous_fst).continuousOn.mul ((hθ.comp continuous_snd).continuousOn.mul hF)
  have e1' : q₁.1 =ᵐ[volume.restrict strip] F₁ := by
    filter_upwards [e1, ae_restrict_mem measurableSet_strip] with p h1 h2
    rw [h1, hR p h2]
  have hle : ∀ p, |F₁ p| ≤ |F p| := fun p => by
    simp only [hF₁]
    rw [abs_mul, abs_mul]
    exact (mul_le_of_le_one_left (by positivity) (abs_cutoff_le 1 p.1)).trans (mul_le_of_le_one_left (abs_nonneg _) (abs_wcut_le p.2))
  -- its mixed derivative
  set w : ℝ × ℝ → ℝ := fun p => cutoff 1 p.1 * topMixed g p + deriv (cutoff 1) p.1 * sprim (topMixed g) p with hw
  have hwi : ∀ s, 0 ≤ s → IntegrableOn w (box s Real.pi) := fun s hs =>
    (Integrable.bdd_mul (c := 1) (integrableOn_topMixed hg (hg1 s hs)) (hχ.continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => abs_cutoff_le 1 p.1)).add ((memLp_fst_mul hχd (sprim_topMixed hg hd hg1 hs (hu s)).2).integrable one_le_two)
  have hwd : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → dprim w (s, t) = F₁ (s, t) := fun s t hs ht => by
    have a1 := integrableOn_topMixed hg (hg1 s hs)
    have hc : ContinuousOn (fun t => wcut t * F (s, t)) (Icc 0 Real.pi) :=
      hθ.continuousOn.mul (hF.comp (by fun_prop) fun t ht => ⟨hs, ht⟩)
    have a2 := dprim_wall a1 hc (fun t h7 h8 => dprim_topMixed hg hd hs h7 h8) t ht
    rw [hw, dprim_cutoff' hχ (a1.mono_set (box_mono le_rfl ht.2)) ((hwi s hs).mono_set (box_mono le_rfl ht.2)), a2]
  have hwe : ∀ᵐ p ∂volume.restrict strip, 2 * w p = q₁.2 p - potential m (h + 1 / 2) lam c p * F₁ p := by
    filter_upwards [e2, strip_box (sprim_topMixed hg hd hg1 zero_le_two (hu 2)).1, ae_restrict_mem measurableSet_strip] with p h1 h2 h7
    rw [h1]
    rcases le_or_gt p.1 2 with h8 | h8
    · have a1 : potential m (h + 1 / 2) lam c p * (wcut p.2 * F p) = 2 * (rest h m lam c p + fw h p) * (wcut p.2 * F p) := by
        by_cases h9 : 1 / 2 ≤ p.2
        · rw [rest, indicator_of_mem (show p ∈ {p : ℝ × ℝ | 1 / 2 ≤ p.2} from h9)]; ring
        · rw [wcut_zero (by linarith)]; ring
      have a2 : topData h g F p = topMixed g p + fw h p * (wcut p.2 * F p) := rfl
      simp only [hw, hF₁, second]
      rw [hR p h7, h2 h8]
      linear_combination cutoff 1 p.1 * a1 - 2 * cutoff 1 p.1 * a2
    · rw [second_zero h8]
      simp only [hw, hF₁]
      rw [cutoff_zero (by linarith), deriv_cutoff_zero (by linarith)]; ring
  have hD : InDomain m (h + 1 / 2) lam c False q₁ := by
    refine ⟨F₁, hF₁c, e1', fun t ht => by simp only [hF₁, h3 t ht, mul_zero], fun s hs => by simp only [hF₁, h4 s hs, mul_zero],
      fun h => h.elim, ?_, fun s t hs ht => ?_⟩
    · obtain ⟨α, hα, C, hC⟩ := h5
      exact ⟨α, hα, C, fun p hp => ⟨fun h => (hle p).trans ((hC p hp).1 h), fun h => (hle p).trans ((hC p hp).2 h)⟩⟩
    · have hae := ae_mono ((Measure.restrict_mono (box_mono (le_refl s) ht.2) le_rfl).trans (restrict_box_le s)) hwe
      have hi := ((hwi s hs).mono_set (box_mono le_rfl ht.2)).const_mul 2
      refine ⟨hi.congr hae, ?_⟩
      rw [← hwd s t hs ht]
      have a1 : ∫ p in Ioc 0 s ×ˢ Ioc 0 t, (q₁.2 p - potential m (h + 1 / 2) lam c p * F₁ p) = 2 * dprim w (s, t) :=
        (integral_congr_ae hae).symm.trans (integral_const_mul _ _)
      rw [a1]; ring
  refine ⟨q₁, q - q₁, (add_sub_cancel _ _).symm, corner_op_mem hΨ _, InDomain.sub hq hD, ?_, min r (1 / 2), lt_min hr (by norm_num), ?_⟩
  · filter_upwards [e1'] with p a1 a2
    rw [a1]
    simp only [hF₁]
    rw [cutoff_zero (by linarith)]; ring
  filter_upwards [e1', hqF, Lp.coeFn_sub q.1 q₁.1, ae_restrict_mem measurableSet_strip] with p a1 a2 a3 a4 a5
  rw [Prod.fst_sub, a3, Pi.sub_apply, a1, a2]
  simp only [hF₁]
  rcases a5 with a5 | a5
  · rw [hF0 p (strip_subset_closedStrip a4) (a5.trans_le (min_le_left _ _))]; ring
  · obtain ⟨b1, b2⟩ := dist_corner_lt.1 (a5.trans_le (min_le_right _ _))
    rw [abs_lt] at b1 b2
    rw [cutoff_one (by linarith), wcut_one (by linarith)]; ring


theorem small_support {ρ : ℝ} {f : ℝ × ℝ → ℝ} (h : ∀ᵐ p ∂volume.restrict strip, ρ ≤ dist p (0, 0) → f p = 0) (hρ : ρ ≤ 2) :
    ∀ᵐ p ∂volume.restrict strip, 2 ≤ p.1 → f p = 0 := by
  filter_upwards [h] with p a1 a2
  refine a1 ?_
  rw [Prod.dist_eq, Real.dist_eq, sub_zero]
  exact (by linarith [le_abs_self p.1] : ρ ≤ |p.1|).trans (le_max_left _ _)

theorem support_sub {b : ℝ} {q₁ q₂ : H × H} (h : ∀ᵐ p ∂volume.restrict strip, b ≤ p.1 → (q₁ + q₂).1 p = 0) (h1 : ∀ᵐ p ∂volume.restrict strip, 2 ≤ p.1 → q₁.1 p = 0) :
    ∀ᵐ p ∂volume.restrict strip, max b 2 ≤ p.1 → q₂.1 p = 0 := by
  filter_upwards [h, h1, Lp.coeFn_add q₁.1 q₂.1] with p a1 a2 a3 a4
  have b1 := a1 ((le_max_left _ _).trans a4)
  rw [Prod.fst_add, a3, Pi.add_apply, a2 ((le_max_right _ _).trans a4), zero_add] at b1
  exact b1

/-- **Bounded support.** -/
theorem mem_local {m dn : ℕ} {lam c : ℝ} {q : H × H} (hq : InDomain m (dn / 2) lam c (Even dn) q) {b : ℝ}
    (hb : ∀ᵐ p ∂volume.restrict strip, b ≤ p.1 → q.1 p = 0) : q ∈ stripGraph m (dn / 2) lam c (Even dn) := by
  obtain ⟨q₁, q₂, rfl, h1, h2, h0, h3⟩ := corner_closed m hq one_pos
  have hb2 := support_sub hb (small_support h0 one_le_two)
  refine add_mem h1 ?_
  rcases Nat.even_or_odd' dn with ⟨k, rfl | rfl⟩
  · have e1 : ((2 * k : ℕ) : ℝ) / 2 = k := by push_cast; ring
    have e2 : Even (2 * k) = True := eq_true (even_two_mul k)
    rw [e1, e2] at h2 ⊢
    obtain ⟨p₁, p₂, rfl, h4, h5, h7, h6⟩ := corner_closed_sup k h2 h3
    exact add_mem h4 (regular_local h5 h6 (support_sub hb2 h7))
  · have e1 : ((2 * k + 1 : ℕ) : ℝ) / 2 = k + 1 / 2 := by push_cast; ring
    have e2 : Even (2 * k + 1) = False := eq_false (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))
    rw [e1, e2] at h2 ⊢
    obtain ⟨p₁, p₂, rfl, h4, h5, h7, h6⟩ := corner_free_sup h2 h3
    exact add_mem h4 (regular_local h5 h6 (support_sub hb2 h7))

end ZeroWaves.Corn
