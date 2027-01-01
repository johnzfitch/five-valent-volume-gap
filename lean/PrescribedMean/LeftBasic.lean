/-
The left end, part 1: the graph of the left end is the graph of the half-strip for `c = 0`, and pairs of the domain with support in bounded `s`
are limits of test functions. For a free wall this uses the splitting of `HalfStrip/FreeCornerMain.lean` with the support of the localised part.
-/
import PrescribedMean.Defs
import HalfStrip.Domain
import HalfStrip.TailClosed

namespace PrescribedMean.LeftBasic

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner HalfStrip.FreeCorner

theorem leftGraph_eq (m dn : ℕ) : leftGraph m dn = stripGraph m (dn / 2) 0 0 (Even dn) := rfl

theorem cyl_eq : cyl (Ioi 0) = strip := rfl

/-- The free corner, `HalfStrip.corner_free` with the support of the localised pair. -/
theorem corner_free_support {h : ℕ} {m lam c : ℝ} {q : H × H} (hq : InDomain m (h + 1 / 2) lam c False q)
    (h0 : ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, dist p (0, 0) < r → q.1 p = 0) :
    ∃ q₁ q₂ : H × H, q = q₁ + q₂ ∧ q₁ ∈ stripGraph m (h + 1 / 2) lam c False ∧ InDomain m (h + 1 / 2) lam c False q₂ ∧
      (∀ᵐ p ∂volume.restrict strip, 2 ≤ p.1 → q₁.1 p = 0) ∧ ∃ r > (0 : ℝ), ∀ᵐ p ∂volume.restrict strip, (dist p (0, 0) < r ∨ dist p (0, Real.pi) < r) → q₂.1 p = 0 := by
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
    rw [cutoff_zero (by linarith), zero_mul]
  filter_upwards [e1', hqF, Lp.coeFn_sub q.1 q₁.1, ae_restrict_mem measurableSet_strip] with p a1 a2 a3 a4 a5
  rw [Prod.fst_sub, a3, Pi.sub_apply, a1, a2]
  simp only [hF₁]
  rcases a5 with a5 | a5
  · rw [hF0 p (strip_subset_closedStrip a4) (a5.trans_le (min_le_left _ _))]; ring
  · obtain ⟨b1, b2⟩ := dist_corner_lt.1 (a5.trans_le (min_le_right _ _))
    rw [abs_lt] at b1 b2
    rw [cutoff_one (by linarith), wcut_one (by linarith)]; ring


/-- A pair of the domain with zero traces at both walls is a limit of test functions. -/
theorem mem_of_closed {m n : ℕ} {lam c : ℝ} {q : H × H} (hq : InDomain m n lam c True q) : q ∈ stripGraph m n lam c True := by
  obtain ⟨q₁, q₂, rfl, h1, h2, -, h3⟩ := corner_closed m hq one_pos
  refine add_mem h1 ?_
  obtain ⟨p₁, p₂, rfl, h4, h5, h6⟩ := corner_closed_right n h2 h3
  refine add_mem h4 ?_
  obtain ⟨a, b, rfl, b1, b2, b3, ⟨s₀, b4⟩, b5⟩ := regular_split h5 h6 one_pos
  exact add_mem (regular_local b1 b3 b4) (Tail.closed_main b2 trivial one_pos b5)

/-- A pair of the domain with a free wall and support in bounded `s` is a limit of test functions. -/
theorem mem_of_free {m h : ℕ} {lam c : ℝ} {q : H × H} (hq : InDomain m (h + 1 / 2) lam c False q) {s₀ : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q.1 p = 0) : q ∈ stripGraph m (h + 1 / 2) lam c False := by
  obtain ⟨q₁, q₂, rfl, h1, h2, h2', h3⟩ := corner_closed m hq one_pos
  refine add_mem h1 ?_
  obtain ⟨p₁, p₂, rfl, h4, h5, h5', h6⟩ := corner_free_support h2 h3
  refine add_mem h4 (regular_local h5 h6 (s₀ := max s₀ 2) ?_)
  filter_upwards [h0, h2', h5', Lp.coeFn_add q₁.1 (p₁ + p₂).1, Lp.coeFn_add p₁.1 p₂.1, ae_restrict_mem measurableSet_strip]
    with p a1 a2 a3 a4 a5 a6 hp
  have b1 := a1 ((le_max_left _ _).trans hp)
  have hp2 := (le_max_right _ _).trans hp
  have b2 := a2 (by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_of_le_left (by rw [sub_zero]; exact (by linarith : (1 : ℝ) ≤ p.1).trans (le_abs_self _)))
  rw [Prod.fst_add, a4, Pi.add_apply, b2, zero_add, Prod.fst_add, a5, Pi.add_apply, a3 hp2, zero_add] at b1
  exact b1

end PrescribedMean.LeftBasic
