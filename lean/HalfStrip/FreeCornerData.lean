/-
The localisation of a pair of the domain at the free corner ("Localising in the right order", `patterns.tex`): for a member `F` of the domain
that vanishes near `(0, 0)` the function `θ(t) F` solves the model equation at the corner `(0, π)` with data in `L²` of each box.
-/
import HalfStrip.FreeCornerGraph
import HalfStrip.RegularCut

namespace HalfStrip.FreeCorner

open MeasureTheory Set Filter Topology HalfStrip.Corner
open scoped ContDiff

/-- An identity for a double primitive extends to the wall `t = π`. -/
theorem dprim_wall {w : ℝ × ℝ → ℝ} {s : ℝ} (hw : IntegrableOn w (box s Real.pi)) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 Real.pi))
    (h : ∀ t, 0 ≤ t → t < Real.pi → dprim w (s, t) = f t) : ∀ t ∈ Icc 0 Real.pi, dprim w (s, t) = f t := by
  have hpi := Real.pi_pos
  have hi := hw
  rw [IntegrableOn, restrict_box_eq] at hi
  have h1 : ContinuousOn (fun t => ∫ y in Ioc 0 t, ∫ x in Ioc 0 s, w (x, y)) (Icc 0 Real.pi) :=
    intervalIntegral.continuousOn_primitive ((integrableOn_Icc_iff_integrableOn_Ioc (by simp)).2 hi.integral_prod_right)
  have h2 : ContinuousOn (fun t => dprim w (s, t)) (Icc 0 Real.pi) := h1.congr fun t ht => by
    have hi' := hw.mono_set (box_mono le_rfl ht.2)
    rw [IntegrableOn, restrict_box_eq] at hi'
    simp only [dprim]
    rw [restrict_box_eq, integral_prod_symm _ hi']
  have h3 : EqOn (fun t => dprim w (s, t)) f (Ico 0 Real.pi) := fun t ht => h t ht.1 ht.2
  exact h3.of_subset_closure h2 hf Ico_subset_Icc_self (by rw [closure_Ico hpi.ne])

/-- The product rule for a cutoff in `s` and integrable functions. -/
theorem dprim_cutoff' {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) {s t : ℝ} {h : ℝ × ℝ → ℝ} (hh : IntegrableOn h (box s t))
    (h1 : IntegrableOn (fun q => χ q.1 * h q + deriv χ q.1 * sprim h q) (box s t)) :
    dprim (fun q => χ q.1 * h q + deriv χ q.1 * sprim h q) (s, t) = χ s * dprim h (s, t) := by
  have hsl := slice_integrable hh
  rw [IntegrableOn, restrict_box_eq] at h1 hh
  simp only [dprim]
  rw [restrict_box_eq, integral_prod_symm _ h1, integral_prod_symm _ hh, ← integral_const_mul]
  exact integral_congr_ae (hsl.mono fun y hy => integral_cutoff hχ hy)

/-- The cutoff in `t` of the pair: zero up to `t = 3/2` and one from `t = 5/2` on. -/
noncomputable def wcut (t : ℝ) : ℝ := 1 - cutoff (3 / 2) t

theorem contDiff_wcut {n : ℕ∞} : ContDiff ℝ n wcut := contDiff_const.sub (contDiff_cutoff _)

theorem wcut_zero {t : ℝ} (ht : t ≤ 3 / 2) : wcut t = 0 := by rw [wcut, cutoff_one ht, sub_self]

theorem wcut_one {t : ℝ} (ht : 5 / 2 ≤ t) : wcut t = 1 := by rw [wcut, cutoff_zero (by linarith), sub_zero]

theorem abs_wcut_le (t : ℝ) : |wcut t| ≤ 1 := by
  have h1 := Real.smoothTransition.nonneg (3 / 2 + 1 - t)
  have h2 := Real.smoothTransition.le_one (3 / 2 + 1 - t)
  rw [wcut, cutoff, abs_le]; constructor <;> linarith

theorem deriv_wcut_low {t : ℝ} (ht : t < 3 / 2) : deriv wcut t = 0 := by
  have : wcut =ᶠ[𝓝 t] fun _ => 0 := (eventually_lt_nhds ht).mono fun y hy => wcut_zero (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

theorem deriv_wcut_high {t : ℝ} (ht : 5 / 2 < t) : deriv wcut t = 0 := by
  have : wcut =ᶠ[𝓝 t] fun _ => 1 := (eventually_gt_nhds ht).mono fun y hy => wcut_one (le_of_lt hy)
  rw [this.deriv_eq, deriv_const]

variable {h : ℕ} {m lam c : ℝ}

/-- The mixed derivative of `F` for the pair `(F, G)`. -/
noncomputable def mixed (h : ℕ) (m lam c : ℝ) (G F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (G p - potential m (h + 1 / 2) lam c p * F p) / 2

/-- The mixed derivative of `θ F`, if `g` is the one of `F`. -/
noncomputable def topMixed (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := wcut p.2 * g p + deriv wcut p.2 * tprim id g p

/-- The data of `θ F`. -/
noncomputable def topData (h : ℕ) (g F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := topMixed g p + fw h p * (wcut p.2 * F p)

theorem topData_low {g F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p.2 < 3 / 2) : topData h g F p = 0 := by
  rw [topData, topMixed, wcut_zero hp.le, deriv_wcut_low hp]; ring

/-- Below each height `T < π` the mixed derivative is square integrable. -/
theorem memLp_mixed_below {G : H} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) {r : ℝ} (hr : 0 < r)
    (h0 : ∀ p ∈ closedStrip, dist p (0, 0) < r → F p = 0) (S : ℝ) {T : ℝ} (hT : T < Real.pi) :
    MemLp (mixed h m lam c G F) 2 (volume.restrict (box S T)) := by
  have hρ : 0 < min r (Real.pi - T) := lt_min hr (by linarith)
  obtain ⟨C, hC0, hC⟩ := exists_potential_bound m (h + 1 / 2) lam c S hρ
  obtain ⟨M, hM0, hM⟩ := exists_bound hF S
  have hle : volume.restrict (box S T) ≤ volume.restrict (box S Real.pi) := Measure.restrict_mono (box_mono le_rfl hT.le) le_rfl
  have hG : MemLp (fun p => G p) 2 (volume.restrict (box S T)) := (Lp.memLp G).mono_measure (hle.trans (restrict_box_le S))
  have hV : MemLp (fun p => potential m (h + 1 / 2) lam c p * F p) 2 (volume.restrict (box S T)) := by
    refine MemLp.of_bound ((measurable_potential _ _ _ _).aestronglyMeasurable.mul ((ContinuousOn.aesm_box hF S).mono_measure hle)) (C * M)
      ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => ?_)
    have hp' : p ∈ box S Real.pi := box_mono le_rfl hT.le hp
    rw [Real.norm_eq_abs, abs_mul]
    by_cases h1 : dist p (0, 0) < r
    · rw [h0 p (box_subset_closedStrip S hp') h1, abs_zero, mul_zero]; positivity
    · have h2 : Real.pi - T ≤ dist p (0, Real.pi) := by
        have h3 : |p.2 - Real.pi| ≤ dist p (0, Real.pi) := by rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact le_max_right _ _
        have h4 := (abs_le.1 h3).1
        have h5 : p.2 ≤ T := hp.2.2
        linarith
      exact mul_le_mul (hC p ⟨Ioc_subset_Icc_self hp'.1, Ioc_subset_Icc_self hp'.2⟩ ((min_le_left _ _).trans (not_lt.1 h1))
        ((min_le_right _ _).trans h2)) (hM p hp') (abs_nonneg _) hC0
  unfold mixed
  simp only [div_eq_mul_inv]
  exact (hG.sub hV).mul_const _

section Data

variable {g F : ℝ × ℝ → ℝ}

theorem memLp_wcut_tprim (hg : ∀ S, ∀ T < Real.pi, MemLp g 2 (volume.restrict (box S T))) (S : ℝ) :
    MemLp (fun p => deriv wcut p.2 * tprim id g p) 2 (volume.restrict (box S Real.pi)) := by
  have hpi := Real.pi_gt_three
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ 5 / 2} := measurableSet_le (by fun_prop) (by fun_prop)
  set g' : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ 5 / 2}.indicator g with hg'
  have h1 : MemLp g' 2 (volume.restrict (box S Real.pi)) := by
    rw [hg', memLp_indicator_iff_restrict hm.nullMeasurableSet, Measure.restrict_restrict hm]
    exact (hg S (5 / 2) (by linarith)).mono_measure (Measure.restrict_mono
      (show {p : ℝ × ℝ | p.2 ≤ 5 / 2} ∩ box S Real.pi ⊆ box S (5 / 2) from fun p hp => ⟨hp.2.1, hp.2.2.1, hp.1⟩) le_rfl)
  have h2 := memLp_snd_mul ((contDiff_wcut (n := 1)).continuous_deriv le_rfl) (memLp_tprim Real.pi_pos.le measurable_id (fun x hx => hx.2) h1)
  refine h2.ae_eq (.of_forall fun p => ?_)
  simp only
  rcases le_or_gt p.2 (5 / 2) with h3 | h3
  · congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun y hy => indicator_of_mem (show (p.1, y) ∈ {p : ℝ × ℝ | p.2 ≤ 5 / 2} from hy.2.trans h3) g
  · rw [deriv_wcut_high h3, zero_mul, zero_mul]

theorem integrableOn_topMixed (hg : ∀ S, ∀ T < Real.pi, MemLp g 2 (volume.restrict (box S T))) {S : ℝ} (hg1 : IntegrableOn g (box S Real.pi)) :
    IntegrableOn (topMixed g) (box S Real.pi) :=
  (Integrable.bdd_mul (c := 1) hg1 (((contDiff_wcut (n := 1)).continuous.comp continuous_snd).aestronglyMeasurable)
    (.of_forall fun p => abs_wcut_le p.2)).add ((memLp_wcut_tprim hg S).integrable one_le_two)

theorem dprim_topMixed (hg : ∀ S, ∀ T < Real.pi, MemLp g 2 (volume.restrict (box S T)))
    (hd : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → F (s, t) = dprim g (s, t)) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (ht1 : t < Real.pi) :
    dprim (topMixed g) (s, t) = wcut t * F (s, t) := by
  rw [hd s t hs ⟨ht, ht1.le⟩]; exact dprim_weight_snd (contDiff_wcut (n := 1)) ht (hg s t ht1)

/-- The function `θ F` is the solution for its data. -/
theorem rop_topData (hg : ∀ S, ∀ T < Real.pi, MemLp g 2 (volume.restrict (box S T)))
    (hd : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → F (s, t) = dprim g (s, t)) (hg1 : ∀ S, 0 ≤ S → IntegrableOn g (box S Real.pi)) {p : ℝ × ℝ}
    (h1 : 0 < p.1) (h2 : 0 < p.2) (h3 : p.2 < Real.pi) : rop h (topData h g F) p = wcut p.2 * F p := by
  have h4 := rop_repr h (s := p.1) h3 ((integrableOn_topMixed hg (hg1 p.1 h1.le)).mono_set (box_mono le_rfl h3.le))
  have h5 : dprim (topMixed g) p = wcut p.2 * F p := dprim_topMixed hg hd h1.le h2.le h3
  rw [← h5]
  refine Eq.trans ?_ h4
  refine rop_congr h (S := p.1) (T := p.2) ?_ le_rfl le_rfl
  filter_upwards [ae_restrict_mem (measurableSet_box _ _)] with q hq
  have h6 : dprim (topMixed g) q = wcut q.2 * F q := dprim_topMixed hg hd hq.1.1.le hq.2.1.le (hq.2.2.trans_lt h3)
  rw [topData, h6]

end Data

/-- The data are square integrable. -/
theorem memLp_topData {G : H} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip)
    (hg : ∀ S, ∀ T < Real.pi, MemLp (mixed h m lam c G F) 2 (volume.restrict (box S T))) (S : ℝ) :
    MemLp (topData h (mixed h m lam c G F) F) 2 (volume.restrict (box S Real.pi)) := by
  obtain ⟨C, hC0, hC⟩ := exists_rest_le h m lam c S
  obtain ⟨M, hM0, hM⟩ := exists_bound hF S
  have hmem : ∀ᵐ p ∂volume.restrict (box S Real.pi), p ∈ box S Real.pi := ae_restrict_mem (measurableSet_box _ _)
  have h1 : MemLp (fun p => G p) 2 (volume.restrict (box S Real.pi)) := (Lp.memLp G).mono_measure (restrict_box_le S)
  have h2 : MemLp F 2 (volume.restrict (box S Real.pi)) :=
    MemLp.of_bound (ContinuousOn.aesm_box hF S) M (hmem.mono fun p hp => hM p hp)
  have h3 := memLp_two_of_bound h2 (measurable_rest h m lam c).aestronglyMeasurable (hmem.mono hC)
  have h4 := memLp_snd_mul (contDiff_wcut (n := 1)).continuous ((h1.const_mul (1 / 2)).sub h3)
  refine (h4.add (memLp_wcut_tprim hg S)).ae_eq (.of_forall fun p => ?_)
  simp only [Pi.add_apply, Pi.sub_apply, topData, topMixed]
  by_cases h5 : 1 / 2 ≤ p.2
  · rw [rest, indicator_of_mem (show p ∈ {p : ℝ × ℝ | 1 / 2 ≤ p.2} from h5)]
    simp only [mixed]; ring
  · rw [wcut_zero (by linarith)]; ring

end HalfStrip.FreeCorner
