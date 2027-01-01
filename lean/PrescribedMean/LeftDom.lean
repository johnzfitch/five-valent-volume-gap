/-
The left end, part 5: the pairs `(F, G)` with `2 F_{st} + V F = G`, `F` continuous with the zero traces and `O(r^α)` at the corners, `G ∈ L²`.
Nothing is required of `F` at infinity. Sums, cutoffs in `s`, and the relation with `HalfStrip.InDomain`.
-/
import PrescribedMean.LeftVolt

namespace PrescribedMean.LeftDom

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology

/-- Half of the potential for `c = 0`. -/
noncomputable abbrev V (m n : ℝ) (p : ℝ × ℝ) : ℝ := potential m n 0 0 p

/-- The mixed derivative of a pair. -/
noncomputable def mix (m n : ℝ) (F G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := (G p - V m n p * F p) / 2

/-- The bounds at the corners. -/
def Cor (F : ℝ × ℝ → ℝ) : Prop := ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ p ∈ closedStrip, (dist p (0, 0) ≤ 1 → |F p| ≤ C * dist p (0, 0) ^ α) ∧
      (dist p (0, Real.pi) ≤ 1 → |F p| ≤ C * dist p (0, Real.pi) ^ α)

structure Dom (m n : ℝ) (closed : Prop) (F G : ℝ × ℝ → ℝ) : Prop where
  img : MemLp G 2 (volume.restrict strip)
  cont : ContinuousOn F closedStrip
  z0 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0
  zt : ∀ s, 0 ≤ s → F (s, 0) = 0
  zp : closed → ∀ s, 0 ≤ s → F (s, Real.pi) = 0
  cor : Cor F
  int : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn (mix m n F G) (box s t)
  eq : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → F (s, t) = dprim (mix m n F G) (s, t)

variable {m n : ℝ} {closed : Prop} {F G F' G' : ℝ × ℝ → ℝ}

theorem pi_mem : Real.pi ∈ Icc 0 Real.pi := ⟨Real.pi_pos.le, le_rfl⟩

theorem ae_box {P : ℝ × ℝ → Prop} (h : ∀ᵐ p ∂volume.restrict strip, P p) {s t : ℝ} (ht : t ≤ Real.pi) : ∀ᵐ p ∂volume.restrict (box s t), P p :=
  ae_mono ((Measure.restrict_mono (box_mono le_rfl ht) le_rfl).trans (restrict_box_le s)) h

theorem dprim_cont {k : ℝ × ℝ → ℝ} (hk : ∀ S, 0 ≤ S → IntegrableOn k (box S Real.pi)) : ContinuousOn (dprim k) closedStrip := by
  intro p hp
  have hS : 0 ≤ p.1 + 1 := by linarith [show 0 ≤ p.1 from hp.1]
  have h1 : ContinuousWithinAt (fun x : ℝ × ℝ => ∫ q in box (p.1 + 1) Real.pi, (box x.1 x.2).indicator k q) closedStrip p := by
    refine continuousWithinAt_of_dominated (bound := fun q => ‖k q‖) ?_ ?_ (hk _ hS).norm ?_
    · exact .of_forall fun x => (hk _ hS).aestronglyMeasurable.indicator (measurableSet_box _ _)
    · exact .of_forall fun x => .of_forall fun q => norm_indicator_le_norm_self _ _
    · filter_upwards [ae_restrict_of_ae (ae_fst_ne p.1), ae_restrict_of_ae (ae_snd_ne p.2)] with q h1 h2
      refine ContinuousAt.continuousWithinAt ?_
      have e1 : ∀ᶠ x : ℝ × ℝ in 𝓝 p, (q.1 ≤ x.1 ↔ q.1 ≤ p.1) := by
        rcases lt_or_gt_of_ne h1 with h | h
        · filter_upwards [continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with x hx using iff_of_true hx.le h.le
        · filter_upwards [continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with x hx using iff_of_false (not_le.2 hx) (not_le.2 h)
      have e2 : ∀ᶠ x : ℝ × ℝ in 𝓝 p, (q.2 ≤ x.2 ↔ q.2 ≤ p.2) := by
        rcases lt_or_gt_of_ne h2 with h | h
        · filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds h)] with x hx using iff_of_true hx.le h.le
        · filter_upwards [continuous_snd.continuousAt.eventually (gt_mem_nhds h)] with x hx using iff_of_false (not_le.2 hx) (not_le.2 h)
      refine continuousAt_const.congr (f := fun _ => (box p.1 p.2).indicator k q) ?_
      filter_upwards [e1, e2] with x a1 a2
      have : q ∈ box p.1 p.2 ↔ q ∈ box x.1 x.2 := by simp only [box, mem_prod, mem_Ioc, a1, a2]
      by_cases h : q ∈ box p.1 p.2
      · rw [indicator_of_mem h, indicator_of_mem (this.1 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem fun h' => h (this.2 h')]
  refine h1.congr_of_eventuallyEq ?_ (dprim_eq_indicator k (by linarith) hp.2.2)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (continuous_fst.continuousAt.eventually (gt_mem_nhds (show p.1 < p.1 + 1 by linarith)))]
    with x a1 a2
  exact dprim_eq_indicator k (le_of_lt a2) a1.2.2

theorem Cor.add_smul (h : Cor F) (h' : Cor F') (c : ℝ) : Cor fun p => F p + c * F' p := by
  obtain ⟨α, hα, C, a6⟩ := h
  obtain ⟨β, hβ, C', b6⟩ := h'
  have key : ∀ {x y d : ℝ}, 0 ≤ d → d ≤ 1 → |x| ≤ C * d ^ α → |y| ≤ C' * d ^ β → |x + c * y| ≤ (|C| + |c| * |C'|) * d ^ min α β := by
    intro x y d hd h1 hx hy
    have d1 := rpow_le_min hd h1 hα hβ
    have d2 := rpow_le_min hd h1 hβ hα
    rw [min_comm] at d2
    calc _ ≤ |x| + |c| * |y| := by rw [← abs_mul]; exact abs_add_le _ _
      _ ≤ |C| * d ^ α + |c| * (|C'| * d ^ β) := by
        gcongr
        · exact hx.trans (by gcongr; exact le_abs_self _)
        · exact hy.trans (by gcongr; exact le_abs_self _)
      _ ≤ |C| * d ^ min α β + |c| * (|C'| * d ^ min α β) := by gcongr
      _ = _ := by ring
  exact ⟨min α β, lt_min hα hβ, |C| + |c| * |C'|, fun p hp => ⟨fun h1 => key dist_nonneg h1 ((a6 p hp).1 h1) ((b6 p hp).1 h1),
    fun h1 => key dist_nonneg h1 ((a6 p hp).2 h1) ((b6 p hp).2 h1)⟩⟩

theorem Dom.add_smul (h : Dom m n closed F G) (h' : Dom m n closed F' G') (c : ℝ) :
    Dom m n closed (fun p => F p + c * F' p) (fun p => G p + c * G' p) := by
  have e : mix m n (fun p => F p + c * F' p) (fun p => G p + c * G' p) = fun p => mix m n F G p + c * mix m n F' G' p := by
    funext p; simp only [mix]; ring
  refine ⟨h.img.add (h'.img.const_mul c), h.cont.add (h'.cont.const_smul c), fun t ht => by simp only [h.z0 t ht, h'.z0 t ht]; ring,
    fun s hs => by simp only [h.zt s hs, h'.zt s hs]; ring, fun hc s hs => by simp only [h.zp hc s hs, h'.zp hc s hs]; ring, h.cor.add_smul h'.cor c,
    fun s t hs ht => ?_, fun s t hs ht => ?_⟩
  · rw [e]; exact (h.int s t hs ht).add ((h'.int s t hs ht).const_mul c)
  · rw [e, dprim_add (h.int s t hs ht) ((h'.int s t hs ht).const_mul c) le_rfl le_rfl, dprim_const_mul, ← h.eq s t hs ht, ← h'.eq s t hs ht]

theorem Dom.congr (h : Dom m n closed F G) (e : G =ᵐ[volume.restrict strip] G') : Dom m n closed F G' := by
  have h1 : ∀ᵐ p ∂volume.restrict strip, mix m n F G p = mix m n F G' p := by filter_upwards [e] with p hp; rw [mix, mix, hp]
  exact ⟨h.img.ae_eq e, h.cont, h.z0, h.zt, h.zp, h.cor, fun s t hs ht => (h.int s t hs ht).congr (ae_box h1 ht.2),
    fun s t hs ht => (h.eq s t hs ht).trans (dprim_congr (ae_box h1 ht.2) le_rfl le_rfl)⟩

theorem Dom.inDomain (h : Dom m n closed F G) {q : H × H} (h1 : q.1 =ᵐ[volume.restrict strip] F) (h2 : q.2 =ᵐ[volume.restrict strip] G) :
    InDomain m n 0 0 closed q := by
  have h' := h.congr h2.symm
  refine ⟨F, h.cont, h1, h.z0, h.zt, h.zp, h.cor, fun s t hs ht => ?_⟩
  have e : (fun p => q.2 p - potential m n 0 0 p * F p) = fun p => 2 * mix m n F q.2 p := by funext p; simp only [mix]; ring
  refine ⟨by rw [e]; exact (h'.int s t hs ht).const_mul 2, ?_⟩
  rw [e, integral_const_mul, h'.eq s t hs ht, dprim, box]; ring

/-- A pair of the closed graph domain, without the condition at infinity. -/
theorem of_inDomain {q : H × H} (h : InDomain m n 0 0 closed q) : ∃ F, q.1 =ᵐ[volume.restrict strip] F ∧ Dom m n closed F q.2 := by
  obtain ⟨F, a1, a2, a3, a4, a5, a6, a7⟩ := h
  refine ⟨F, a2, Lp.memLp _, a1, a3, a4, a5, a6, fun s t hs ht => (a7 s t hs ht).1.div_const 2, fun s t hs ht => ?_⟩
  rw [(a7 s t hs ht).2, dprim, box]; simp only [mix]; rw [integral_div]; ring

/-- The cutoff of a pair: `(χ F, χ G + 2 χ' F_t)`. -/
theorem Dom.cut (h : Dom m n closed F G) {χ : ℝ → ℝ} (hχ : ContDiff ℝ 1 χ) (hb : ∀ x, |χ x| ≤ 1)
    (hs : MemLp (fun p => deriv χ p.1 * sprim (mix m n F G) p) 2 (volume.restrict strip)) :
    Dom m n closed (fun p => χ p.1 * F p) (fun p => χ p.1 * G p + 2 * (deriv χ p.1 * sprim (mix m n F G) p)) := by
  have e : mix m n (fun p => χ p.1 * F p) (fun p => χ p.1 * G p + 2 * (deriv χ p.1 * sprim (mix m n F G) p)) =
      fun p => χ p.1 * mix m n F G p + deriv χ p.1 * sprim (mix m n F G) p := by funext p; simp only [mix]; ring
  have hl : ∀ p, |χ p.1 * F p| ≤ |F p| := fun p => by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hb _)
  have hi : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn (fun p => χ p.1 * mix m n F G p + deriv χ p.1 * sprim (mix m n F G) p) (box s t) :=
    fun s t hs' ht => (Integrable.bdd_mul (c := 1) (h.int s t hs' ht) (hχ.continuous.comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => hb p.1)).add ((hs.mono_measure ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s))).integrable one_le_two)
  refine ⟨(memLp_two_of_bound h.img (hχ.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => hb p.1)).add (hs.const_mul 2),
    (hχ.continuous.comp continuous_fst).continuousOn.mul h.cont, fun t ht => by simp only [h.z0 t ht, mul_zero],
    fun s hs => by simp only [h.zt s hs, mul_zero], fun hc s hs => by simp only [h.zp hc s hs, mul_zero], ?_, fun s t hs' ht => ?_, fun s t hs' ht => ?_⟩
  · obtain ⟨α, hα, C, hC⟩ := h.cor
    exact ⟨α, hα, C, fun p hp => ⟨fun h => (hl p).trans ((hC p hp).1 h), fun h => (hl p).trans ((hC p hp).2 h)⟩⟩
  · rw [e]; exact hi s t hs' ht
  · rw [e, FreeCorner.dprim_cutoff' hχ (h.int s t hs' ht) (hi s t hs' ht), ← h.eq s t hs' ht]

/-- A pair with a square integrable mixed derivative that vanishes for `s < δ`. -/
theorem of_mix {u : ℝ × ℝ → ℝ} (hu : ∀ S, MemLp u 2 (volume.restrict (box S Real.pi))) (hG : MemLp G 2 (volume.restrict strip)) {δ : ℝ} (hδ : 0 < δ)
    (h0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → u p = 0) (he : ∀ᵐ p ∂volume.restrict strip, 2 * u p = G p - V m n p * dprim u p)
    (hp : closed → ∀ᵐ s ∂volume.restrict (Ioi 0), ∫ t in Ioo 0 Real.pi, u (s, t) = 0) : Dom m n closed (dprim u) G := by
  have hi : ∀ S, 0 ≤ S → IntegrableOn u (box S Real.pi) := fun S _ => (hu S).integrable one_le_two
  have h1 : ∀ᵐ p ∂volume.restrict strip, u p = mix m n (dprim u) G p := by filter_upwards [he] with p hp; rw [mix]; linarith
  have hc := dprim_cont hi
  have hz : ∀ p ∈ closedStrip, p.1 ≤ δ → dprim u p = 0 := fun p hp hd => by
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_box h0 (s := p.1) hp.2.2, ae_restrict_mem (measurableSet_box _ _)] with q a1 a2
    exact a1 (a2.1.2.trans hd)
  refine ⟨hG, hc, fun t _ => ?_, fun s _ => ?_, fun hcl s hs => ?_, ?_, fun s t hs ht => ?_, fun s t hs ht => ?_⟩
  · simp [dprim, box]
  · simp [dprim, box]
  · have hi' := hi s hs
    rw [IntegrableOn, restrict_box_eq] at hi'
    rw [dprim, restrict_box_eq, integral_prod _ hi']
    refine (integral_congr_ae ?_).trans (integral_zero _ _)
    filter_upwards [ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl) (hp hcl)] with x hx
    rw [integral_Ioc_eq_integral_Ioo]; exact hx
  · obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (isCompact_Icc (a := 0) (b := Real.pi))).exists_bound_of_continuousOn
      (hc.mono (prod_mono Icc_subset_Ici_self le_rfl))
    refine ⟨1, one_pos, |B| / δ, fun p hp => ?_⟩
    have key : ∀ y : ℝ, dist p (0, y) ≤ 1 → |dprim u p| ≤ |B| / δ * dist p (0, y) ^ (1 : ℝ) := fun y hy => by
      have h2 : p.1 ≤ dist p (0, y) := by
        rw [Prod.dist_eq, Real.dist_eq]; exact le_max_of_le_left (by rw [sub_zero]; exact le_abs_self _)
      rw [Real.rpow_one]
      rcases le_or_gt p.1 δ with h3 | h3
      · rw [hz p hp h3, abs_zero]; positivity
      · have h4 := (hB p ⟨⟨hp.1, h2.trans hy⟩, hp.2⟩).trans (le_abs_self B)
        rw [Real.norm_eq_abs] at h4
        refine h4.trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left (h3.le.trans h2) (abs_nonneg _)
    exact ⟨key 0, key Real.pi⟩
  · exact ((hi s hs).mono_set (box_mono le_rfl ht.2)).congr (ae_box h1 ht.2)
  · exact dprim_congr (ae_box h1 ht.2) le_rfl le_rfl

end PrescribedMean.LeftDom
