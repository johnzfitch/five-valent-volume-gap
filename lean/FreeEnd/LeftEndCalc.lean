/-
The left end, part 12: double primitives on `(0, A) × (0, B)` of functions that are continuous there and singular at the corner `(0, 0)` only.
The first derivatives of the double primitive are the single primitives, and a function with a mixed derivative that vanishes at the two sides is
the double primitive.
-/
import FreeEnd.LeftEndCore

namespace FreeEnd.LeftEnd

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner

/-- The second difference is the integral of the mixed derivative. -/
theorem rect_st {f g k : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hf : ∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun s => f (s, p.2)) (g p) p.1)
    (hg : ∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun t => g (p.1, t)) (k p) p.2) (gc : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (kc : ContinuousOn k (Icc a b ×ˢ Icc c d)) : f (b, d) - f (a, d) - f (b, c) + f (a, c) = ∫ p in Ioc a b ×ˢ Ioc c d, k p := by
  have ki : IntegrableOn k (Ioc a b ×ˢ Ioc c d) := (kc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have e : volume.restrict (Ioc a b ×ˢ Ioc c d) = (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) := by rw [Measure.prod_restrict]; rfl
  rw [IntegrableOn, e] at ki
  rw [e, integral_prod _ ki]
  have gs : ∀ t ∈ Icc c d, ContinuousOn (fun s => g (s, t)) (Icc a b) := fun t ht =>
    gc.comp (by fun_prop : Continuous fun s : ℝ => ((s, t) : ℝ × ℝ)).continuousOn fun s hs => ⟨hs, ht⟩
  have e1 : ∀ t ∈ Icc c d, ∫ s in a..b, g (s, t) = f (b, t) - f (a, t) := fun t ht =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s => f (s, t)) (fun s hs => hf (s, t) ⟨by rwa [uIcc_of_le hab] at hs, ht⟩)
      (((gs t ht).mono (by rw [uIcc_of_le hab])).intervalIntegrable)
  have e2 : ∀ s ∈ Ioc a b, ∫ t in Ioc c d, k (s, t) = g (s, d) - g (s, c) := fun s hs => by
    rw [← intervalIntegral.integral_of_le hcd]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => g (s, t)) (fun t ht => hg (s, t) ⟨Ioc_subset_Icc_self hs, by rwa [uIcc_of_le hcd] at ht⟩) ?_
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hcd]
    exact kc.comp (by fun_prop : Continuous fun t : ℝ => ((s, t) : ℝ × ℝ)).continuousOn fun t ht => ⟨Ioc_subset_Icc_self hs, ht⟩
  have ii : ∀ t ∈ Icc c d, IntervalIntegrable (fun s => g (s, t)) volume a b := fun t ht =>
    ((gs t ht).mono (by rw [uIcc_of_le hab])).intervalIntegrable
  rw [setIntegral_congr_fun measurableSet_Ioc e2, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_sub (ii d ⟨hcd, le_rfl⟩) (ii c ⟨le_rfl, hcd⟩), e1 d ⟨hcd, le_rfl⟩, e1 c ⟨le_rfl, hcd⟩]
  ring

theorem swap_rect (k : ℝ × ℝ → ℝ) (a b c d : ℝ) : ∫ p in Ioc c d ×ˢ Ioc a b, k p.swap = ∫ p in Ioc a b ×ˢ Ioc c d, k p := by
  have h : MeasurePreserving Prod.swap (volume.restrict (Ioc c d ×ˢ Ioc a b)) (volume.restrict (Ioc a b ×ˢ Ioc c d)) := by
    have e : ∀ a b c d : ℝ, volume.restrict (Ioc a b ×ˢ Ioc c d) = (volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d)) := fun a b c d => by
      rw [Measure.prod_restrict]; rfl
    rw [e, e]; exact Measure.measurePreserving_swap
  exact h.integral_comp MeasurableEquiv.prodComm.measurableEmbedding k

/-- The same with the derivatives in the other order. -/
theorem rect_ts {f g k : ℝ × ℝ → ℝ} {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hf : ∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun t => f (p.1, t)) (g p) p.2)
    (hg : ∀ p ∈ Icc a b ×ˢ Icc c d, HasDerivAt (fun s => g (s, p.2)) (k p) p.1) (gc : ContinuousOn g (Icc a b ×ˢ Icc c d))
    (kc : ContinuousOn k (Icc a b ×ˢ Icc c d)) : f (b, d) - f (a, d) - f (b, c) + f (a, c) = ∫ p in Ioc a b ×ˢ Ioc c d, k p := by
  have hm : MapsTo Prod.swap (Icc c d ×ˢ Icc a b) (Icc a b ×ˢ Icc c d) := fun p hp => ⟨hp.2, hp.1⟩
  have := rect_st (f := fun p => f p.swap) (g := fun p => g p.swap) (k := fun p => k p.swap) hcd hab (fun p hp => hf p.swap (hm hp))
    (fun p hp => hg p.swap (hm hp)) (gc.comp continuous_swap.continuousOn hm) (kc.comp continuous_swap.continuousOn hm)
  rw [swap_rect] at this
  rw [← this]; simp only [Prod.swap_prod_mk]; ring

/-- A function with the second differences of a double primitive and with zero limits at the two sides is the double primitive. -/
theorem dprim_of_rect {f k : ℝ × ℝ → ℝ} {s t γ : ℝ} (hγ : 0 < γ) (hs : 0 < s) (ht : 0 < t)
    (h : ∀ a ∈ Ioo 0 s, ∀ c ∈ Ioo 0 t, f (s, t) - f (a, t) - f (s, c) + f (a, c) = ∫ p in Ioc a s ×ˢ Ioc c t, k p) (ki : IntegrableOn k (box s t))
    (hb : ∃ C, ∀ p ∈ box s t, |f p| ≤ C * (p.1 * p.2) ^ γ) : f (s, t) = dprim k (s, t) := by
  obtain ⟨C, hC⟩ := hb
  set e : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2) with he
  have e0 : ∀ n, 0 < e n := fun n => by simp only [he]; positivity
  have e1 : ∀ n, e n < 1 := fun n => by simp only [he]; rw [div_lt_one (by positivity)]; have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have et : Tendsto e atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    simp only [he, Function.comp_apply]; push_cast; ring_nf
  have em : Antitone e := fun n n' h => by
    simp only [he]; have : (n : ℝ) ≤ n' := by exact_mod_cast h
    gcongr
  have z : ∀ x y : ℕ → ℝ, (∀ n, x n ∈ Ioc 0 s) → (∀ n, y n ∈ Ioc 0 t) → Tendsto (fun n => x n * y n) atTop (𝓝 0) → Tendsto (fun n => f (x n, y n)) atTop (𝓝 0) := by
    intro x y hx hy hxy
    have h1 : Tendsto (fun n => C * (x n * y n) ^ γ) atTop (𝓝 0) := by
      have := (hxy.rpow_const (p := γ) (.inr hγ.le)).const_mul C
      rwa [Real.zero_rpow hγ.ne', mul_zero] at this
    exact squeeze_zero_norm (fun n => hC _ ⟨hx n, hy n⟩) h1
  have m1 : ∀ n, e n * s ∈ Ioo 0 s := fun n => ⟨mul_pos (e0 n) hs, mul_lt_of_lt_one_left hs (e1 n)⟩
  have m2 : ∀ n, e n * t ∈ Ioo 0 t := fun n => ⟨mul_pos (e0 n) ht, mul_lt_of_lt_one_left ht (e1 n)⟩
  have t1 := z (fun n => e n * s) (fun _ => t) (fun n => Ioo_subset_Ioc_self (m1 n)) (fun _ => ⟨ht, le_rfl⟩) (by simpa using (et.mul_const s).mul_const t)
  have t2 := z (fun _ => s) (fun n => e n * t) (fun _ => ⟨hs, le_rfl⟩) (fun n => Ioo_subset_Ioc_self (m2 n)) (by simpa using (et.mul_const t).const_mul s)
  have t3 := z (fun n => e n * s) (fun n => e n * t) (fun n => Ioo_subset_Ioc_self (m1 n)) (fun n => Ioo_subset_Ioc_self (m2 n))
    (by simpa using (et.mul_const s).mul (et.mul_const t))
  have t4 : Tendsto (fun n => ∫ p in Ioc (e n * s) s ×ˢ Ioc (e n * t) t, k p) atTop (𝓝 (dprim k (s, t))) := by
    have hU : ⋃ n, Ioc (e n * s) s ×ˢ Ioc (e n * t) t = box s t := by
      ext p
      simp only [mem_iUnion, box, mem_prod, mem_Ioc]
      constructor
      · rintro ⟨n, ⟨a, b⟩, c, d⟩; exact ⟨⟨(m1 n).1.trans a, b⟩, (m2 n).1.trans c, d⟩
      · rintro ⟨⟨a, b⟩, c, d⟩
        have a1 : ∀ᶠ n in atTop, e n * s < p.1 := (by simpa using et.mul_const s : Tendsto (fun n => e n * s) atTop (𝓝 0)).eventually (gt_mem_nhds a)
        have a2 : ∀ᶠ n in atTop, e n * t < p.2 := (by simpa using et.mul_const t : Tendsto (fun n => e n * t) atTop (𝓝 0)).eventually (gt_mem_nhds c)
        obtain ⟨n, h1, h2⟩ := (a1.and a2).exists
        exact ⟨n, ⟨h1, b⟩, h2, d⟩
    have := tendsto_setIntegral_of_monotone (μ := volume) (f := k) (s := fun n => Ioc (e n * s) s ×ˢ Ioc (e n * t) t)
      (fun n => measurableSet_Ioc.prod measurableSet_Ioc)
      (fun n n' h => prod_mono (Ioc_subset_Ioc_left (by have := em h; gcongr)) (Ioc_subset_Ioc_left (by have := em h; gcongr))) (by rw [hU]; exact ki)
    rwa [hU] at this
  have t5 : Tendsto (fun n => f (s, t) - f (e n * s, t) - f (s, e n * t) + f (e n * s, e n * t)) atTop (𝓝 (f (s, t) - 0 - 0 + 0)) :=
    ((tendsto_const_nhds.sub t1).sub t2).add t3
  have := tendsto_nhds_unique (t5.congr fun n => h _ (m1 n) _ (m2 n)) t4
  simpa using this

/-- A function on `(0, A) × (0, B)` that is singular at the corner `(0, 0)` only. -/
structure Gd (A B : ℝ) (h : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn h (Ioo 0 A ×ˢ Ioo 0 B)
  b1 : ∀ a b d, 0 < a → b < A → d < B → ∃ M, ∀ s ∈ Icc a b, ∀ t ∈ Ioc 0 d, |h (s, t)| ≤ M
  b2 : ∀ b c d, 0 < c → b < A → d < B → ∃ M, ∀ s ∈ Ioc 0 b, ∀ t ∈ Icc c d, |h (s, t)| ≤ M
  int : ∀ s < A, ∀ t < B, IntegrableOn h (box s t)

theorem Gd.swap {A B : ℝ} {h : ℝ × ℝ → ℝ} (H : Gd A B h) : Gd B A fun p => h p.swap where
  cont := H.cont.comp continuous_swap.continuousOn fun _ hp => ⟨hp.2, hp.1⟩
  b1 a b d h1 h2 h3 := by obtain ⟨M, hM⟩ := H.b2 d a b h1 h3 h2; exact ⟨M, fun s hs t ht => hM t ht s hs⟩
  b2 b c d h1 h2 h3 := by obtain ⟨M, hM⟩ := H.b1 c d b h1 h3 h2; exact ⟨M, fun s hs t ht => hM t ht s hs⟩
  int s hs t ht := integrableOn_swap (H.int t ht s hs)

variable {A B : ℝ} {h : ℝ × ℝ → ℝ} (H : Gd A B h)
include H

theorem Gd.slice_cont {s : ℝ} (hs : s ∈ Ioo 0 A) : ContinuousOn (fun t => h (s, t)) (Ioo 0 B) :=
  H.cont.comp (by fun_prop : Continuous fun t : ℝ => ((s, t) : ℝ × ℝ)).continuousOn fun _ ht => ⟨hs, ht⟩

theorem Gd.slice_int {s t : ℝ} (hs : s ∈ Ioo 0 A) (ht : t < B) : IntegrableOn (fun b => h (s, b)) (Ioc 0 t) := by
  obtain ⟨M, hM⟩ := H.b1 s s t hs.1 hs.2 ht
  have hm : AEStronglyMeasurable (fun b => h (s, b)) (volume.restrict (Ioc 0 t)) :=
    ((H.slice_cont hs).mono fun x hx => ⟨hx.1, hx.2.trans_lt ht⟩).aestronglyMeasurable measurableSet_Ioc
  exact Integrable.of_bound hm M ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => hM s ⟨le_rfl, le_rfl⟩ x hx)

theorem Gd.deriv_t {s t : ℝ} (hs : s ∈ Ioo 0 A) (ht : t ∈ Ioo 0 B) : HasDerivAt (fun t => tprimC h (s, t)) (h (s, t)) t := by
  have h1 : HasDerivAt (fun t => ∫ b in (0 : ℝ)..t, h (s, b)) (h (s, t)) t :=
    intervalIntegral.integral_hasDerivAt_right ((intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1.le).2 (H.slice_int hs ht.2))
      ((H.slice_cont hs).stronglyMeasurableAtFilter isOpen_Ioo t ht) ((H.slice_cont hs).continuousAt (Ioo_mem_nhds ht.1 ht.2))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht.1] with x hx
  rw [tprimC_eq, intervalIntegral.integral_of_le (le_of_lt hx)]

theorem Gd.cont_t : ContinuousOn (tprimC h) (Ioo 0 A ×ˢ Ioo 0 B) := by
  rintro ⟨s, t⟩ ⟨hs, ht⟩
  refine ContinuousAt.continuousWithinAt ?_
  simp only at hs ht
  obtain ⟨M, hM⟩ := H.b1 (s / 2) ((s + A) / 2) ((t + B) / 2) (by linarith [hs.1]) (by linarith [hs.2]) (by linarith [ht.2])
  have hn1 : Icc (s / 2) ((s + A) / 2) ∈ 𝓝 s := Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
  have hn2 : Ioo 0 ((t + B) / 2) ∈ 𝓝 t := Ioo_mem_nhds ht.1 (by linarith [ht.2])
  have hn : Icc (s / 2) ((s + A) / 2) ×ˢ Ioo 0 ((t + B) / 2) ∈ 𝓝 ((s, t) : ℝ × ℝ) := prod_mem_nhds hn1 hn2
  have e : ∀ p ∈ Icc (s / 2) ((s + A) / 2) ×ˢ Ioo 0 ((t + B) / 2), tprimC h p = ∫ b in Ioc 0 ((t + B) / 2), (Iic p.2).indicator (fun b => h (p.1, b)) b := fun p hp => by
    rw [setIntegral_indicator measurableSet_Iic, tprimC_eq]
    congr 2
    ext x; simp only [mem_Ioc, mem_inter_iff, mem_Iic]
    exact ⟨fun h => ⟨⟨h.1, h.2.trans hp.2.2.le⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  refine ContinuousAt.congr (f := fun p : ℝ × ℝ => ∫ b in Ioc 0 ((t + B) / 2), (Iic p.2).indicator (fun b => h (p.1, b)) b) ?_
    (eventually_of_mem hn fun p hp => (e p hp).symm)
  have hsub : ∀ x ∈ Icc (s / 2) ((s + A) / 2), x ∈ Ioo 0 A := fun x hx => ⟨by linarith [hx.1, hs.1], by linarith [hx.2, hs.2]⟩
  refine continuousAt_of_dominated (bound := fun _ => |M|) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hn] with p hp
    exact (((H.slice_cont (hsub _ hp.1)).mono fun x hx => ⟨hx.1, by linarith [hx.2, ht.2]⟩).aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Iic
  · filter_upwards [hn] with p hp
    refine (ae_restrict_mem measurableSet_Ioc).mono fun b hb => ?_
    by_cases hbp : b ∈ Iic p.2
    · rw [indicator_of_mem hbp]; exact (hM p.1 hp.1 b hb).trans (le_abs_self M)
    · rw [indicator_of_notMem hbp, norm_zero]; exact abs_nonneg M
  · filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae (Measure.ae_ne volume t)] with b hb hbt
    have hc : ContinuousAt (fun p : ℝ × ℝ => h (p.1, b)) (s, t) := by
      have h1 : ContinuousAt h (s, b) := H.cont.continuousAt (prod_mem_nhds (Ioo_mem_nhds hs.1 hs.2) (Ioo_mem_nhds hb.1 (by linarith [hb.2, ht.2])))
      exact ContinuousAt.comp (f := fun p : ℝ × ℝ => ((p.1, b) : ℝ × ℝ)) (g := h) h1 (by fun_prop)
    rcases lt_or_gt_of_ne hbt with h' | h'
    · refine hc.congr ?_
      filter_upwards [(continuous_snd.tendsto ((s, t) : ℝ × ℝ)).eventually (lt_mem_nhds h')] with p hp
      rw [indicator_of_mem (show b ∈ Iic p.2 from le_of_lt hp)]
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [(continuous_snd.tendsto ((s, t) : ℝ × ℝ)).eventually (gt_mem_nhds h')] with p hp
      rw [indicator_of_notMem (show b ∉ Iic p.2 from not_le.2 hp)]

/-- The derivative of the double primitive in `s`. -/
theorem Gd.deriv_dprim_s {s t : ℝ} (hs : s ∈ Ioo 0 A) (ht : t ∈ Ioo 0 B) : HasDerivAt (fun s => dprim h (s, t)) (tprimC h (s, t)) s := by
  have hc : ContinuousOn (fun a => tprimC h (a, t)) (Ioo 0 A) :=
    H.cont_t.comp (by fun_prop : Continuous fun a : ℝ => ((a, t) : ℝ × ℝ)).continuousOn fun _ ha => ⟨ha, ht⟩
  have e : ∀ x, x < A → 0 ≤ x → IntervalIntegrable (fun a => tprimC h (a, t)) volume 0 x ∧ dprim h (x, t) = ∫ a in (0 : ℝ)..x, tprimC h (a, t) := fun x hx h0 => by
    have hi := H.int x hx t ht.2
    rw [IntegrableOn, restrict_box_eq] at hi
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le h0).2 hi.integral_prod_left, ?_⟩
    rw [dprim, intervalIntegral.integral_of_le h0]
    simp only
    rw [restrict_box_eq, integral_prod _ hi]; rfl
  have h1 := intervalIntegral.integral_hasDerivAt_right (e s hs.2 hs.1.le).1 (hc.stronglyMeasurableAtFilter isOpen_Ioo s hs) (hc.continuousAt (Ioo_mem_nhds hs.1 hs.2))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds hs.1 hs.2] with x hx
  exact (e x hx.2 hx.1.le).2

theorem Gd.deriv_s {s t : ℝ} (hs : s ∈ Ioo 0 A) (ht : t ∈ Ioo 0 B) : HasDerivAt (fun s => sprim h (s, t)) (h (s, t)) s := H.swap.deriv_t ht hs

theorem Gd.cont_s : ContinuousOn (sprim h) (Ioo 0 A ×ˢ Ioo 0 B) := H.swap.cont_t.comp continuous_swap.continuousOn fun _ hp => ⟨hp.2, hp.1⟩

/-- The derivative of the double primitive in `t`. -/
theorem Gd.deriv_dprim_t {s t : ℝ} (hs : s ∈ Ioo 0 A) (ht : t ∈ Ioo 0 B) : HasDerivAt (fun t => dprim h (s, t)) (sprim h (s, t)) t := by
  have h1 := H.swap.deriv_dprim_s ht hs
  refine h1.congr_of_eventuallyEq (.of_forall fun x => ?_)
  exact (dprim_swap h (s, x)).symm

end FreeEnd.LeftEnd
