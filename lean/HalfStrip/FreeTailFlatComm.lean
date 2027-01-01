/-
`J` maps solutions to solutions, and so does the flattening operator.
-/
import HalfStrip.FreeTailFlatPair
import HalfStrip.FreeTailFlatCube

namespace HalfStrip.FreeTail.Flat

open MeasureTheory Set Filter Topology
open scoped Interval

variable {a c lam δ : ℝ} {f k : ℝ × ℝ → ℝ}

theorem PT.eq_P2 (h : PT c lam a f k) {U v : ℝ} (hU : a ≤ U) (hv : v ∈ Icc (-c) c) : f (U, v) = 1 / 4 * P2 a c (rhs lam f k) (U, v) :=
  h.prim U v hU hv

/-- The pointwise algebra of `J` and the multiplications. -/
theorem rhs_alg {v U : ℝ} (hf : Loc a fun y => f (y, v)) (hk : Loc a fun y => k (y, v)) (hP : ∀ y, a ≤ y → f (y, v) = 1 / 4 * P2 a c (rhs lam f k) (y, v)) :
    JJ c a (rhs lam f k) (U, v) + v / 4 * V (xj c v) a (fun y => P2 a c (rhs lam f k) (y, v)) U = rhs lam (JJ c a f) (JJ c a k) (U, v) := by
  have hj := jk_cont c v
  have h1 := abs_jk_le c v
  have i1 := hk.integrand hj h1 U U
  have i2 := hf.integrand hj h1 U U
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := U)).exists_bound_of_continuousOn (f := fun y : ℝ => y) (by fun_prop)
  have i3 : IntegrableOn (fun y => y * (jk c v (U - y) * f (y, v))) (Ioc a U) :=
    i2.bdd_mul (c := C) (by fun_prop : Continuous fun y : ℝ => y).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun y hy => hC y (Ioc_subset_Icc_self hy)))
  have e1 : JJ c a (rhs lam f k) (U, v) = JJ c a k (U, v) + v * (∫ y in Ioc a U, y * (jk c v (U - y) * f (y, v))) - lam * JJ c a f (U, v) := by
    simp only [JJ, V, rhs]
    have i4 : IntegrableOn (fun y => jk c v (U - y) * k (y, v) + v * (y * (jk c v (U - y) * f (y, v)))) (Ioc a U) := i1.add (i3.const_mul v)
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add i1 (i3.const_mul _), ← integral_sub i4 (i2.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    ring
  have e2 : 1 / 4 * V (xj c v) a (fun y => P2 a c (rhs lam f k) (y, v)) U = U * JJ c a f (U, v) - ∫ y in Ioc a U, y * (jk c v (U - y) * f (y, v)) := by
    simp only [JJ, V]
    rw [← integral_const_mul, ← integral_const_mul, ← integral_sub (i2.const_mul _) i3]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [xj]
    rw [hP y hy.1.le]
    ring
  rw [e1, show v / 4 * V (xj c v) a (fun y => P2 a c (rhs lam f k) (y, v)) U = v * (1 / 4 * V (xj c v) a (fun y => P2 a c (rhs lam f k) (y, v)) U) by ring,
    e2, rhs]
  ring

/-- `J` maps solutions to solutions. -/
theorem PT.JJ (h : PT c lam a f k) (hc : 0 < c) : PT c lam a (JJ c a f) (JJ c a k) := by
  have cJ := JJ_cont h hc
  have iJ : ∀ B, IntegrableOn (Flat.JJ c a k) (box a B c c) := fun B => by
    rcases le_total a B with hB | hB
    · exact (iter_box h.meas' h.int 1 hB).1
    · simp [box, Ioc_eq_empty (not_lt.2 hB)]
  refine ⟨cJ, measurable_JJ h.meas, measurable_JJ h.meas', fun p hp => ⟨V_of_le hp, V_of_le hp⟩, iJ, fun U v hU hv => ?_⟩
  set m := rhs lam f k with hm
  have mm : Measurable m := by
    have := h.meas
    have := h.meas'
    unfold m rhs
    fun_prop
  have im : ∀ B, IntegrableOn m (box a B c c) := fun B => integrable_rhs h.cont h.int B le_rfl
  have imv : IntegrableOn m (box a U c v) := integrable_rhs h.cont h.int U hv.2
  have iT : IntegrableOn (rhs lam (Flat.JJ c a f) (Flat.JJ c a k)) (box a U c v) := integrable_rhs cJ iJ U hv.2
  have iM : IntegrableOn (Flat.JJ c a m) (box a U c v) := (iter_box mm im 1 hU).1.mono_set (prod_mono_right (Ioo_subset_Ioo_right hv.2))
  have hbox := measurableSet_box a U c v
  have key : ∀ᵐ p ∂(volume : Measure (ℝ × ℝ)).restrict (box a U c v),
      Flat.JJ c a m p + p.2 / 4 * V (xj c p.2) a (fun y => P2 a c m (y, p.2)) p.1 = rhs lam (Flat.JJ c a f) (Flat.JJ c a k) p := by
    filter_upwards [ae_box hv.2 (ae_loc h.meas' h.int) U, ae_restrict_mem hbox] with p hp hq
    have hpv : p.2 ∈ Icc (-c) c := ⟨hq.2.1.le, hq.2.2.le.trans hv.2⟩
    exact rhs_alg (h.locf hpv) hp fun y hy => h.eq_P2 hy hpv
  have iX : IntegrableOn (fun p : ℝ × ℝ => p.2 / 4 * V (xj c p.2) a (fun y => P2 a c m (y, p.2)) p.1) (box a U c v) := by
    refine (iT.sub iM).congr ?_
    filter_upwards [key] with p hp
    simp only [Pi.sub_apply]
    linarith
  have s1 : ∫ p in box a U c v, Flat.JJ c a m p = ∫ q in box a U c v, Pk (jk c q.2) (U - q.1) * m q := by
    have ip : IntegrableOn (fun q : ℝ × ℝ => Pk (jk c q.2) (U - q.1) * m q) (box a U c v) := by
      have hcP : Continuous fun q : ℝ × ℝ => Pk (jk c q.2) (U - q.1) := by
        have := continuous_jk c
        exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : ℝ × ℝ) z => jk c q.2 z) (by fun_prop) (by fun_prop)
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a U ×ˢ Icc (-c) c)).exists_bound_of_continuousOn hcP.continuousOn
      exact imv.bdd_mul (c := C) hcP.aestronglyMeasurable
        ((ae_restrict_iff' hbox).2 (Eventually.of_forall fun q hq => hC q (box_subset a U c hv.2 hq)))
    rw [IntegrableOn, restrict_box] at ip iM
    rw [restrict_box, integral_prod_symm _ iM, integral_prod_symm _ ip]
    refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_right hv.2) le_rfl) (ae_loc mm im)] with s hs
    exact integral_V (jk_cont c s) (hs.int U)
  have s2 := integral_xj (a := a) (U := U) imv hv.2
  have iA : IntegrableOn (fun q : ℝ × ℝ => (Pk (jk c v) (U - q.1) - Pk (jk c q.2) (U - q.1)) * m q) (box a U c v) := by
    have hcP : Continuous fun q : ℝ × ℝ => Pk (jk c v) (U - q.1) - Pk (jk c q.2) (U - q.1) := by
      have := continuous_jk c
      have c1 : Continuous fun q : ℝ × ℝ => Pk (jk c q.2) (U - q.1) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (q : ℝ × ℝ) z => jk c q.2 z) (by fun_prop) (by fun_prop)
      have c2 : Continuous fun q : ℝ × ℝ => Pk (jk c v) (U - q.1) :=
        intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (_ : ℝ × ℝ) z => jk c v z) (by fun_prop) (by fun_prop)
      exact c2.sub c1
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a U ×ˢ Icc (-c) c)).exists_bound_of_continuousOn hcP.continuousOn
    exact imv.bdd_mul (c := C) hcP.aestronglyMeasurable
      ((ae_restrict_iff' hbox).2 (Eventually.of_forall fun q hq => hC q (box_subset a U c hv.2 hq)))
  have iB : IntegrableOn (fun q : ℝ × ℝ => Pk (jk c v) (U - q.1) * m q) (box a U c v) := by
    have c2 : Continuous fun q : ℝ × ℝ => Pk (jk c v) (U - q.1) := by
      have := continuous_jk c
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous (f := fun (_ : ℝ × ℝ) z => jk c v z) (by fun_prop) (by fun_prop)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a U ×ˢ Icc (-c) c)).exists_bound_of_continuousOn c2.continuousOn
    exact imv.bdd_mul (c := C) c2.aestronglyMeasurable
      ((ae_restrict_iff' hbox).2 (Eventually.of_forall fun q hq => hC q (box_subset a U c hv.2 hq)))
  have s3 : Flat.JJ c a f (U, v) = 1 / 4 * ∫ q in box a U c v, Pk (jk c v) (U - q.1) * m q := by
    have e1 := V_P2 (jk_cont c v) imv le_rfl le_rfl (U' := U)
    have e2 : ∫ q in box a U c v, (if q.1 ≤ U ∧ q.2 < v then Pk (jk c v) (U - q.1) else 0) * m q = ∫ q in box a U c v, Pk (jk c v) (U - q.1) * m q :=
      setIntegral_congr_fun hbox fun q hq => by rw [ite_eq_left ⟨hq.1.2, hq.2.2⟩]
    rw [← e2, ← e1, Flat.JJ, V, V, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only
    rw [h.eq_P2 hy.1.le hv]
    ring
  rw [s3]
  congr 1
  calc _ = ∫ q in box a U c v, (Pk (jk c q.2) (U - q.1) * m q + (Pk (jk c v) (U - q.1) - Pk (jk c q.2) (U - q.1)) * m q) :=
        integral_congr_ae (Eventually.of_forall fun q => by ring)
    _ = (∫ q in box a U c v, Pk (jk c q.2) (U - q.1) * m q) + ∫ q in box a U c v, (Pk (jk c v) (U - q.1) - Pk (jk c q.2) (U - q.1)) * m q :=
        integral_add ((iB.sub iA).congr (Eventually.of_forall fun q => by simp only [Pi.sub_apply]; ring)) iA
    _ = _ := by
        rw [← s1, ← s2, ← integral_add iM iX]
        exact integral_congr_ae key

theorem PT.iter (h : PT c lam a f k) (hc : 0 < c) (n : ℕ) : PT c lam a ((Flat.JJ c a)^[n] f) ((Flat.JJ c a)^[n] k) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply']; exact ih.JJ hc

end HalfStrip.FreeTail.Flat
