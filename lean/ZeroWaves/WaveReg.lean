/-
"Which Wave at Zero?" (`masses.tex`), uniqueness of the waves, part 1: functions that are smooth up to the walls, and integration by parts for them.
-/
import ZeroWaves.WaveClose

namespace ZeroWaves.Rg

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A function with its derivatives up to the walls. -/
structure Reg (I : Set ℝ) (F Fy Ft Fyt : ℝ × ℝ → ℝ) : Prop where
  c : ContinuousOn F (I ×ˢ Icc 0 Real.pi)
  cy : ContinuousOn Fy (I ×ˢ Icc 0 Real.pi)
  ct : ContinuousOn Ft (I ×ˢ Icc 0 Real.pi)
  cyt : ContinuousOn Fyt (I ×ˢ Icc 0 Real.pi)
  dy : ∀ y ∈ I, ∀ t ∈ Icc 0 Real.pi, HasDerivAt (fun y => F (y, t)) (Fy (y, t)) y
  dty : ∀ y ∈ I, ∀ t ∈ Icc 0 Real.pi, HasDerivAt (fun y => Ft (y, t)) (Fyt (y, t)) y
  dt : ∀ y ∈ I, ∀ t ∈ Ioo 0 Real.pi, HasDerivAt (fun t => F (y, t)) (Ft (y, t)) t
  dyt : ∀ y ∈ I, ∀ t ∈ Ioo 0 Real.pi, HasDerivAt (fun t => Fy (y, t)) (Fyt (y, t)) t

variable {I : Set ℝ}

theorem ud (hI : IsOpen I) : UniqueDiffOn ℝ (I ×ˢ Icc 0 Real.pi) := hI.uniqueDiffOn.prod (uniqueDiffOn_Icc Real.pi_pos)

theorem line_y (hI : IsOpen I) {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g (I ×ˢ Icc 0 Real.pi)) {y t : ℝ} (hy : y ∈ I) (ht : t ∈ Icc 0 Real.pi) :
    HasDerivAt (fun y => g (y, t)) (fderivWithin ℝ g (I ×ˢ Icc 0 Real.pi) (y, t) (1, 0)) y := by
  have h1 := (hg (y, t) ⟨hy, ht⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun y : ℝ => (y, t)) (1, 0) I y := ((hasDerivAt_id y).prodMk (hasDerivAt_const y t)).hasDerivWithinAt
  exact (h1.comp_hasDerivWithinAt y h2 (show MapsTo (fun y : ℝ => (y, t)) I (I ×ˢ Icc 0 Real.pi) from fun x hx => ⟨hx, ht⟩)).hasDerivAt (hI.mem_nhds hy)

theorem line_t {g : ℝ × ℝ → ℝ} (hg : DifferentiableOn ℝ g (I ×ˢ Icc 0 Real.pi)) {y t : ℝ} (hy : y ∈ I) (ht : t ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun t => g (y, t)) (fderivWithin ℝ g (I ×ˢ Icc 0 Real.pi) (y, t) (0, 1)) t := by
  have h1 := (hg (y, t) ⟨hy, Ioo_subset_Icc_self ht⟩).hasFDerivWithinAt
  have h2 : HasDerivWithinAt (fun t : ℝ => (y, t)) (0, 1) (Icc 0 Real.pi) t := ((hasDerivAt_const t y).prodMk (hasDerivAt_id t)).hasDerivWithinAt
  exact (h1.comp_hasDerivWithinAt t h2 (show MapsTo (fun t : ℝ => (y, t)) (Icc 0 Real.pi) (I ×ˢ Icc 0 Real.pi) from fun x hx => ⟨hy, hx⟩)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem reg_of_smooth (hI : IsOpen I) {F : ℝ × ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (I ×ˢ Icc 0 Real.pi)) : ∃ Fy Ft Fyt, Reg I F Fy Ft Fyt := by
  set D := I ×ˢ Icc 0 Real.pi with hD
  have hu : UniqueDiffOn ℝ D := ud hI
  have h1 : ContDiffOn ℝ ∞ (fderivWithin ℝ F D) D := hF.fderivWithin hu (by simp)
  have h2 : ∀ v : ℝ × ℝ, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ F D p v) D := fun v => h1.clm_apply contDiffOn_const
  have h3 : ∀ v w : ℝ × ℝ, ContDiffOn ℝ ∞ (fun p => fderivWithin ℝ (fun p => fderivWithin ℝ F D p v) D p w) D := fun v w =>
    ((h2 v).fderivWithin hu (by simp)).clm_apply contDiffOn_const
  refine ⟨fun p => fderivWithin ℝ F D p (1, 0), fun p => fderivWithin ℝ F D p (0, 1), fun p => fderivWithin ℝ (fun p => fderivWithin ℝ F D p (0, 1)) D p (1, 0),
    hF.continuousOn, (h2 _).continuousOn, (h2 _).continuousOn, (h3 _ _).continuousOn, fun y hy t ht => line_y hI (hF.differentiableOn (by simp)) hy ht,
    fun y hy t ht => line_y hI ((h2 _).differentiableOn (by simp)) hy ht, fun y hy t ht => line_t (hF.differentiableOn (by simp)) hy ht, fun y hy t ht => ?_⟩
  refine (line_t ((h2 (1, 0)).differentiableOn (by simp)) hy ht).congr_deriv ?_
  -- the mixed derivatives agree inside
  have hn : D ∈ 𝓝 (y, t) := prod_mem_nhds (hI.mem_nhds hy) (Icc_mem_nhds ht.1 ht.2)
  have hc : ContDiffAt ℝ ∞ F (y, t) := hF.contDiffAt hn
  have e1 : ∀ᶠ p in 𝓝 (y, t), fderivWithin ℝ F D p = fderiv ℝ F p := by
    filter_upwards [eventually_mem_nhds_iff.2 hn] with p hp using fderivWithin_of_mem_nhds hp
  have e2 : ∀ v w : ℝ × ℝ, fderivWithin ℝ (fun p => fderivWithin ℝ F D p v) D (y, t) w = fderiv ℝ (fderiv ℝ F) (y, t) w v := fun v w => by
    rw [fderivWithin_of_mem_nhds hn, (show (fun p => fderivWithin ℝ F D p v) =ᶠ[𝓝 (y, t)] fun p => fderiv ℝ F p v from e1.mono fun p hp => by simp only [hp]).fderiv_eq]
    have h5 : DifferentiableAt ℝ (fderiv ℝ F) (y, t) := (hc.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [fderiv_clm_apply h5 (differentiableAt_const v)]; simp
  rw [e2, e2]
  exact (hc.isSymmSndFDerivAt (by simp)).eq _ _

theorem Reg.comb {F Fy Ft Fyt G Gy Gt Gyt : ℝ × ℝ → ℝ} (hF : Reg I F Fy Ft Fyt) (hG : Reg I G Gy Gt Gyt) (k : ℝ) :
    Reg I (fun p => F p - k * G p) (fun p => Fy p - k * Gy p) (fun p => Ft p - k * Gt p) (fun p => Fyt p - k * Gyt p) where
  c := hF.c.sub (hG.c.const_mul k)
  cy := hF.cy.sub (hG.cy.const_mul k)
  ct := hF.ct.sub (hG.ct.const_mul k)
  cyt := hF.cyt.sub (hG.cyt.const_mul k)
  dy y hy t ht := (hF.dy y hy t ht).sub ((hG.dy y hy t ht).const_mul k)
  dty y hy t ht := (hF.dty y hy t ht).sub ((hG.dty y hy t ht).const_mul k)
  dt y hy t ht := (hF.dt y hy t ht).sub ((hG.dt y hy t ht).const_mul k)
  dyt y hy t ht := (hF.dyt y hy t ht).sub ((hG.dyt y hy t ht).const_mul k)

/-- The operator on a regular function. -/
theorem Reg.op (hI : IsOpen I) {F Fy Ft Fyt : ℝ × ℝ → ℝ} (hF : Reg I F Fy Ft Fyt) (V : ℝ × ℝ → ℝ) {p : ℝ × ℝ} (hp : p ∈ PrescribedMean.cyl I) :
    PrescribedMean.endOp V F p = 2 * Fyt p + V p * F p := by
  rw [PrescribedMean.endOp]
  have h : (fun s => deriv (fun t => F (s, t)) p.2) =ᶠ[𝓝 p.1] fun s => Ft (s, p.2) := by
    filter_upwards [hI.mem_nhds hp.1] with s hs using (hF.dt s hs p.2 hp.2).deriv
  rw [h.deriv_eq, (hF.dty p.1 hp.1 p.2 (Ioo_subset_Icc_self hp.2)).deriv]

/-- **Integration by parts** on a rectangle, if the products vanish at the ends in `y`. -/
theorem Reg.parts {A Ay At Ayt B By Bt Byt : ℝ × ℝ → ℝ} (hA : Reg I A Ay At Ayt) (hB : Reg I B By Bt Byt) {c d : ℝ} (hcd : c ≤ d) (hI : Icc c d ⊆ I)
    (hz : ∀ t ∈ Ioo 0 Real.pi, A (c, t) * Bt (c, t) = 0 ∧ A (d, t) * Bt (d, t) = 0) :
    ∫ p in Icc c d ×ˢ Icc 0 Real.pi, (Ayt p * B p - A p * Byt p) = ∫ y in c..d, (Ay (y, Real.pi) * B (y, Real.pi) - Ay (y, 0) * B (y, 0)) := by
  have hp0 := Real.pi_pos.le
  have hK : IsCompact (Icc c d ×ˢ Icc 0 Real.pi) := isCompact_Icc.prod isCompact_Icc
  have hs : Icc c d ×ˢ Icc 0 Real.pi ⊆ I ×ˢ Icc 0 Real.pi := prod_mono hI le_rfl
  have i1 : IntegrableOn (fun p => Ayt p * B p) (Icc c d ×ˢ Icc 0 Real.pi) := ((hA.cyt.mul hB.c).mono hs).integrableOn_compact hK
  have i2 : IntegrableOn (fun p => A p * Byt p) (Icc c d ×ˢ Icc 0 Real.pi) := ((hA.c.mul hB.cyt).mono hs).integrableOn_compact hK
  have i3 : IntegrableOn (fun p => Ay p * Bt p) (Icc c d ×ˢ Icc 0 Real.pi) := ((hA.cy.mul hB.ct).mono hs).integrableOn_compact hK
  have row : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (I ×ˢ Icc 0 Real.pi) → ∀ y ∈ Icc c d, ContinuousOn (fun t => f (y, t)) (Icc 0 Real.pi) := fun hf y hy =>
    hf.comp (by fun_prop) fun t ht => ⟨hI hy, ht⟩
  have col : ∀ {f : ℝ × ℝ → ℝ}, ContinuousOn f (I ×ˢ Icc 0 Real.pi) → ∀ t ∈ Icc 0 Real.pi, ContinuousOn (fun y => f (y, t)) (Icc c d) := fun hf t ht =>
    hf.comp (by fun_prop) fun y hy => ⟨hI hy, ht⟩
  have iv : ∀ {f : ℝ → ℝ} {a b : ℝ}, a ≤ b → ContinuousOn f (Icc a b) → IntervalIntegrable f volume a b := fun hab hf => (by rwa [uIcc_of_le hab] : ContinuousOn _ (uIcc _ _)).intervalIntegrable
  -- rows
  have r1 : ∀ y ∈ Icc c d, ∫ t in Icc 0 Real.pi, Ayt (y, t) * B (y, t) = (Ay (y, Real.pi) * B (y, Real.pi) - Ay (y, 0) * B (y, 0)) - ∫ t in Icc 0 Real.pi, Ay (y, t) * Bt (y, t) := fun y hy => by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hp0, ← intervalIntegral.integral_of_le hp0, eq_sub_iff_add_eq]
    refine (intervalIntegral.integral_add (iv hp0 (row (hA.cyt.mul hB.c) y hy)) (iv hp0 (row (hA.cy.mul hB.ct) y hy))).symm.trans ?_
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hp0 (row (hA.cy.mul hB.c) y hy) (fun t ht => (hA.dyt y (hI hy) t ht).mul (hB.dt y (hI hy) t ht))
      (iv hp0 ((row (hA.cyt.mul hB.c) y hy).add (row (hA.cy.mul hB.ct) y hy)))
  -- columns
  have r2 : ∀ t ∈ Ioo 0 Real.pi, ∫ y in Icc c d, Ay (y, t) * Bt (y, t) = -∫ y in Icc c d, A (y, t) * Byt (y, t) := fun t ht => by
    have ht' := Ioo_subset_Icc_self ht
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd, ← intervalIntegral.integral_of_le hcd, eq_neg_iff_add_eq_zero]
    refine (intervalIntegral.integral_add (iv hcd (col (hA.cy.mul hB.ct) t ht')) (iv hcd (col (hA.c.mul hB.cyt) t ht'))).symm.trans ?_
    refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hcd (f := fun y => A (y, t) * Bt (y, t)) (col (hA.c.mul hB.ct) t ht')
      (fun y hy => (hA.dy y (hI (Ioo_subset_Icc_self hy)) t ht').mul (hB.dty y (hI (Ioo_subset_Icc_self hy)) t ht'))
      (iv hcd ((col (hA.cy.mul hB.ct) t ht').add (col (hA.c.mul hB.cyt) t ht')))).trans ?_
    simp only [(hz t ht).1, (hz t ht).2, sub_zero]
  have e2 : ∫ p in Icc c d ×ˢ Icc 0 Real.pi, Ay p * Bt p = -∫ p in Icc c d ×ˢ Icc 0 Real.pi, A p * Byt p := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ (by rwa [Measure.prod_restrict]), integral_prod_symm _ (by rwa [Measure.prod_restrict]), ← integral_neg,
      integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => r2 t ht
  have j3 : IntegrableOn (fun y => ∫ t in Icc 0 Real.pi, Ay (y, t) * Bt (y, t)) (Icc c d) := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at i3
    exact i3.integral_prod_left
  have j4 : ContinuousOn (fun y => Ay (y, Real.pi) * B (y, Real.pi) - Ay (y, 0) * B (y, 0)) (Icc c d) :=
    (col (hA.cy.mul hB.c) _ ⟨hp0, le_rfl⟩).sub (col (hA.cy.mul hB.c) _ ⟨le_rfl, hp0⟩)
  have e1 : ∫ p in Icc c d ×ˢ Icc 0 Real.pi, Ayt p * B p =
      (∫ y in Icc c d, (Ay (y, Real.pi) * B (y, Real.pi) - Ay (y, 0) * B (y, 0))) - ∫ p in Icc c d ×ˢ Icc 0 Real.pi, Ay p * Bt p := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ i1, setIntegral_prod _ i3, ← integral_sub (j4.integrableOn_compact isCompact_Icc) j3]
    exact setIntegral_congr_fun measurableSet_Icc fun y hy => r1 y hy
  rw [integral_sub i1 i2, e1, e2, intervalIntegral.integral_of_le hcd, ← integral_Icc_eq_integral_Ioc]; ring

end ZeroWaves.Rg
