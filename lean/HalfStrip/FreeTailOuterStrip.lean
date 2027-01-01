/-
The outer part of a tail, 27: functions that are integrable on the bounded parts of the band, and the weak equations on almost every line.
-/
import HalfStrip.FreeTailOuterProd

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam : ℝ} {g e l : ℝ × ℝ → ℝ}

/-- Integrability on the bounded parts of the band. -/
def Str (c : ℝ) (u : ℝ × ℝ → ℝ) : Prop := ∀ R, IntegrableOn u (Icc (-R) R ×ˢ Ioo (-c) c)

theorem str_measure (c R : ℝ) : (volume : Measure (ℝ × ℝ)).restrict (Icc (-R) R ×ˢ Ioo (-c) c) = (volume.restrict (Icc (-R) R)).prod (volume.restrict (Ioo (-c) c)) := by
  rw [Measure.volume_eq_prod, Measure.prod_restrict]

theorem str_of (hc : 0 < c) {u : ℝ × ℝ → ℝ} (hu : Measurable u) (hf : ∫⁻ p in band c, ENNReal.ofReal (u p ^ 2 * wall c p.2 / bra p.1) < ⊤) : Str c u := by
  intro R
  have hi : Integrable fun U => (Icc (-R) R).indicator (fun _ => (1 : ℝ)) U ^ 2 * bra U := by
    have e : (fun U => (Icc (-R) R).indicator (fun _ => (1 : ℝ)) U ^ 2 * bra U) = (Icc (-R) R).indicator bra := by
      ext U; by_cases h : U ∈ Icc (-R) R
      · simp [indicator_of_mem h]
      · simp [indicator_of_notMem h]
    rw [e, integrable_indicator_iff measurableSet_Icc]
    exact continuous_bra.continuousOn.integrableOn_compact isCompact_Icc
  have h := int_band hc hu hf (φ := (Icc (-R) R).indicator fun _ => (1 : ℝ)) (measurable_const.indicator measurableSet_Icc) hi (θ := fun _ => 1) measurable_const (B := 1) (by simp)
  have sub : Icc (-R) R ×ˢ Ioo (-c) c ⊆ band c := prod_mono (subset_univ _) subset_rfl
  refine (IntegrableOn.mono_set h sub).congr_fun (fun p hp => ?_) (measurableSet_Icc.prod measurableSet_Ioo)
  simp only [prd]; rw [indicator_of_mem hp.1]; simp

theorem Str.add {u w : ℝ × ℝ → ℝ} (h : Str c u) (h' : Str c w) : Str c fun p => u p + w p := fun R => (h R).add (h' R)
theorem Str.sub {u w : ℝ × ℝ → ℝ} (h : Str c u) (h' : Str c w) : Str c fun p => u p - w p := fun R => (h R).sub (h' R)

theorem Str.mul {u m : ℝ × ℝ → ℝ} (h : Str c u) (hm : Continuous m) : Str c fun p => m p * u p := by
  intro R
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc (-R) R ×ˢ Icc (-c) c)).exists_bound_of_continuousOn hm.continuousOn
  refine (h R).bdd_mul (c := C) hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with p hp using hC p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩

theorem Str.loc {u : ℝ × ℝ → ℝ} (h : Str c u) : ∀ᵐ v ∂volume.restrict (Ioo (-c) c), LocallyIntegrable fun U => u (U, v) := by
  have : ∀ N : ℕ, ∀ᵐ v ∂volume.restrict (Ioo (-c) c), IntegrableOn (fun U => u (U, v)) (Icc (-(N : ℝ)) N) := by
    intro N
    have := h N
    rw [IntegrableOn, str_measure] at this
    exact this.prod_left_ae
  filter_upwards [ae_all_iff.mpr this] with v hv U
  obtain ⟨N, hN⟩ := exists_nat_gt |U|
  exact ⟨_, Icc_mem_nhds (abs_lt.mp hN).1 (abs_lt.mp hN).2, hv N⟩

/-- The integral of the absolute value over a bounded part of a line. -/
noncomputable def kk (u : ℝ × ℝ → ℝ) (R v : ℝ) : ℝ := ∫ U in Icc (-R) R, |u (U, v)|

theorem Str.kk {u : ℝ × ℝ → ℝ} (h : Str c u) (R : ℝ) : IntegrableOn (kk u R) (Ioo (-c) c) := by
  have := (h R).abs
  rw [str_measure] at this
  exact this.integral_prod_right

/-- The right-hand side of the equation for `e`. -/
noncomputable def rh (lam : ℝ) (g l : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := 1 / 4 * (l p + p.1 * p.2 * g p - lam * g p)

theorem rh_str (hg : Str c g) (hl : Str c l) : Str c (rh lam g l) := by
  have h1 := (hl.add (hg.mul (m := fun p => p.1 * p.2) (by fun_prop))).sub (hg.mul (m := fun _ => lam) continuous_const)
  exact h1.mul (m := fun _ => 1 / 4) continuous_const

theorem rh_meas (hg : Measurable g) (hl : Measurable l) : Measurable (rh lam g l) := by unfold rh; fun_prop

/-- The weak equations of the pairings. -/
structure Weak (c lam : ℝ) (g e l : ℝ × ℝ → ℝ) : Prop where
  ig : ∀ Ψ, Tst c Ψ → Integrable (fun p => g p * Ψ p) (volume.restrict (band c))
  ie : ∀ Ψ, Tst c Ψ → Integrable (fun p => e p * Ψ p) (volume.restrict (band c))
  il : ∀ Ψ, Tst c Ψ → Integrable (fun p => l p * Ψ p) (volume.restrict (band c))
  dv : ∀ Ψ, Tst c Ψ → ∫ p in band c, g p * dV Ψ p = -∫ p in band c, e p * Ψ p
  zt : ∀ Ψ, Tst c Ψ → ∫ p in band c, g p * ZT lam Ψ p = ∫ p in band c, l p * Ψ p

theorem Weak.line_e (h : Weak c lam g e l) {χ φ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ χ) (h2 : HasCompactSupport χ) (h3 : ContDiff ℝ ∞ φ) (h4 : HasCompactSupport φ)
    (hd : ∀ U, HasDerivAt χ (φ U) U) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, (e (U, v) * φ U + rh lam g l (U, v) * χ U) = 0 := by
  have := slice_eq (c := c) (F := fun p => e p * φ p.1) (G := fun p => -(rh lam g l p * χ p.1)) fun θ c1 c2 c3 => ?_
  · filter_upwards [this] with v hv
    have i := hv.2.1.neg
    simp only [Pi.neg_def, neg_neg] at i
    rw [integral_add hv.1 i, hv.2.2, integral_neg]; ring
  have van := van_of_supp c2 c3
  have hθ : ∀ v, HasDerivAt θ (deriv θ v) v := fun v => (c1.differentiable (by simp) v).hasDerivAt
  have cθ : ContDiff ℝ ∞ (deriv θ) := (contDiff_infty_iff_deriv.mp c1).2
  have van' := van_deriv hθ van
  have t1 : Tst c (prd χ θ) := prd_tst h1 h2 c1 van
  have t2 : Tst c (prd φ θ) := prd_tst h3 h4 c1 van
  have t3 : Tst c (prd χ (deriv θ)) := prd_tst h1 h2 cθ van'
  have t4 : Tst c (prd φ (deriv θ)) := prd_tst h3 h4 cθ van'
  have i1 := h.ie _ t2
  have i2 := h.il _ t1
  have i3 := h.ig _ t1.mulV.mulU
  have i4 := h.ig _ t1
  have i5 := h.ig _ t4
  have e1 := h.zt _ t1
  have e2 := h.dv _ t2
  rw [dV_prd t2 hθ] at e2
  have ez : ∀ p, g p * ZT lam (prd χ θ) p = 4 * (g p * prd φ (deriv θ) p) - (g p * (p.1 * (p.2 * prd χ θ p)) - lam * (g p * prd χ θ p)) := by
    intro p
    simp only [ZT, dV_prd t1 hθ, dU_prd t3 hd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp only [ez] at e1
  have j0 : Integrable (fun p => g p * (p.1 * (p.2 * prd χ θ p)) - lam * (g p * prd χ θ p)) (volume.restrict (band c)) := i3.sub (i4.const_mul lam)
  rw [integral_sub (i5.const_mul 4) j0, integral_sub i3 (i4.const_mul lam), integral_const_mul, integral_const_mul, e2] at e1
  have er : ∀ p, -(rh lam g l p * χ p.1) * θ p.2 = -(1 / 4) * (l p * prd χ θ p) - (1 / 4 * (g p * (p.1 * (p.2 * prd χ θ p))) - 1 / 4 * lam * (g p * prd χ θ p)) := by
    intro p; simp only [rh, prd]; ring
  have ee : ∀ p, e p * φ p.1 * θ p.2 = e p * prd φ θ p := fun p => by simp only [prd]; ring
  simp only [er, ee]
  have j : Integrable (fun p => 1 / 4 * (g p * (p.1 * (p.2 * prd χ θ p))) - 1 / 4 * lam * (g p * prd χ θ p)) (volume.restrict (band c)) :=
    (i3.const_mul (1 / 4)).sub (i4.const_mul (1 / 4 * lam))
  refine ⟨i1, (i2.const_mul _).sub j, ?_⟩
  rw [integral_sub (i2.const_mul _) j, integral_sub (i3.const_mul _) (i4.const_mul _), integral_const_mul, integral_const_mul, integral_const_mul]
  linarith

/-- The function `g` is the primitive of `e` in the variable `v`, in the weak sense. -/
theorem Weak.line_g (h : Weak c lam g e l) {ψ : ℝ → ℝ} (h1 : ContDiff ℝ ∞ ψ) (h2 : HasCompactSupport ψ) (iE : Integrable (fun p => e p * ψ p.1) (volume.restrict (band c)))
    (iG : Integrable (fun p => g p * ψ p.1) (volume.restrict (band c))) :
    ∀ᵐ v ∂volume.restrict (Ioo (-c) c), ∫ U, g (U, v) * ψ U = ∫ x in Ioo (-c) c, if x < v then ∫ U, e (U, x) * ψ U else 0 := by
  have iE' := iE
  have iG' := iG
  rw [band_measure] at iE' iG'
  set E : ℝ → ℝ := fun x => ∫ U, e (U, x) * ψ U with hE
  have jE : Integrable E (volume.restrict (Ioo (-c) c)) := iE'.integral_prod_right
  have jG : Integrable (fun v => ∫ U, g (U, v) * ψ U) (volume.restrict (Ioo (-c) c)) := iG'.integral_prod_right
  have mE : Integrable (Function.uncurry fun v x : ℝ => if x < v then E x else 0) ((volume.restrict (Ioo (-c) c)).prod (volume.restrict (Ioo (-c) c))) := by
    have i0 : Integrable (fun p : ℝ × ℝ => (1 : ℝ) * E p.2) ((volume.restrict (Ioo (-c) c)).prod (volume.restrict (Ioo (-c) c))) := (integrable_const (1 : ℝ)).mul_prod jE
    refine (i0.indicator (measurableSet_lt measurable_snd measurable_fst)).congr (ae_of_all _ fun p => ?_)
    by_cases hp : p.2 < p.1 <;> simp [Function.uncurry, indicator, hp]
  have jP : Integrable (fun v => ∫ x in Ioo (-c) c, if x < v then E x else 0) (volume.restrict (Ioo (-c) c)) := mE.integral_prod_left
  have := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) (IntegrableOn.locallyIntegrableOn (s := Ioo (-c) c) (jG.sub jP)) fun η c1 c2 c3 => ?_
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [this] with v hv hm using sub_eq_zero.mp (hv hm)
  -- a primitive of `η` that vanishes near `c`
  obtain ⟨ε, ε0, hε⟩ := van_of_supp c2 c3
  have ii : ∀ x y, IntervalIntegrable η volume x y := fun x y => c1.continuous.intervalIntegrable x y
  set θ : ℝ → ℝ := fun v => ∫ t in c..v, η t with hθ
  have hd : ∀ v, HasDerivAt θ (η v) v := fun v =>
    intervalIntegral.integral_hasDerivAt_right (ii _ _) (c1.continuous.stronglyMeasurableAtFilter _ _) c1.continuous.continuousAt
  have cθ : ContDiff ℝ ∞ θ := by
    rw [contDiff_infty_iff_deriv]
    exact ⟨fun U => (hd U).differentiableAt, by rw [show deriv θ = η from funext fun U => (hd U).deriv]; exact c1⟩
  have van : ∃ ε, 0 < ε ∧ ∀ v, c - ε < v → θ v = 0 := by
    refine ⟨ε, ε0, fun v hv => ?_⟩
    refine intervalIntegral.integral_zero_ae (ae_of_all _ fun t ht => hε t ?_)
    rcases le_total c v with h | h
    · rw [uIoc_of_le h] at ht; linarith [ht.1]
    · rw [uIoc_of_ge h] at ht; linarith [ht.1]
  have t1 : Tst c (prd ψ θ) := prd_tst h1 h2 cθ van
  have e1 := h.dv _ t1
  rw [dV_prd t1 hd] at e1
  have k1 := h.ig _ (prd_tst h1 h2 c1 ⟨ε, ε0, hε⟩)
  have k2 := h.ie _ t1
  rw [band_measure] at e1 k1 k2
  rw [integral_prod_symm _ k1, integral_prod_symm _ k2] at e1
  have bη : ∃ B, ∀ v, ‖η v‖ ≤ B := c2.exists_bound_of_continuous c1.continuous
  obtain ⟨B, hB⟩ := bη
  have r1 : ∀ x ∈ Ioo (-c) c, θ x = -∫ v in Ioo (-c) c, if x < v then η v else 0 := by
    intro x hx
    rw [hθ]; simp only
    rw [intervalIntegral.integral_of_ge hx.2.le, integral_Ioc_eq_integral_Ioo, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
    congr 2; ext v
    by_cases h1 : v ∈ Ioo x c
    · have hm : v ∈ Ioo (-c) c := ⟨hx.1.trans h1.1, h1.2⟩
      rw [indicator_of_mem h1, indicator_of_mem hm, ite_eq_left h1.1]
    · rw [indicator_of_notMem h1]
      by_cases h2 : v ∈ Ioo (-c) c
      · rw [indicator_of_mem h2, ite_eq_right fun h3 => h1 ⟨h3, h2.2⟩]
      · rw [indicator_of_notMem h2]
  have a1 : ∫ v, η v • ((fun v => ∫ U, g (U, v) * ψ U) - fun v => ∫ x in Ioo (-c) c, if x < v then E x else 0) v =
      ∫ v in Ioo (-c) c, (η v * (∫ U, g (U, v) * ψ U) - η v * ∫ x in Ioo (-c) c, if x < v then E x else 0) := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioo (-c) c) fun v hv => by rw [image_eq_zero_of_notMem_tsupport fun hh => hv (c3 hh), zero_smul]]
    congr 1; ext v; simp only [Pi.sub_apply, smul_eq_mul, mul_sub]
  change ∫ v, η v • ((fun v => ∫ U, g (U, v) * ψ U) - fun v => ∫ x in Ioo (-c) c, if x < v then E x else 0) v = 0
  rw [a1, integral_sub (jG.bdd_mul (c := B) c1.continuous.aestronglyMeasurable (ae_of_all _ hB)) (jP.bdd_mul (c := B) c1.continuous.aestronglyMeasurable (ae_of_all _ hB))]
  have a2 : ∫ v in Ioo (-c) c, η v * (∫ U, g (U, v) * ψ U) = ∫ v in Ioo (-c) c, ∫ U, g (U, v) * prd ψ η (U, v) := by
    congr 1; ext v; rw [← integral_const_mul]; congr 1; ext U; simp only [prd]; ring
  have a3 : ∫ v in Ioo (-c) c, ∫ U, e (U, v) * prd ψ θ (U, v) = ∫ x in Ioo (-c) c, θ x * E x := by
    congr 1; ext v; rw [hE, ← integral_const_mul]; congr 1; ext U; simp only [prd]; ring
  have mE2 : Integrable (Function.uncurry fun v x : ℝ => η v * if x < v then E x else 0) ((volume.restrict (Ioo (-c) c)).prod (volume.restrict (Ioo (-c) c))) :=
    mE.bdd_mul (c := B) (f := fun p : ℝ × ℝ => η p.1) (by have := c1.continuous; fun_prop) (ae_of_all _ fun p => hB _)
  have a4 : ∫ v in Ioo (-c) c, (η v * ∫ x in Ioo (-c) c, if x < v then E x else 0) = -∫ x in Ioo (-c) c, θ x * E x := by
    calc _ = ∫ v in Ioo (-c) c, ∫ x in Ioo (-c) c, η v * if x < v then E x else 0 := by congr 1; ext v; rw [integral_const_mul]
      _ = ∫ x in Ioo (-c) c, ∫ v in Ioo (-c) c, η v * if x < v then E x else 0 := integral_integral_swap mE2
      _ = _ := by
        rw [← integral_neg]
        refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
        rw [r1 x hx, neg_mul, neg_neg, ← integral_mul_const]
        congr 1; ext v; split_ifs <;> simp
  rw [a2, e1, a3, a4]; ring

end HalfStrip.FreeTail.Outer
