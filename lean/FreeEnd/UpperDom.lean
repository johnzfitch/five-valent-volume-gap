/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 4, the upper bound: double primitives. A trial function is the sum of a
cutoff of the solution of the left end, of a product `α(s) sin rt`, and of a cutoff of the solution of the right end; each summand is the double
primitive of an explicit density.
-/
import FreeEnd.PartsDefs
import HalfStrip.Domain
import HalfStrip.FamilyTest
import HalfStrip.CornerCut

namespace FreeEnd.Upper

open HalfStrip HalfStrip.Corner MeasureTheory Set Filter Topology

/-- `F` is the double primitive of `μ` on the closed strip. -/
def Prim (F μ : ℝ × ℝ → ℝ) : Prop := ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn μ (box s t) ∧ F (s, t) = dprim μ (s, t)

theorem Prim.add {F F' μ μ' : ℝ × ℝ → ℝ} (h : Prim F μ) (h' : Prim F' μ') : Prim (fun p => F p + F' p) fun p => μ p + μ' p := by
  intro s t hs ht
  obtain ⟨a1, a2⟩ := h s t hs ht
  obtain ⟨b1, b2⟩ := h' s t hs ht
  refine ⟨a1.add b1, ?_⟩
  simp only [a2, b2, dprim]
  exact (integral_add a1 b1).symm

theorem Prim.congr {F F' μ μ' : ℝ × ℝ → ℝ} (h : Prim F μ) (h1 : ∀ p ∈ closedStrip, F' p = F p)
    (h2 : ∀ p ∈ strip, μ p = μ' p) : Prim F' μ' := by
  intro s t hs ht
  obtain ⟨a1, a2⟩ := h s t hs ht
  have hae : μ =ᵐ[volume.restrict (box s t)] μ' := by
    have : ∀ᵐ p ∂volume.restrict (box s t), p ∈ strip :=
      ae_mono ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)) (ae_restrict_mem measurableSet_strip)
    exact this.mono h2
  refine ⟨a1.congr hae, ?_⟩
  rw [h1 (s, t) ⟨hs, ht⟩, a2]
  exact integral_congr_ae hae

/-- The criterion: a double primitive of `(g - V F) / 2` with `F`, `g` square integrable is in the domain. -/
theorem mem_graph {m dn : ℕ} {lam : ℤ} {c : ℝ} (hc : 0 < c) {F g : ℝ × ℝ → ℝ} (h1 : ContinuousOn F closedStrip)
    (m1 : MemLp F 2 (volume.restrict strip)) (m2 : MemLp g 2 (volume.restrict strip)) (h2 : ∀ t ∈ Icc 0 Real.pi, F (0, t) = 0)
    (h3 : ∀ s, 0 ≤ s → F (s, 0) = 0) (h4 : Even dn → ∀ s, 0 ≤ s → F (s, Real.pi) = 0)
    (h5 : ∃ α : ℝ, 0 < α ∧ ∃ C : ℝ, ∀ p ∈ closedStrip, (dist p (0, 0) ≤ 1 → |F p| ≤ C * dist p (0, 0) ^ α) ∧
      (dist p (0, Real.pi) ≤ 1 → |F p| ≤ C * dist p (0, Real.pi) ^ α))
    (h6 : Prim F fun p => (g p - potential m (dn / 2) lam c p * F p) / 2) :
    (m1.toLp F, m2.toLp g) ∈ stripGraph m (dn / 2) lam c (Even dn) := by
  refine InDomain.mem_stripGraph hc ⟨F, h1, m1.coeFn_toLp, h2, h3, h4, h5, fun s t hs ht => ?_⟩
  obtain ⟨a1, a2⟩ := h6 s t hs ht
  have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), 2 * ((g p - potential m (dn / 2) lam c p * F p) / 2) =
      m2.toLp g p - potential m (dn / 2) lam c p * F p := by
    filter_upwards [ae_mono ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)) m2.coeFn_toLp] with p hp
    rw [hp]; ring
  refine ⟨(Integrable.const_mul (show Integrable _ (volume.restrict (Ioc 0 s ×ˢ Ioc 0 t)) from a1) 2).congr hae, ?_⟩
  rw [← integral_congr_ae hae, integral_const_mul, a2]
  change dprim _ (s, t) = 1 / 2 * (2 * dprim _ (s, t))
  ring

/-! ### The product -/

theorem prim_prod {α α' β β' : ℝ → ℝ} (h1 : ∀ s, 0 ≤ s → IntegrableOn α' (Ioc 0 s) ∧ α s = ∫ x in Ioc 0 s, α' x)
    (h2 : ∀ t, HasDerivAt β (β' t) t) (hc : Continuous β') (h0 : β 0 = 0) : Prim (fun p => α p.1 * β p.2) fun p => α' p.1 * β' p.2 := by
  intro s t hs ht
  obtain ⟨a1, a2⟩ := h1 s hs
  have b1 : IntegrableOn β' (Ioc 0 t) := (hc.intervalIntegrable 0 t).1
  have b2 : β t = ∫ x in Ioc 0 t, β' x := by
    rw [← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h2 x) (hc.intervalIntegrable _ _), h0, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [IntegrableOn, restrict_box_eq]; exact a1.mul_prod b1
  · rw [dprim, restrict_box_eq]
    simp only [a2, b2]
    exact (integral_prod_mul _ _).symm

/-! ### The left end -/

/-- The derivative in `t`. -/
noncomputable def dt (P : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ := deriv (fun x => P (p.1, x)) p.2

theorem hasDerivAt_dt {P : ℝ × ℝ → ℝ} (hs : ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi)) {p : ℝ × ℝ} (hp : p ∈ strip) :
    HasDerivAt (fun x => P (p.1, x)) (fderiv ℝ P p (0, 1)) p.2 := by
  have hU : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have hs' : ContDiffOn ℝ 2 P strip := hs.mono (prod_mono le_rfl Ioo_subset_Icc_self)
  have e1 : HasDerivAt (fun t : ℝ => ((p.1, t) : ℝ × ℝ)) (0, 1) p.2 := (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((hs'.differentiableOn two_ne_zero).differentiableAt (hU.mem_nhds hp)).hasFDerivAt.comp_hasDerivAt p.2 e1

theorem continuousOn_dt {P : ℝ × ℝ → ℝ} (hs : ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi)) : ContinuousOn (dt P) strip := by
  have hU : IsOpen strip := isOpen_Ioi.prod isOpen_Ioo
  have hs' : ContDiffOn ℝ 2 P strip := hs.mono (prod_mono le_rfl Ioo_subset_Icc_self)
  exact ((hs'.continuousOn_fderiv_of_isOpen hU (by norm_num)).clm_apply continuousOn_const).congr fun p hp => (hasDerivAt_dt hs hp).deriv

theorem prim_left {m n a C : ℝ} {closed : Prop} {P : ℝ × ℝ → ℝ} (hP : IsLeft m n closed P) (hs : ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi))
    (hC : ∀ s, 1 ≤ s → ∀ t ∈ Ioo 0 Real.pi, |dt P (s, t)| ≤ C) (ha : 1 ≤ a) :
    Prim (fun p => cutoff a p.1 * P p) fun p => cutoff a p.1 * (-(1 / 2) * (potential m n 0 0 p * P p)) + deriv (cutoff a) p.1 * dt P p := by
  obtain ⟨h1, -, h3, -, -, h6⟩ := hP
  set h : ℝ × ℝ → ℝ := fun p => -(1 / 2) * (potential m n 0 0 p * P p) with hh
  have hχ : ContDiff ℝ 1 (cutoff a) := contDiff_cutoff a (n := 1)
  have hd0 : ∀ x < a, deriv (cutoff a) x = 0 := fun x hx => by
    have : cutoff a =ᶠ[𝓝 x] fun _ => 1 := (eventually_lt_nhds hx).mono fun y hy => cutoff_one (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  have hpr : Prim P h := fun s t hs ht => by
    obtain ⟨a1, a2⟩ := h6 s t hs ht
    refine ⟨Integrable.const_mul (show Integrable _ (volume.restrict (Ioc 0 s ×ˢ Ioc 0 t)) from a1) _, ?_⟩
    rw [a2, ← integral_const_mul]; rfl
  -- the derivative in `t`
  have hU : IsOpen (Ioi (0 : ℝ) ×ˢ Ioo 0 Real.pi) := isOpen_Ioi.prod isOpen_Ioo
  have hder : ∀ p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 Real.pi, HasDerivAt (fun x => P (p.1, x)) (fderiv ℝ P p (0, 1)) p.2 := fun p hp => hasDerivAt_dt hs hp
  have hcont : ContinuousOn (dt P) (Ioi 0 ×ˢ Ioo 0 Real.pi) := continuousOn_dt hs
  intro s t hs0 ht
  obtain ⟨i1, e1⟩ := hpr s t hs0 ht
  -- the second density is integrable
  have hbox : ∀ᵐ p ∂volume.restrict (box s t), p ∈ Ioi (0 : ℝ) ×ˢ Ioo 0 Real.pi :=
    ae_mono ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)) (ae_restrict_mem measurableSet_strip)
  have hd : Continuous (deriv (cutoff a)) := hχ.continuous_deriv le_rfl
  obtain ⟨D, hD0, hD⟩ := exists_bound_fst hd s t
  have i2 : IntegrableOn (fun p => deriv (cutoff a) p.1 * dt P p) (box s t) := by
    have hfin : IsFiniteMeasure (volume.restrict (box s t)) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_box_lt_top _ _⟩
    refine Integrable.of_bound (C := D * |C|) ?_ ?_
    · refine AEStronglyMeasurable.mul (hd.comp continuous_fst).aestronglyMeasurable ?_
      refine (hcont.aestronglyMeasurable (μ := volume) hU.measurableSet).mono_measure ?_
      exact (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)
    · filter_upwards [hbox, ae_restrict_mem (measurableSet_box s t)] with p hp hp'
      rw [Real.norm_eq_abs, abs_mul]
      rcases lt_or_ge p.1 1 with h7 | h7
      · rw [hd0 _ (h7.trans_le ha), abs_zero, zero_mul]; positivity
      · exact mul_le_mul (hD p hp') ((hC p.1 h7 p.2 hp.2).trans (le_abs_self C)) (abs_nonneg _) hD0
  refine ⟨(integrableOn_fst_mul hχ.continuous i1).add i2, ?_⟩
  have e2 := dprim_cut_fst hχ (p := (s, t)) (h := h) i1
  have i3 := integrableOn_fst_mul hd (integrableOn_sprim i1)
  have i4 := integrableOn_fst_mul hχ.continuous i1
  -- the two densities have the same integrals in `t`
  have key : ∫ p in box s t, deriv (cutoff a) p.1 * sprim h p = ∫ p in box s t, deriv (cutoff a) p.1 * dt P p := by
    rw [IntegrableOn, restrict_box_eq] at i2 i3
    rw [restrict_box_eq, integral_prod _ i2, integral_prod _ i3]
    refine integral_congr_ae ((ae_restrict_mem measurableSet_Ioc).mono fun x hx => ?_)
    simp only [integral_const_mul]
    rcases lt_or_ge x 1 with h7 | h7
    · rw [hd0 _ (h7.trans_le ha), zero_mul, zero_mul]
    congr 1
    have hx0 : 0 < x := by linarith
    have f1 : ∫ y in Ioc 0 t, sprim h (x, y) = P (x, t) := by
      rw [(hpr x t hx0.le ht).2]
      exact tprimC_sprim (p := (x, t)) (hpr x t hx0.le ht).1
    rw [f1, ← intervalIntegral.integral_of_le ht.1]
    have f2 : ContinuousOn (fun y => P (x, y)) (Icc 0 t) :=
      h1.comp (by fun_prop) fun y hy => ⟨hx0.le, hy.1, hy.2.trans ht.2⟩
    have f3 : ∀ y ∈ Ioo 0 t, HasDerivAt (fun y => P (x, y)) (dt P (x, y)) y := fun y hy =>
      (hder (x, y) ⟨hx0, hy.1, hy.2.trans_le ht.2⟩).differentiableAt.hasDerivAt
    have f4 : IntervalIntegrable (fun y => dt P (x, y)) volume 0 t := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht.1]
      refine Integrable.of_bound (C := C) (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo) ((ae_restrict_mem measurableSet_Ioo).mono fun y hy =>
        hC x h7 y ⟨hy.1, hy.2.trans_le ht.2⟩)
      exact hcont.comp (by fun_prop) fun y hy => ⟨hx0, hy.1, hy.2.trans_le ht.2⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 f2 f3 f4, h3 x hx0.le, sub_zero]
  change cutoff a s * P (s, t) = _
  rw [e1, ← e2]
  simp only [dprim]
  rw [integral_add i4 i3, integral_add i4 i2, key]

/-! ### The right end -/

theorem prim_right {lam : ℤ} {A : ℝ × ℝ → ℝ} (hA : IsRight lam A) (h0 : ∀ U, 0 ≤ U → A (U, 0) = 0) {T : ℝ} (hT : 0 ≤ T) (c : ℝ) (m n : ℝ) :
    Prim (fun p => (1 - cutoff T p.1) * A (c ^ 2 * Real.cosh p.1, p.2)) fun p => -deriv (cutoff T) p.1 * dt A (c ^ 2 * Real.cosh p.1, p.2) +
      (1 - cutoff T p.1) * (-(1 / 2) * ((potential m n lam c p - potential m n 0 0 p) * A (c ^ 2 * Real.cosh p.1, p.2))) := by
  have hA2 := hA.1
  have hχ : ContDiff ℝ 2 (cutoff T) := contDiff_cutoff T (n := 2)
  set F : ℝ × ℝ → ℝ := fun p => (1 - cutoff T p.1) * A (c ^ 2 * Real.cosh p.1, p.2) with hF
  have hF2 : ContDiff ℝ 2 F := by
    refine (contDiff_const.sub (hχ.comp contDiff_fst)).mul (hA2.comp ?_)
    exact (contDiff_const.mul (Real.contDiff_cosh.comp contDiff_fst)).prodMk contDiff_snd
  have hdt : ∀ p, dt A p = fderiv ℝ A p (0, 1) := fun p => (hasDerivAt_snd hA2 p.1 p.2).deriv
  have hmix : ∀ p ∈ strip, mixed F p = -deriv (cutoff T) p.1 * dt A (c ^ 2 * Real.cosh p.1, p.2) +
      (1 - cutoff T p.1) * (-(1 / 2) * ((potential m n lam c p - potential m n 0 0 p) * A (c ^ 2 * Real.cosh p.1, p.2))) := fun p hp => by
    have e1 : (fun s => deriv (fun t => F (s, t)) p.2) = fun s => (1 - cutoff T s) * fderiv ℝ A (c ^ 2 * Real.cosh s, p.2) (0, 1) := by
      ext s; exact ((hasDerivAt_snd hA2 (c ^ 2 * Real.cosh s) p.2).const_mul (1 - cutoff T s)).deriv
    have e2 : HasDerivAt (fun s => fderiv ℝ A (c ^ 2 * Real.cosh s, p.2) (0, 1))
        (mixed A (c ^ 2 * Real.cosh p.1, p.2) * (c ^ 2 * Real.sinh p.1)) p.1 :=
      HasDerivAt.comp (h₂ := fun u => fderiv ℝ A (u, p.2) (0, 1)) p.1 (hasDerivAt_fst hA2 (c ^ 2 * Real.cosh p.1) p.2) ((Real.hasDerivAt_cosh p.1).const_mul (c ^ 2))
    have e3 : HasDerivAt (fun s => 1 - cutoff T s) (-deriv (cutoff T) p.1) p.1 :=
      ((hχ.differentiable two_ne_zero p.1).hasDerivAt).const_sub 1
    have e4 := hA.2 (c ^ 2 * Real.cosh p.1) p.2 (by positivity) ⟨hp.2.1.le, hp.2.2.le⟩
    have e5 : mixed A (c ^ 2 * Real.cosh p.1, p.2) = -(Real.sin p.2 * (c ^ 2 * Real.cosh p.1 * Real.cos p.2 + lam) * A (c ^ 2 * Real.cosh p.1, p.2)) / 4 := by
      change 4 * mixed A (c ^ 2 * Real.cosh p.1, p.2) + _ = 0 at e4
      linarith
    unfold mixed
    rw [e1, (e3.fun_mul e2).deriv, e5, hdt]
    unfold potential
    ring
  have hz : F (0, 0) = 0 := by simp only [hF]; rw [cutoff_one hT, sub_self, zero_mul]
  refine (show Prim F (mixed F) from fun s t hs ht => ⟨?_, ?_⟩).congr (fun _ _ => rfl) hmix
  · exact ((mixed_continuous hF2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  · refine dprim_mixed hF2 hs ht.1 (fun x _ => ?_) ?_
    · simp only [hF]; rw [cutoff_one hT, sub_self, zero_mul]
    · simp only [hF]; rw [h0 _ (by positivity), mul_zero]

end FreeEnd.Upper
