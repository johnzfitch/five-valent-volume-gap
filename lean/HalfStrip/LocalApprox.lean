/-
The operator that takes a square integrable mixed derivative `h` on a bounded strip to the pair of `χ I h` and `ℒ(χ I h)`. It is bounded by
the corner bound, and it takes products `A'(s) B'(t)` to pairs of test functions.
-/
import HalfStrip.LocalCut

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

theorem exists_mul_op {S T C : ℝ} (hC : 0 ≤ C) {g : ℝ × ℝ → ℝ} (hg : Measurable g) (hb : ∀ p ∈ box S T, |g p| ≤ C) :
    ∃ A : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), A u =ᵐ[volume.restrict (box S T)] fun p => g p * u p := by
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S T)) (ν := volume.restrict (box S T)) (fun h p => g p * h p) hC
    (fun h hh => hg.aestronglyMeasurable.mul hh.aestronglyMeasurable) (fun h h' _ _ => .of_forall fun p => mul_add _ _ _)
    (fun a h _ => .of_forall fun p => mul_left_comm _ _ _) (fun h h' hh => hh.mono fun p hp => by simp only [hp])
    (fun h hh => by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' (measurableSet_box _ _) fun p hp => ?_
      rw [← ENNReal.ofReal_mul (sq_nonneg _), mul_pow, ← sq_abs (g p)]
      have := hb p hp
      gcongr)
  exact ⟨A, h1⟩

theorem exists_dprim_op {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) :
    ∃ A : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), A u =ᵐ[volume.restrict (box S T)] dprim u := by
  have hmem : ∀ᵐ p ∂volume.restrict (box S T), p ∈ box S T := ae_restrict_mem (measurableSet_box S T)
  have hi : ∀ h : ℝ × ℝ → ℝ, MemLp h 2 (volume.restrict (box S T)) → IntegrableOn h (box S T) := fun h hh => hh.integrable one_le_two
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S T)) (ν := volume.restrict (box S T)) dprim (mul_nonneg hS hT)
    (fun h hh => aestronglyMeasurable_dprim (hi h hh))
    (fun h h' hh hh' => hmem.mono fun p hp => dprim_add (hi h hh) (hi h' hh') hp.1.2 hp.2.2)
    (fun a h _ => .of_forall fun p => dprim_const_mul a h p) (fun h h' hh => hmem.mono fun p hp => dprim_congr hh hp.1.2 hp.2.2)
    (fun h hh => lintegral_dprim_le hS hT hh.aestronglyMeasurable)
  exact ⟨A, h1⟩

theorem exists_sprim_op {S T : ℝ} (hS : 0 ≤ S) :
    ∃ A : Lp ℝ 2 (volume.restrict (box S T)) →L[ℝ] Lp ℝ 2 (volume.restrict (box S T)),
      ∀ u : Lp ℝ 2 (volume.restrict (box S T)), A u =ᵐ[volume.restrict (box S T)] sprim u := by
  have hi : ∀ h : ℝ × ℝ → ℝ, MemLp h 2 (volume.restrict (box S T)) → IntegrableOn h (box S T) := fun h hh => hh.integrable one_le_two
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S T)) (ν := volume.restrict (box S T)) sprim hS
    (fun h hh => aestronglyMeasurable_sprim hh.aestronglyMeasurable) (fun h h' hh hh' => sprim_add (hi h hh) (hi h' hh'))
    (fun a h _ => .of_forall fun p => sprim_const_mul a h p) (fun h h' hh => sprim_congr hh)
    (fun h hh => lintegral_sprim_le hS hh.aestronglyMeasurable)
  exact ⟨A, h1⟩

/-- Extension by zero from a bounded strip. -/
theorem exists_ext_op (S : ℝ) : ∃ A : Lp ℝ 2 (volume.restrict (box S Real.pi)) →L[ℝ] H,
    ∀ u : Lp ℝ 2 (volume.restrict (box S Real.pi)), A u =ᵐ[volume.restrict strip] (box S Real.pi).indicator u := by
  have hle : (volume.restrict strip).restrict (box S Real.pi) ≤ volume.restrict (box S Real.pi) := by
    rw [Measure.restrict_restrict (measurableSet_box _ _)]; exact Measure.restrict_mono inter_subset_left le_rfl
  obtain ⟨A, h1, -⟩ := exists_clm (μ := volume.restrict (box S Real.pi)) (ν := volume.restrict strip) (fun h => (box S Real.pi).indicator h)
    zero_le_one (fun h hh => (aestronglyMeasurable_indicator_iff (measurableSet_box _ _)).2 (hh.aestronglyMeasurable.mono_measure hle))
    (fun h h' _ _ => .of_forall fun p => by by_cases hp : p ∈ box S Real.pi <;> simp [hp])
    (fun a h _ => .of_forall fun p => by by_cases hp : p ∈ box S Real.pi <;> simp [hp])
    (fun h h' hh => (ae_restrict_iff' (measurableSet_box S Real.pi)).1 (ae_mono hle hh) |>.mono fun p hp => by
      by_cases h : p ∈ box S Real.pi
      · simp only [indicator_of_mem h, hp h]
      · simp only [indicator_of_notMem h])
    (fun h hh => by
      have : ∀ p, ENNReal.ofReal ((box S Real.pi).indicator h p ^ 2) = (box S Real.pi).indicator (fun p => ENNReal.ofReal (h p ^ 2)) p :=
        fun p => by by_cases hp : p ∈ box S Real.pi <;> simp [hp]
      simp_rw [this]
      rw [lintegral_indicator (measurableSet_box _ _)]
      simpa using lintegral_mono' hle le_rfl)
  exact ⟨A, h1⟩

/-- The operator `h ↦ (χ I h, ℒ(χ I h))`. -/
theorem exists_graph_op (lam c : ℝ) {a : ℝ} (ha : 0 ≤ a) : ∃ Ψ : Lp ℝ 2 (volume.restrict (box (a + 1) Real.pi)) →L[ℝ] H × H,
    ∀ u : Lp ℝ 2 (volume.restrict (box (a + 1) Real.pi)), (Ψ u).1 =ᵐ[volume.restrict strip] (fun p => cutoff a p.1 * dprim u p) ∧
      (Ψ u).2 =ᵐ[volume.restrict strip] fun p => 2 * (cutoff a p.1 * u p + deriv (cutoff a) p.1 * sprim u p) +
        potential 0 (1 / 2) lam c p * (cutoff a p.1 * dprim u p) := by
  have hS : 0 ≤ a + 1 := by linarith
  have hχ : ContDiff ℝ 1 (cutoff a) := contDiff_cutoff a (n := 1)
  have hd : Continuous (deriv (cutoff a)) := hχ.continuous_deriv le_rfl
  obtain ⟨C, hC0, hC⟩ := potential_half_bound lam c (a + 1)
  obtain ⟨D, hD0, hD⟩ := exists_bound_fst hd (a + 1) Real.pi
  obtain ⟨X, hX⟩ := exists_mul_op (S := a + 1) (T := Real.pi) zero_le_one (g := fun p => cutoff a p.1)
    (hχ.continuous.comp continuous_fst).measurable fun p _ => abs_cutoff_le a p.1
  obtain ⟨X', hX'⟩ := exists_mul_op (S := a + 1) (T := Real.pi) hD0 (g := fun p => deriv (cutoff a) p.1)
    (hd.comp continuous_fst).measurable hD
  obtain ⟨W, hW⟩ := exists_mul_op hC0 (by fun_prop) hC
  obtain ⟨I, hI⟩ := exists_dprim_op hS Real.pi_pos.le
  obtain ⟨P, hP⟩ := exists_sprim_op (T := Real.pi) hS
  obtain ⟨T, hT, -⟩ := exists_model_op (a + 1) Real.pi
  obtain ⟨E, hE⟩ := exists_ext_op (a + 1)
  refine ⟨(E ∘L (X ∘L I)).prod (E ∘L ((2 : ℝ) • ((X + X' ∘L P) + X ∘L (W ∘L I + T)))), fun u => ⟨?_, ?_⟩⟩
  · have h1 : ∀ᵐ p ∂volume.restrict strip, p ∈ box (a + 1) Real.pi → X (I u) p = cutoff a p.1 * dprim u p := by
      refine ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_box _ _)).1 ?_)
      filter_upwards [hX (I u), hI u] with p h1 h2
      rw [h1, h2]
    filter_upwards [hE (X (I u)), h1, ae_restrict_mem measurableSet_strip] with p h2 h3 h4
    change E (X (I u)) p = _
    rw [h2]
    by_cases h : p.1 ≤ a + 1
    · have hp : p ∈ box (a + 1) Real.pi := ⟨⟨h4.1, h⟩, h4.2.1, h4.2.2.le⟩
      rw [indicator_of_mem hp, h3 hp]
    · rw [indicator_of_notMem fun h' => h h'.1.2, cutoff_zero (not_le.1 h).le, zero_mul]
  · set v := ((2 : ℝ) • ((X + X' ∘L P) + X ∘L (W ∘L I + T))) u with hv
    have hv' : v = (2 : ℝ) • ((X u + X' (P u)) + X (W (I u) + T u)) := rfl
    have h1 : ∀ᵐ p ∂volume.restrict strip, p ∈ box (a + 1) Real.pi →
        v p = 2 * (cutoff a p.1 * u p + deriv (cutoff a) p.1 * sprim u p) +
          potential 0 (1 / 2) lam c p * (cutoff a p.1 * dprim u p) := by
      refine ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_box _ _)).1 ?_)
      rw [hv']
      filter_upwards [Lp.coeFn_smul (2 : ℝ) ((X u + X' (P u)) + X (W (I u) + T u)), Lp.coeFn_add (X u + X' (P u)) (X (W (I u) + T u)),
        Lp.coeFn_add (X u) (X' (P u)), hX u, hX' (P u), hP u, hX (W (I u) + T u), Lp.coeFn_add (W (I u)) (T u), hW (I u), hI u, hT u]
        with p b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11
      rw [b1, Pi.smul_apply, b2, Pi.add_apply, b3, Pi.add_apply, b4, b5, b6, b7, b8, Pi.add_apply, b9, b10, b11, smul_eq_mul]
      ring
    filter_upwards [hE v, h1, ae_restrict_mem measurableSet_strip] with p h2 h3 h4
    change E v p = _
    rw [h2]
    by_cases h : p.1 ≤ a + 1
    · have hp : p ∈ box (a + 1) Real.pi := ⟨⟨h4.1, h⟩, h4.2.1, h4.2.2.le⟩
      rw [indicator_of_mem hp, h3 hp]
    · rw [indicator_of_notMem fun h' => h h'.1.2, cutoff_zero (not_le.1 h).le, deriv_cutoff_zero (not_le.1 h)]
      ring

/-- Products `A'(s) B'(t)` go to pairs of test functions. -/
theorem graph_op_product {lam c a δ : ℝ} (hδ : 0 < δ) {A B : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hA0 : ∀ x ≤ δ, A x = 0) (hB0 : ∀ x ≤ δ, B x = 0) {q : H × H} {u : ℝ × ℝ → ℝ}
    (hu : u =ᵐ[volume.restrict (box (a + 1) Real.pi)] fun p => deriv A p.1 * deriv B p.2)
    (h1 : q.1 =ᵐ[volume.restrict strip] fun p => cutoff a p.1 * dprim u p)
    (h2 : q.2 =ᵐ[volume.restrict strip] fun p => 2 * (cutoff a p.1 * u p + deriv (cutoff a) p.1 * sprim u p) +
        potential 0 (1 / 2) lam c p * (cutoff a p.1 * dprim u p)) : q ∈ stripGraph 0 (1 / 2) lam c False := by
  have hint : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ x ≤ δ, f x = 0) → ∀ s, 0 ≤ s → ∫ x in Ioc 0 s, deriv f x = f s := fun {f} hf h0 s hs => by
    rw [← intervalIntegral.integral_of_le hs, intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by simp) x)
      ((hf.continuous_deriv (by simp)).intervalIntegrable _ _), h0 0 hδ.le, sub_zero]
  have hd : ∀ p ∈ box (a + 1) Real.pi, dprim u p = A p.1 * B p.2 := fun p hp => by
    rw [dprim_congr hu hp.1.2 hp.2.2, dprim, restrict_box_eq, integral_prod_mul (deriv A) (deriv B), hint hA hA0 _ hp.1.1.le,
      hint hB hB0 _ hp.2.1.le]
  have hsp : sprim u =ᵐ[volume.restrict (box (a + 1) Real.pi)] fun p => A p.1 * deriv B p.2 := by
    filter_upwards [sprim_congr hu, ae_restrict_mem (measurableSet_box _ _)] with p h3 hp
    rw [h3, ← hint hA hA0 _ hp.1.1.le]
    exact integral_mul_const (deriv B p.2) (deriv A)
  have hχ := contDiff_cutoff a (n := ⊤)
  have hbox : ∀ {P : ℝ × ℝ → Prop}, (∀ᵐ p ∂volume.restrict (box (a + 1) Real.pi), P p) →
      ∀ᵐ p ∂volume.restrict strip, p.1 ≤ a + 1 → P p := fun {P} hP => by
    filter_upwards [ae_restrict_of_ae ((ae_restrict_iff' (measurableSet_box _ _)).1 hP), ae_restrict_mem measurableSet_strip] with p h3 h4 h5
    exact h3 ⟨⟨h4.1, h5⟩, h4.2.1, h4.2.2.le⟩
  refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨fun p => cutoff a p.1 * A p.1 * B p.2, ⟨?_, ⟨a + 1, fun p _ hp => ?_⟩,
    ⟨δ, hδ, fun p _ hp => ?_⟩, fun t _ => ?_, fun s _ => ?_, fun h => h.elim⟩, ?_, ?_⟩)
  · exact ((hχ.comp contDiff_fst).mul (hA.comp contDiff_fst)).mul (hB.comp contDiff_snd)
  · simp only; rw [cutoff_zero hp]; ring
  · have h3 : ∀ q : ℝ, dist p (0, q) < δ → p.1 ≤ δ := fun q hq => by
      have : |p.1 - 0| ≤ dist p (0, q) := by rw [Prod.dist_eq, Real.dist_eq]; exact le_max_left _ _
      have := (abs_lt.1 (this.trans_lt hq)).2
      linarith
    simp only; rw [hA0 p.1 (hp.elim (h3 _) (h3 _))]; ring
  · simp only; rw [hA0 0 hδ.le]; ring
  · simp only; rw [hB0 0 hδ.le]; ring
  · filter_upwards [h1, hbox (ae_restrict_mem (measurableSet_box _ _))] with p h3 h4
    rw [h3]
    by_cases h : p.1 ≤ a + 1
    · rw [hd p (h4 h)]; ring
    · rw [cutoff_zero (not_le.1 h).le]; ring
  · filter_upwards [h2, hbox (ae_restrict_mem (measurableSet_box _ _)), hbox hu, hbox hsp] with p h3 h4 h5 h6
    have e1 : ∀ s, deriv (fun t => cutoff a s * A s * B t) p.2 = cutoff a s * A s * deriv B p.2 := fun s =>
      deriv_const_mul _ (hB.differentiable (by simp) _)
    have e2 : deriv (fun s => cutoff a s * A s * deriv B p.2) p.1 =
        (deriv (cutoff a) p.1 * A p.1 + cutoff a p.1 * deriv A p.1) * deriv B p.2 :=
      (((hχ.differentiable (by simp) _).hasDerivAt.mul (hA.differentiable (by simp) _).hasDerivAt).mul_const _).deriv
    rw [h3, stripL]
    simp only [e1, e2]
    by_cases h : p.1 ≤ a + 1
    · rw [hd p (h4 h), h5 h, h6 h]; ring
    · rw [cutoff_zero (not_le.1 h).le, deriv_cutoff_zero (not_le.1 h)]; ring

end HalfStrip.Corner
