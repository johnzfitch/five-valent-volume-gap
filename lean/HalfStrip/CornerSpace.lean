/-
The corner with two zero traces, part 8: the space of the functions `h` on the quadrant with `∫ w(s t) s t h² < ∞`, the operator
`h ↦ W₀ I h` on it, and the density of the products of the functions `bump`.
-/
import HalfStrip.CornerSingle
import HalfStrip.LocalDense

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- The density `w(s t) s t`. -/
noncomputable def den (w : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := w (p.1 * p.2) * (p.1 * p.2)

/-- The weights with the integrability that makes the elements of the space integrable on boxes. -/
structure Wt2 (γ : ℝ) (w : ℝ → ℝ) : Prop extends Wt γ w where
  pos' : ∀ p, 0 < p → 0 < w p
  int1 : ∀ S T, IntegrableOn (den w) (box S T)
  int2 : ∀ S T, IntegrableOn (fun p => (den w p)⁻¹) (box S T)

/-- The measure `w(s t) s t ds dt` on the quadrant. -/
noncomputable def nu (w : ℝ → ℝ) : Measure (ℝ × ℝ) := (volume.restrict quad).withDensity fun p => ENNReal.ofReal (den w p)

theorem integrableOn_rpow_mul {a : ℝ} (ha : -1 < a) (S T : ℝ) : IntegrableOn (fun p : ℝ × ℝ => (p.1 * p.2) ^ a) (box S T) := by
  have h1 : ∀ R : ℝ, IntegrableOn (fun x : ℝ => x ^ a) (Ioc 0 R) := fun R => by
    rcases le_total 0 R with h | h
    · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le h).1 (intervalIntegral.intervalIntegrable_rpow' ha)
    · rw [Ioc_eq_empty_of_le h]; exact integrableOn_empty
  have h2 : Integrable (fun p : ℝ × ℝ => p.1 ^ a * p.2 ^ a) (volume.restrict (box S T)) := by
    rw [restrict_box_eq]; exact (h1 S).mul_prod (h1 T)
  refine h2.congr ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp => ?_)
  exact (Real.mul_rpow hp.1.1.le hp.2.1.le).symm

theorem wt_isWt2 {ε γ₁ γ₂ : ℝ} (hε : 0 ≤ ε) (h1 : 0 < γ₁) (h2 : γ₁ ≤ γ₂) (h3 : γ₂ < 1 / 2) : Wt2 γ₁ (wt ε γ₁ γ₂) := by
  have hw := wt_isWt hε h1 h2
  have hm := hw.meas
  have hp : ∀ p, 0 < p → 0 < wt ε γ₁ γ₂ p := fun p hp => by unfold wt; positivity
  refine ⟨hw, hp, fun S T => ?_, fun S T => ?_⟩
  · refine (integrableOn_rpow_mul (a := 1 - 2 * γ₂) (by linarith) S T).mono' (by unfold den; fun_prop)
      ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp' => ?_)
    have h12 : 0 < p.1 * p.2 := mul_pos hp'.1.1 hp'.2.1
    rw [Real.norm_eq_abs, den, abs_of_pos (mul_pos (hp _ h12) h12), Real.rpow_sub h12, Real.rpow_one, mul_comm, div_eq_mul_inv]
    gcongr
    rw [wt]
    exact inv_anti₀ (by positivity) (le_add_of_nonneg_right (by positivity))
  · refine ((integrableOn_rpow_mul (a := 2 * γ₂ - 1) (by linarith) S T).add
      ((integrableOn_rpow_mul (a := 2 * γ₁ - 1) (by linarith) S T).const_mul ε)).congr
      ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp' => ?_)
    have h12 : 0 < p.1 * p.2 := mul_pos hp'.1.1 hp'.2.1
    simp only [Pi.add_apply, den, wt]
    rw [mul_inv, inv_inv, Real.rpow_sub_one h12.ne', Real.rpow_sub_one h12.ne']; ring

namespace Wt2

variable {γ : ℝ} {w : ℝ → ℝ} (hw : Wt2 γ w)
include hw

theorem meas_den : Measurable (den w) := by have := hw.meas; unfold den; fun_prop

theorem den_pos {p : ℝ × ℝ} (hp : p ∈ quad) : 0 < den w p := mul_pos (hw.pos' _ (mul_pos hp.1 hp.2)) (mul_pos hp.1 hp.2)

theorem ae_iff {P : ℝ × ℝ → Prop} : (∀ᵐ p ∂nu w, P p) ↔ ∀ᵐ p ∂volume.restrict quad, P p := by
  rw [nu, ae_withDensity_iff hw.meas_den.ennreal_ofReal]
  refine ⟨fun h => ?_, fun h => h.mono fun p hp _ => hp⟩
  filter_upwards [h, ae_restrict_mem measurableSet_quad] with p h1 h2
  exact h1 (by simpa using hw.den_pos h2)

theorem ac : volume.restrict quad ≪ nu w := fun s hs => by
  have : ∀ᵐ p ∂nu w, p ∉ s := measure_eq_zero_iff_ae_notMem.1 hs
  exact measure_eq_zero_iff_ae_notMem.2 (hw.ae_iff.1 this)

omit hw in
theorem ac' : nu w ≪ volume.restrict quad := withDensity_absolutelyContinuous _ _

theorem aesm {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (nu w)) : AEStronglyMeasurable f (volume.restrict quad) := hf.mono_ac hw.ac

theorem aesm' {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict quad)) : AEStronglyMeasurable f (nu w) :=
  have _ := hw
  hf.mono_ac ac'

theorem lintegral {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict quad)) :
    ∫⁻ p, ENNReal.ofReal (f p ^ 2) ∂nu w = ∫⁻ p in quad, ENNReal.ofReal (den w p * f p ^ 2) := by
  have := hf.aemeasurable
  rw [nu, lintegral_withDensity_eq_lintegral_mul₀ hw.meas_den.ennreal_ofReal.aemeasurable (by fun_prop)]
  refine setLIntegral_congr_fun measurableSet_quad fun p hp => ?_
  simp only [Pi.mul_apply]
  rw [ENNReal.ofReal_mul (hw.den_pos hp).le]

theorem memLp_iff {f : ℝ × ℝ → ℝ} (hf : AEStronglyMeasurable f (volume.restrict quad)) :
    MemLp f 2 (nu w) ↔ ∫⁻ p in quad, ENNReal.ofReal (den w p * f p ^ 2) < ⊤ := by
  rw [← hw.lintegral hf, ← eLpNorm_two_sq (hw.aesm' hf), MemLp]
  constructor
  · rintro h; exact ENNReal.pow_lt_top h
  · intro h; exact (ENNReal.pow_lt_top_iff (n := 2)).1 h |>.resolve_right (by norm_num)

/-- The elements of the space are integrable on boxes. -/
theorem integrableOn {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (nu w)) (S T : ℝ) : IntegrableOn f (box S T) := by
  have hm := aesm_box (hw.aesm hf.aestronglyMeasurable) S T
  have hfin := (hw.memLp_iff (hw.aesm hf.aestronglyMeasurable)).1 hf
  have h1 : IntegrableOn (fun p => den w p * f p ^ 2) (box S T) := by
    refine ⟨hw.meas_den.aestronglyMeasurable.mul (hm.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp =>
      mul_nonneg (hw.den_pos (box_subset_quad S T hp)).le (sq_nonneg _))]
    exact (lintegral_mono_set (box_subset_quad S T)).trans_lt hfin
  refine (h1.add (hw.int2 S T)).mono' hm ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp => ?_)
  have hd := hw.den_pos (box_subset_quad S T hp)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  rw [← sq_abs (f p), ← sub_nonneg]
  have : den w p * |f p| ^ 2 + (den w p)⁻¹ - |f p| = (den w p)⁻¹ * ((den w p * |f p| - 1 / 2) ^ 2 + 3 / 4) := by field_simp; ring
  rw [this]; positivity

end Wt2

/-- An integrable function on boxes that is orthogonal to the products of the `bump`s is zero. -/
theorem ae_eq_zero_of_bumps {u : ℝ × ℝ → ℝ} (hu : ∀ S T, IntegrableOn u (box S T))
    (h : ∀ (k : ℕ) (s t : ℝ), ∫ p in quad, bump k s p.1 * bump k t p.2 * u p = 0) : ∀ᵐ p ∂volume.restrict quad, u p = 0 := by
  have key : ∀ S T, 0 ≤ S → 0 ≤ T → u =ᵐ[volume.restrict (box S T)] 0 := fun S T hS hT => by
    refine ae_eq_zero_of_dprim hS hT (hu S T) fun s hs t ht => ?_
    have hz : ∀ (k : ℕ) (r x : ℝ), 0 < x → x ∉ Ioc 0 r → bump k r x = 0 := fun k r x hx hr => by
      have : r < x := not_le.1 fun h => hr ⟨hx, h⟩
      rw [bump, Real.smoothTransition.zero_of_nonpos (x := (k + 1) * (r - x) - 1) (by
        have : (0 : ℝ) < k + 1 := by positivity
        nlinarith), mul_zero]
    have h0 : ∀ k : ℕ, ∫ p in box S T, bump k s p.1 * bump k t p.2 * u p = 0 := fun k => by
      rw [← h k s t]
      refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_quad (box_subset_quad S T) fun p hp => ?_).symm
      by_cases h1 : p.1 ∈ Ioc 0 s
      · have h2 : p.2 ∉ Ioc 0 t := fun h2 => hp.2 (box_mono hs.2 ht.2 ⟨h1, h2⟩)
        rw [hz k t _ hp.1.2 h2]; ring
      · rw [hz k s _ hp.1.1 h1]; ring
    have h1 : Tendsto (fun k : ℕ => ∫ p in box S T, bump k s p.1 * bump k t p.2 * u p) atTop
        (𝓝 (∫ p in box S T, (Ioo 0 s).indicator (fun _ => 1) p.1 * (Ioo 0 t).indicator (fun _ => 1) p.2 * u p)) := by
      refine tendsto_integral_of_dominated_convergence (fun p => |u p|) (fun k => ?_) (hu S T).abs (fun k => .of_forall fun p => ?_)
        (.of_forall fun p => ((tendsto_bump s p.1).mul (tendsto_bump t p.2)).mul_const _)
      · exact (((contDiff_bump k s).continuous.comp continuous_fst).mul
          ((contDiff_bump k t).continuous.comp continuous_snd)).aestronglyMeasurable.mul (hu S T).aestronglyMeasurable
      · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_left (abs_nonneg _) (abs_bump_le _ _ _)).trans (abs_bump_le _ _ _))
    simp_rw [h0] at h1
    rw [dprim_eq_indicator u hs.2 ht.2, ← tendsto_nhds_unique h1 tendsto_const_nhds]
    refine integral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [ae_fst_ne s, ae_snd_ne t] with p h2 h3
    have e1 : p.1 ∈ Ioo 0 s ↔ p.1 ∈ Ioc 0 s := ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 h2⟩⟩
    have e2 : p.2 ∈ Ioo 0 t ↔ p.2 ∈ Ioc 0 t := ⟨fun h => ⟨h.1, h.2.le⟩, fun h => ⟨h.1, lt_of_le_of_ne h.2 h3⟩⟩
    have e3 : p ∈ box s t ↔ p.1 ∈ Ioc 0 s ∧ p.2 ∈ Ioc 0 t := Iff.rfl
    classical
    simp only [indicator_apply, e1, e2, e3]
    by_cases a1 : p.1 ∈ Ioc 0 s <;> by_cases a2 : p.2 ∈ Ioc 0 t <;> simp [a1, a2]
  rw [quad_eq, ae_restrict_iUnion_iff]
  exact fun n => key n n n.cast_nonneg n.cast_nonneg

namespace Wt2

variable {γ : ℝ} {w : ℝ → ℝ} (hw : Wt2 γ w)
include hw

theorem memLp_bump (k : ℕ) (s t : ℝ) : MemLp (fun p : ℝ × ℝ => bump k s p.1 * bump k t p.2) 2 (nu w) := by
  have hm : Continuous fun p : ℝ × ℝ => bump k s p.1 * bump k t p.2 :=
    ((contDiff_bump k s).continuous.comp continuous_fst).mul ((contDiff_bump k t).continuous.comp continuous_snd)
  rw [hw.memLp_iff hm.aestronglyMeasurable]
  have h1 : ∀ p ∈ quad, ENNReal.ofReal (den w p * (bump k s p.1 * bump k t p.2) ^ 2) ≤
      (box s t).indicator (fun p => ENNReal.ofReal (den w p)) p := fun p hp => by
    by_cases h : p ∈ box s t
    · rw [indicator_of_mem h]
      refine ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (hw.den_pos hp).le ?_)
      rw [← sq_abs, abs_mul]
      exact pow_le_one₀ (by positivity) ((mul_le_of_le_one_left (abs_nonneg _) (abs_bump_le _ _ _)).trans (abs_bump_le _ _ _))
    · rw [indicator_of_notMem h]
      have hz : ∀ (r x : ℝ), 0 < x → x ∉ Ioc 0 r → bump k r x = 0 := fun r x hx hr => by
        have : r < x := not_le.1 fun h => hr ⟨hx, h⟩
        rw [bump, Real.smoothTransition.zero_of_nonpos (x := (k + 1) * (r - x) - 1) (by
          have : (0 : ℝ) < k + 1 := by positivity
          nlinarith), mul_zero]
      by_cases h1 : p.1 ∈ Ioc 0 s
      · rw [hz t _ hp.2 fun h2 => h ⟨h1, h2⟩]; simp
      · rw [hz s _ hp.1 h1]; simp
  refine (setLIntegral_mono' measurableSet_quad h1).trans_lt ((lintegral_mono' Measure.restrict_le_self le_rfl).trans_lt ?_)
  rw [lintegral_indicator (measurableSet_box _ _)]
  exact (hw.int1 s t).lintegral_lt_top

/-- The products of the `bump`s span a dense subspace. -/
theorem top_of_bumps {K : Submodule ℝ (Lp ℝ 2 (nu w))} (hcl : IsClosed (K : Set (Lp ℝ 2 (nu w))))
    (h : ∀ (k : ℕ) (s t : ℝ), (hw.memLp_bump k s t).toLp _ ∈ K) : K = ⊤ := by
  have : CompleteSpace K := hcl.completeSpace_coe
  refine (Submodule.orthogonal_eq_bot_iff).1 ((Submodule.eq_bot_iff _).2 fun v hv => ?_)
  refine (Lp.eq_zero_iff_ae_eq_zero).2 (hw.ae_iff.2 ?_)
  have hd := hw.meas_den
  have hvd : ∀ S T, IntegrableOn (fun p => den w p * v p) (box S T) := fun S T => by
    have hm := aesm_box (hw.aesm (Lp.aestronglyMeasurable v)) S T
    have h1 := (hw.memLp_iff (hw.aesm (Lp.aestronglyMeasurable v))).1 (Lp.memLp v)
    have h2 : IntegrableOn (fun p => den w p * v p ^ 2) (box S T) := by
      refine ⟨hd.aestronglyMeasurable.mul (hm.pow 2), ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp =>
        mul_nonneg (hw.den_pos (box_subset_quad S T hp)).le (sq_nonneg _))]
      exact (lintegral_mono_set (box_subset_quad S T)).trans_lt h1
    refine (h2.add (hw.int1 S T)).mono' (hd.aestronglyMeasurable.mul hm) ((ae_restrict_mem (measurableSet_box S T)).mono fun p hp => ?_)
    have h3 := hw.den_pos (box_subset_quad S T hp)
    simp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos h3, ← sq_abs (v p)]
    nlinarith [sq_nonneg (|v p| - 1 / 2)]
  refine (ae_eq_zero_of_bumps hvd fun k s t => ?_).mp ((ae_restrict_mem measurableSet_quad).mono fun p hp h0 =>
    (mul_eq_zero.1 h0).resolve_left (hw.den_pos hp).ne')
  have h0 := (Submodule.mem_orthogonal _ _).1 hv _ (h k s t)
  rw [L2.inner_def] at h0
  have e : ∫ p, bump k s p.1 * bump k t p.2 * v p ∂nu w = 0 := by
    rw [← h0]
    refine integral_congr_ae ((hw.memLp_bump k s t).coeFn_toLp.mono fun p hp => ?_)
    simp only [hp, RCLike.inner_apply, conj_trivial]; ring
  have e1 : ∫ p, bump k s p.1 * bump k t p.2 * v p ∂nu w =
      ∫ p in quad, (ENNReal.ofReal (den w p)).toReal • (bump k s p.1 * bump k t p.2 * v p) :=
    integral_withDensity_eq_integral_toReal_smul hd.ennreal_ofReal (.of_forall fun p => ENNReal.ofReal_lt_top) _
  rw [← e, e1]
  refine setIntegral_congr_fun measurableSet_quad fun p hp => ?_
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (hw.den_pos hp).le]; ring

/-- The operator `h ↦ W₀ I h`. -/
theorem exists_op : ∃ A : Lp ℝ 2 (nu w) →L[ℝ] Lp ℝ 2 (nu w), ∀ u : Lp ℝ 2 (nu w), A u =ᵐ[nu w] fun p => cw p * dprim u p := by
  have hγ := hw.pos
  have mdp : ∀ h : ℝ × ℝ → ℝ, MemLp h 2 (nu w) → AEStronglyMeasurable (dprim h) (volume.restrict quad) := fun h hh =>
    aesm_quad fun S T => aestronglyMeasurable_dprim (hw.integrableOn hh S T)
  have hmem : ∀ᵐ p ∂nu w, p ∈ quad := hw.ae_iff.2 (ae_restrict_mem measurableSet_quad)
  obtain ⟨A, h1, -⟩ := exists_clm (μ := nu w) (ν := nu w) (fun h p => cw p * dprim h p) (C := 1 / γ ^ 2) (by positivity)
    (fun h hh => hw.aesm' (measurable_cw.aestronglyMeasurable.mul (mdp h hh)))
    (fun h h' hh hh' => .of_forall fun p => by
      simp only; rw [dprim_add (hw.integrableOn hh p.1 p.2) (hw.integrableOn hh' p.1 p.2) le_rfl le_rfl, mul_add])
    (fun a h hh => .of_forall fun p => by simp only; rw [dprim_const_mul]; ring)
    (fun h h' hh => .of_forall fun p => by
      simp only; rw [dprim_congr (S := p.1) (T := p.2) (ae_box (hw.ae_iff.1 hh) _ _) le_rfl le_rfl])
    (fun h hh => by
      have m1 := hw.aesm hh.aestronglyMeasurable
      rw [hw.lintegral (f := fun p => cw p * dprim h p) (measurable_cw.aestronglyMeasurable.mul (mdp h hh)), hw.lintegral m1]
      have e : (1 / γ ^ 2) ^ 2 = 1 / γ ^ 4 := by ring
      rw [e]
      refine (setLIntegral_mono' measurableSet_quad fun p hp => ENNReal.ofReal_le_ofReal ?_).trans (lintegral_dprim_wt hw.toWt m1)
      have h1 : (0 : ℝ) < p.1 := hp.1
      have h2 : (0 : ℝ) < p.2 := hp.2
      have h3 := hw.nonneg _ (mul_pos h1 h2)
      have h4 : (p.1 * p.2 * cw p) ^ 2 ≤ 1 := by
        have : p.1 * p.2 * cw p = (p.1 * p.2) ^ 2 / (p.1 ^ 2 + p.2 ^ 2) ^ 2 := by rw [cw]; ring
        rw [this]
        refine pow_le_one₀ (by positivity) ((div_le_one (by positivity)).2 (pow_le_pow_left₀ (by positivity) ?_ 2))
        nlinarith [sq_nonneg (p.1 - p.2)]
      have e2 : den w p * (cw p * dprim h p) ^ 2 = w (p.1 * p.2) / (p.1 * p.2) * dprim h p ^ 2 * (p.1 * p.2 * cw p) ^ 2 := by
        rw [den]; field_simp
      rw [e2]
      exact mul_le_of_le_one_right (by positivity) h4)
  exact ⟨A, h1⟩

end Wt2

end HalfStrip.Corner
