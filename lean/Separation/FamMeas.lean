/-
The displacement as a bounded map with a bounded inverse of `L²` of the strip.
-/
import Separation.FamShift

namespace Separation.Shift

open Set Filter Topology HalfStrip MeasureTheory

/-- The density of the displacement. -/
noncomputable def dens (η : ℝ) (p : ℝ × ℝ) : ENNReal := ENNReal.ofReal (1 + η * deriv chi p.1)

lemma dens_meas (η : ℝ) : Measurable (dens η) :=
  ENNReal.measurable_ofReal.comp ((continuous_const.add (continuous_const.mul (chi'_cont.comp continuous_fst))).measurable)

/-- The weighted measure. -/
noncomputable def wm (η : ℝ) : Measure (ℝ × ℝ) := (volume.restrict strip).withDensity (dens η)

lemma strip_prod : (volume.restrict strip : Measure (ℝ × ℝ)) = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 Real.pi)) := by
  rw [Measure.prod_restrict]; rfl

variable {η : ℝ} (hη : Small η)

/-- The displacement of the plane. -/
noncomputable def pl : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (hom hη).prodCongr (Homeomorph.refl ℝ)

lemma pl_apply (p : ℝ × ℝ) : pl hη p = (ph η p.1, p.2) := rfl
lemma pl_symm (p : ℝ × ℝ) : (pl hη).symm p = ((hom hη).symm p.1, p.2) := rfl

include hη in
lemma image_Ioi : ph η '' Ioi 0 = Ioi 0 := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    have := ph_mono hη hx
    rwa [ph_low (by norm_num)] at this
  · intro hy
    obtain ⟨x, rfl⟩ := ph_surj η y
    refine ⟨x, ?_, rfl⟩
    by_contra hn
    have := (ph_mono hη).monotone (not_lt.1 hn)
    rw [show ph η 0 = 0 from ph_low (by norm_num)] at this
    exact absurd (mem_Ioi.1 hy) (not_lt.2 this)

lemma mp_line : MeasurePreserving (hom hη) ((volume.restrict (Ioi (0 : ℝ))).withDensity fun s => ENNReal.ofReal (1 + η * deriv chi s)) (volume.restrict (Ioi 0)) := by
  refine ⟨(hom hη).continuous.measurable, ?_⟩
  refine Measure.ext_of_lintegral _ fun g hg => ?_
  have m1 : Measurable fun s => ENNReal.ofReal (1 + η * deriv chi s) := ENNReal.measurable_ofReal.comp (by have := chi'_cont; fun_prop)
  have e1 := lintegral_withDensity_eq_lintegral_mul (volume.restrict (Ioi (0 : ℝ))) m1 (hg.comp (hom hη).continuous.measurable)
  rw [lintegral_map hg (hom hη).continuous.measurable]
  refine e1.trans ?_
  conv_rhs => rw [← image_Ioi hη]
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi (fun s _ => (ph_deriv η s).hasDerivWithinAt) (ph_mono hη).injective.injOn]
  refine lintegral_congr fun s => ?_
  rw [abs_of_nonneg (by linarith [(ph'_mem hη s).1])]; rfl

lemma mp_pl : MeasurePreserving (pl hη) (wm η) (volume.restrict strip) := by
  have m1 : Measurable fun s => ENNReal.ofReal (1 + η * deriv chi s) := ENNReal.measurable_ofReal.comp (by have := chi'_cont; fun_prop)
  have h := (mp_line hη).prod (MeasurePreserving.id (volume.restrict (Ioo 0 Real.pi)))
  rw [prod_withDensity_left m1, ← strip_prod] at h
  exact h

lemma mp_symm : MeasurePreserving (pl hη).symm (volume.restrict strip) (wm η) :=
  MeasurePreserving.symm (pl hη).toMeasurableEquiv (mp_pl hη)

include hη in
lemma le_wm : (volume.restrict strip : Measure (ℝ × ℝ)) ≤ (2 : ENNReal) • wm η := by
  have h1 : (2 : ENNReal) • wm η = (volume.restrict strip).withDensity (fun p => 2 * dens η p) := by
    rw [wm, ← withDensity_smul _ (dens_meas η)]; rfl
  rw [h1]
  conv_lhs => rw [← withDensity_one (μ := (volume.restrict strip : Measure (ℝ × ℝ)))]
  refine withDensity_mono (Eventually.of_forall fun p => ?_)
  show (1 : ENNReal) ≤ 2 * ENNReal.ofReal _
  rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_le_ofReal]
  linarith [(ph'_mem hη p.1).1]

include hη in
lemma wm_le : wm η ≤ (2 : ENNReal) • (volume.restrict strip : Measure (ℝ × ℝ)) := by
  rw [← withDensity_const]
  refine withDensity_mono (Eventually.of_forall fun p => ?_)
  show ENNReal.ofReal _ ≤ 2
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (ph'_mem hη p.1).2

include hη in
lemma ac1 : (volume.restrict strip : Measure (ℝ × ℝ)) ≪ wm η := Measure.absolutelyContinuous_of_le_smul (le_wm hη)
include hη in
lemma ac2 : wm η ≪ (volume.restrict strip : Measure (ℝ × ℝ)) := Measure.absolutelyContinuous_of_le_smul (wm_le hη)

lemma qmp : QuasiMeasurePreserving (pl hη) (volume.restrict strip) (volume.restrict strip) :=
  ⟨(pl hη).continuous.measurable, (Measure.AbsolutelyContinuous.map (ac1 hη) (pl hη).continuous.measurable).trans (mp_pl hη).map_eq.absolutelyContinuous⟩

lemma qmp' : QuasiMeasurePreserving (pl hη).symm (volume.restrict strip) (volume.restrict strip) :=
  ⟨(pl hη).symm.continuous.measurable, (mp_symm hη).map_eq.absolutelyContinuous.trans (ac2 hη)⟩

lemma mem1 (x : H) : MemLp (fun p => x (pl hη p)) 2 (volume.restrict strip) :=
  ((Lp.memLp x).comp_measurePreserving (mp_pl hη)).of_measure_le_smul (by norm_num) (le_wm hη)

lemma mem2 (x : H) : MemLp (fun p => x ((pl hη).symm p)) 2 (volume.restrict strip) :=
  ((Lp.memLp x).of_measure_le_smul (by norm_num) (wm_le hη)).comp_measurePreserving (mp_symm hη)

/-- The change of variables. -/
lemma change (g : ℝ × ℝ → ℝ) : ∫ p in strip, (1 + η * deriv chi p.1) * g (pl hη p) = ∫ p in strip, g p := by
  rw [← (mp_pl hη).integral_comp (pl hη).measurableEmbedding g, wm, integral_withDensity_eq_integral_toReal_smul (dens_meas η) (by simp [dens])]
  refine integral_congr_ae (Eventually.of_forall fun p => ?_)
  show _ = (dens η p).toReal • g (pl hη p)
  rw [dens, ENNReal.toReal_ofReal (by linarith [(ph'_mem hη p.1).1]), smul_eq_mul]

/-- The displacement of `L²` as a linear equivalence. -/
noncomputable def mvL : H ≃ₗ[ℝ] H where
  toFun x := (mem1 hη x).toLp
  invFun x := (mem2 hη x).toLp
  map_add' x y := by
    ext1
    filter_upwards [(mem1 hη (x + y)).coeFn_toLp, (mem1 hη x).coeFn_toLp, (mem1 hη y).coeFn_toLp, Lp.coeFn_add (mem1 hη x).toLp (mem1 hη y).toLp, (qmp hη).ae (Lp.coeFn_add x y)] with p h1 h2 h3 h4 h5
    rw [h1, h4, h5]; simp only [Pi.add_apply]; rw [h2, h3]
  map_smul' c x := by
    ext1
    filter_upwards [(mem1 hη (c • x)).coeFn_toLp, (mem1 hη x).coeFn_toLp, Lp.coeFn_smul c (mem1 hη x).toLp, (qmp hη).ae (Lp.coeFn_smul c x)] with p h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, h4]; simp only [Pi.smul_apply]; rw [h2]
  left_inv x := by
    ext1
    filter_upwards [(mem2 hη (mem1 hη x).toLp).coeFn_toLp, (qmp' hη).ae (mem1 hη x).coeFn_toLp] with p h1 h2
    rw [h1, h2, Homeomorph.apply_symm_apply]
  right_inv x := by
    ext1
    filter_upwards [(mem1 hη (mem2 hη x).toLp).coeFn_toLp, (qmp hη).ae (mem2 hη x).coeFn_toLp] with p h1 h2
    rw [h1, h2, Homeomorph.symm_apply_apply]

lemma mvL_ae (x : H) : mvL hη x =ᵐ[volume.restrict strip] fun p => x (ph η p.1, p.2) := (mem1 hη x).coeFn_toLp

/-- The inner product after the displacement. -/
lemma mvL_inner (x y : H) : inner ℝ x y = ∫ p in strip, (1 + η * deriv chi p.1) * (mvL hη x p * mvL hη y p) := by
  rw [L2.inner_def, ← change hη]
  refine integral_congr_ae ?_
  filter_upwards [mvL_ae hη x, mvL_ae hη y] with p h1 h2
  rw [h1, h2, pl_apply]; simp only [RCLike.inner_apply, conj_trivial]; ring

lemma mvL_norm (x : H) : ‖x‖ ^ 2 ≤ 2 * ‖mvL hη x‖ ^ 2 ∧ ‖mvL hη x‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 := by
  have h1 := mvL_inner hη x x
  have h2 : ‖mvL hη x‖ ^ 2 = ∫ p in strip, mvL hη x p * mvL hη x p := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp only [RCLike.inner_apply, conj_trivial]
  have i1 : Integrable (fun p => mvL hη x p * mvL hη x p) (volume.restrict strip) := (Lp.memLp (mvL hη x)).integrable_mul (Lp.memLp (mvL hη x))
  have i2 : Integrable (fun p => (1 + η * deriv chi p.1) * (mvL hη x p * mvL hη x p)) (volume.restrict strip) := by
    refine i1.bdd_mul (c := 2) (by have := chi'_cont; exact (by fun_prop : Continuous fun p : ℝ × ℝ => 1 + η * deriv chi p.1).aestronglyMeasurable) (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith [(ph'_mem hη p.1).1])]; exact (ph'_mem hη p.1).2
  rw [real_inner_self_eq_norm_sq] at h1
  rw [h1, h2, ← integral_const_mul, ← integral_const_mul]
  constructor
  · refine integral_mono i2 (i1.const_mul 2) fun p => ?_
    exact mul_le_mul_of_nonneg_right (ph'_mem hη p.1).2 (mul_self_nonneg _)
  · refine integral_mono i1 (i2.const_mul 2) fun p => ?_
    dsimp only
    nlinarith [mul_self_nonneg (mvL hη x p), (ph'_mem hη p.1).1]

/-- **The displacement of `L²`.** -/
noncomputable def mv : H ≃L[ℝ] H := (mvL hη).toContinuousLinearEquivOfBounds 2 2
  (fun x => abs_le_of_sq_le_sq' (by nlinarith [(mvL_norm hη x).2, sq_nonneg ‖x‖]) (by positivity) |>.2)
  (fun x => abs_le_of_sq_le_sq' (by have := (mvL_norm hη ((mvL hη).symm x)).1; rw [LinearEquiv.apply_symm_apply] at this; nlinarith [sq_nonneg ‖x‖]) (by positivity) |>.2)

lemma mv_ae (x : H) : mv hη x =ᵐ[volume.restrict strip] fun p => x (ph η p.1, p.2) := mvL_ae hη x

lemma mv_inner (x y : H) : inner ℝ x y = ∫ p in strip, (1 + η * deriv chi p.1) * (mv hη x p * mv hη y p) := mvL_inner hη x y

lemma mv_symm_ae (x : H) : (mv hη).symm x =ᵐ[volume.restrict strip] fun p => x ((hom hη).symm p.1, p.2) := (mem2 hη x).coeFn_toLp

end Separation.Shift
