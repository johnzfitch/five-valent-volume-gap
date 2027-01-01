/-
Bounded continuous multipliers on `L²` of the strip, and analytic functions with values in the algebra of the multipliers.
-/
import HalfStrip.Defs
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Analytic.Constructions

namespace Separation.Alg

open Set Filter Topology HalfStrip MeasureTheory BoundedContinuousFunction

/-- The algebra of the bounded continuous functions on the plane. -/
abbrev A : Type := (ℝ × ℝ) →ᵇ ℝ

lemma mem (f : A) (x : H) : MemLp (fun p => f p * x p) 2 (volume.restrict strip) :=
  (Lp.memLp x).of_le_mul (c := ‖f‖) (f.continuous.aestronglyMeasurable.mul (Lp.aestronglyMeasurable x)) (Eventually.of_forall fun p => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm p) (norm_nonneg _))

/-- Multiplication as a bilinear map. -/
noncomputable def mulL : A →ₗ[ℝ] H →ₗ[ℝ] H := LinearMap.mk₂ ℝ (fun f x => (mem f x).toLp)
  (fun f g x => by
    ext1
    filter_upwards [(mem (f + g) x).coeFn_toLp, (mem f x).coeFn_toLp, (mem g x).coeFn_toLp, Lp.coeFn_add (mem f x).toLp (mem g x).toLp] with p h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3, BoundedContinuousFunction.add_apply, add_mul])
  (fun c f x => by
    ext1
    filter_upwards [(mem (c • f) x).coeFn_toLp, (mem f x).coeFn_toLp, Lp.coeFn_smul c (mem f x).toLp] with p h1 h2 h3
    rw [h1, h3, Pi.smul_apply, h2, BoundedContinuousFunction.smul_apply, smul_eq_mul, smul_eq_mul, mul_assoc])
  (fun f x y => by
    ext1
    filter_upwards [(mem f (x + y)).coeFn_toLp, (mem f x).coeFn_toLp, (mem f y).coeFn_toLp, Lp.coeFn_add (mem f x).toLp (mem f y).toLp, Lp.coeFn_add x y] with p h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add])
  (fun c f x => by
    ext1
    filter_upwards [(mem f (c • x)).coeFn_toLp, (mem f x).coeFn_toLp, Lp.coeFn_smul c (mem f x).toLp, Lp.coeFn_smul c x] with p h1 h2 h3 h4
    rw [h1, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring)

lemma mulL_ae (f : A) (x : H) : mulL f x =ᵐ[volume.restrict strip] fun p => f p * x p := (mem f x).coeFn_toLp

/-- **Multiplication** as a bounded linear map into the bounded operators. -/
noncomputable def M : A →L[ℝ] H →L[ℝ] H := mulL.mkContinuous₂ 1 fun f x => by
  rw [one_mul]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [mulL_ae f x] with p hp
  rw [hp, norm_mul]; exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm p) (norm_nonneg _)

lemma M_ae (f : A) (x : H) : M f x =ᵐ[volume.restrict strip] fun p => f p * x p := mulL_ae f x

lemma M_norm : ‖M‖ ≤ 1 := LinearMap.mkContinuous₂_norm_le _ zero_le_one _

lemma M_symm (f : A) (x y : H) : inner ℝ (M f x) y = inner ℝ x (M f y) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M_ae f x, M_ae f y] with p h1 h2
  rw [h1, h2]; simp only [RCLike.inner_apply, conj_trivial]; ring

lemma M_inner (f : A) (x y : H) : inner ℝ (M f x) y = ∫ p in strip, f p * (x p * y p) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [M_ae f x] with p h1
  rw [h1]; simp only [RCLike.inner_apply, conj_trivial]; ring

lemma M_one : M 1 = ContinuousLinearMap.id ℝ H := by
  ext1 x; ext1
  filter_upwards [M_ae 1 x] with p h1
  rw [h1]; simp

lemma M_mul (f g : A) (x : H) : M f (M g x) = M (f * g) x := by
  ext1
  filter_upwards [M_ae f (M g x), M_ae g x, M_ae (f * g) x] with p h1 h2 h3
  rw [h1, h2, h3, BoundedContinuousFunction.mul_apply]; ring

/-- The value at a point, a homomorphism. -/
noncomputable def ev (p : ℝ × ℝ) : A →+* ℝ where
  toFun f := f p
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma ev_cont (p : ℝ × ℝ) : Continuous (ev p) := (BoundedContinuousFunction.evalCLM ℝ p).continuous

lemma exp_apply (f : A) (p : ℝ × ℝ) : (NormedSpace.exp f : A) p = Real.exp (f p) := by
  rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.map_exp (ev p) (ev_cont p) f

/-- A function with a positive lower bound is a unit. -/
lemma unit_of_low {f : A} {κ : ℝ} (h0 : 0 < κ) (h : ∀ p, κ ≤ f p) : IsUnit f := by
  let g : A := BoundedContinuousFunction.ofNormedAddCommGroup (fun p => (f p)⁻¹) (f.continuous.inv₀ fun p => (h0.trans_le (h p)).ne') κ⁻¹ fun p => by
    rw [norm_inv, Real.norm_of_nonneg (h0.le.trans (h p))]; exact inv_anti₀ h0 (h p)
  refine IsUnit.of_mul_eq_one g ?_
  ext p
  exact mul_inv_cancel₀ (h0.trans_le (h p)).ne'

lemma inv_apply {f : A} (h : IsUnit f) (p : ℝ × ℝ) : (Ring.inverse f) p = (f p)⁻¹ := by
  have h1 := congrArg (fun g : A => g p) (Ring.mul_inverse_cancel f h)
  simp only [BoundedContinuousFunction.mul_apply, BoundedContinuousFunction.coe_one, Pi.one_apply] at h1
  exact eq_inv_of_mul_eq_one_right h1

variable {F : ℝ → A} {t : ℝ}

lemma an_exp (h : AnalyticAt ℝ F t) : AnalyticAt ℝ (fun η => NormedSpace.exp (F η)) t :=
  AnalyticAt.comp (g := fun f : A => NormedSpace.exp f) (NormedSpace.exp_analytic (𝕂 := ℝ) (F t)) h

lemma an_inv (h : AnalyticAt ℝ F t) (hu : IsUnit (F t)) : AnalyticAt ℝ (fun η => Ring.inverse (F η)) t := by
  obtain ⟨u, hu⟩ := hu
  exact AnalyticAt.comp (g := fun f : A => Ring.inverse f) (by rw [← hu]; exact analyticAt_inverse u) h

lemma unit_ev (h : AnalyticAt ℝ F t) (hu : IsUnit (F t)) : ∀ᶠ η in 𝓝 t, IsUnit (F η) := h.continuousAt.eventually (Units.isOpen.mem_nhds hu)

lemma an_lin (f : A) : AnalyticAt ℝ (fun η : ℝ => η • f) t := analyticAt_id.smul analyticAt_const

lemma an_M (h : AnalyticAt ℝ F t) : AnalyticAt ℝ (fun η => M (F η)) t := (M.analyticAt _).comp h

lemma deriv_M (h : AnalyticAt ℝ F t) : ‖deriv (fun η => M (F η)) t‖ ≤ ‖deriv F t‖ := by
  have h1 : HasDerivAt (fun η => M (F η)) (M (deriv F t)) t := M.hasFDerivAt.comp_hasDerivAt t h.differentiableAt.hasDerivAt
  rw [h1.deriv]
  exact (M.le_of_opNorm_le M_norm _).trans_eq (one_mul _)

end Separation.Alg
