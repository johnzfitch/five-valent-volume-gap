/-
A family of functions of `(y, t)` that is closed under both partial derivatives and locally bounded consists of smooth functions.
-/
import Mathlib

namespace ZeroWaves.Smooth

open Set Filter Topology Metric
open scoped ContDiff

variable {ι : Type*} {f : ι → ℝ → ℝ → ℝ} {dy dt : ι → ι} {V : Set ℝ}

theorem smooth (hV : IsOpen V) (hy : ∀ i, ∀ y ∈ V, ∀ t, HasDerivAt (fun y => f i y t) (f (dy i) y t) y) (ht : ∀ i, ∀ y ∈ V, ∀ t, HasDerivAt (f i y) (f (dt i) y t) t)
    (hb : ∀ i, ∀ y ∈ V, ∃ ε > 0, ∃ C, ∀ y' ∈ ball y ε, ∀ t, |f i y' t| ≤ C) (i : ι) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f i p.1 p.2) (V ×ˢ univ) := by
  have hU : IsOpen (V ×ˢ (univ : Set ℝ)) := hV.prod isOpen_univ
  have cont : ∀ i, ∀ p ∈ V ×ˢ (univ : Set ℝ), ContinuousAt (fun p : ℝ × ℝ => f i p.1 p.2) p := by
    rintro i ⟨y, t⟩ ⟨hyV, -⟩
    obtain ⟨ε, hε, C, h1⟩ := hb (dt i) y hyV
    have h2 : Tendsto (fun p : ℝ × ℝ => C * |p.2 - t| + |f i p.1 t - f i y t|) (𝓝 (y, t)) (𝓝 0) := by
      have a1 : Tendsto (fun p : ℝ × ℝ => C * |p.2 - t|) (𝓝 (y, t)) (𝓝 (C * |t - t|)) := (Continuous.tendsto (by fun_prop) (y, t))
      have a2 : Tendsto (fun p : ℝ × ℝ => f i p.1 t) (𝓝 (y, t)) (𝓝 (f i y t)) := (hy i y hyV t).continuousAt.tendsto.comp (continuous_fst.tendsto (y, t))
      have a3 := a1.add ((a2.sub_const (f i y t)).abs)
      simpa using a3
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ h2
    have h3 : ∀ᶠ p : ℝ × ℝ in 𝓝 (y, t), p.1 ∈ ball y ε ∩ V := (continuous_fst.tendsto (y, t)).eventually (inter_mem (ball_mem_nhds y hε) (hV.mem_nhds hyV))
    filter_upwards [h3] with p hp
    have h4 := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f i p.1) (f' := f (dt i) p.1) (C := C) (fun s _ => (ht i p.1 hp.2 s).hasDerivWithinAt)
      (fun s _ => h1 p.1 hp.1 s) (mem_univ t) (mem_univ p.2)
    rw [Real.dist_eq]
    calc _ = |(f i p.1 p.2 - f i p.1 t) + (f i p.1 t - f i y t)| := by ring_nf
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add h4 le_rfl)
  have der : ∀ i, ∀ p ∈ V ×ˢ (univ : Set ℝ), HasFDerivAt (fun p : ℝ × ℝ => f i p.1 p.2)
      (f (dy i) p.1 p.2 • ContinuousLinearMap.fst ℝ ℝ ℝ + f (dt i) p.1 p.2 • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro i p hp
    have h1 := hasStrictFDerivAt_uncurry_coprod (𝕜 := ℝ) (u := p) (f := f i) (f₁ := fun y t => ContinuousLinearMap.toSpanSingleton ℝ (f (dy i) y t))
      (f₂ := fun y t => ContinuousLinearMap.toSpanSingleton ℝ (f (dt i) y t))
      (by filter_upwards [hU.mem_nhds hp] with v hv using (hy i v.1 hv.1 v.2).hasFDerivAt)
      (by filter_upwards [hU.mem_nhds hp] with v hv using (ht i v.1 hv.1 v.2).hasFDerivAt)
      ((ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt).comp (cont (dy i) p hp))
      ((ContinuousLinearMap.toSpanSingletonCLE.continuous.continuousAt).comp (cont (dt i) p hp))
    refine h1.hasFDerivAt.congr_fderiv ?_
    ext <;> simp [Function.HasUncurry.uncurry]
  rw [contDiffOn_infty]
  intro n
  induction n generalizing i with
  | zero => exact contDiffOn_zero.2 fun p hp => (cont i p hp).continuousWithinAt
  | succ n ih =>
    push_cast
    rw [contDiffOn_succ_iff_fderiv_of_isOpen hU]
    refine ⟨fun p hp => (der i p hp).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (((ih (dy i)).smul contDiffOn_const).add ((ih (dt i)).smul contDiffOn_const)).congr fun p hp => (der i p hp).fderiv

end ZeroWaves.Smooth
