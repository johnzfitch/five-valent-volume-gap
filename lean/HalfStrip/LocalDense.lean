/-
The products `A'(s) B'(t)` of derivatives of smooth functions that vanish near `(-∞, 0]` are dense on a box: an integrable function that is
orthogonal to all of them is zero. Nothing here depends on the parameters of the strip.
-/
import HalfStrip.LocalInt
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- Smooth functions with values in `[0, 1]` that tend to the indicator of `(0, s)`. -/
noncomputable def bump (k : ℕ) (s x : ℝ) : ℝ :=
  Real.smoothTransition ((k + 1) * x - 1) * Real.smoothTransition ((k + 1) * (s - x) - 1)

/-- The primitive of `bump`. -/
noncomputable def bumpPrim (k : ℕ) (s x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, bump k s y

theorem contDiff_bump (k : ℕ) (s : ℝ) : ContDiff ℝ ∞ (bump k s) :=
  (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_const.sub contDiff_id)).sub contDiff_const))

theorem abs_bump_le (k : ℕ) (s x : ℝ) : |bump k s x| ≤ 1 := by
  rw [bump, abs_of_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))]
  exact (mul_le_of_le_one_left (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)

theorem tendsto_bump (s x : ℝ) : Tendsto (fun k => bump k s x) atTop (𝓝 ((Ioo 0 s).indicator (fun _ => 1) x)) := by
  have hk : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  have hone : ∀ y : ℝ, 0 < y → ∀ᶠ k : ℕ in atTop, Real.smoothTransition ((k + 1) * y - 1) = 1 := fun y hy => by
    obtain ⟨n, hn⟩ := exists_nat_ge (2 / y)
    filter_upwards [eventually_ge_atTop n] with k hkn
    refine Real.smoothTransition.one_of_one_le ?_
    have h1 : (n : ℝ) ≤ k := by exact_mod_cast hkn
    have h2 : 2 ≤ n * y := (div_le_iff₀ hy).1 hn
    nlinarith
  have hzero : ∀ y : ℝ, y ≤ 0 → ∀ k : ℕ, Real.smoothTransition ((k + 1) * y - 1) = 0 := fun y hy k =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [hk k])
  by_cases h : x ∈ Ioo 0 s
  · rw [indicator_of_mem h]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hone x h.1, hone (s - x) (by linarith [h.2])] with k h1 h2
    rw [bump, h1, h2, mul_one]
  · rw [indicator_of_notMem h]
    refine tendsto_const_nhds.congr fun k => ?_
    rcases le_or_gt x 0 with h1 | h1
    · rw [bump, hzero x h1, zero_mul]
    · rw [bump, hzero (s - x) (by linarith [not_lt.1 fun h2 => h ⟨h1, h2⟩]), mul_zero]

theorem deriv_bumpPrim (k : ℕ) (s : ℝ) : deriv (bumpPrim k s) = bump k s :=
  funext fun x => (contDiff_bump k s).continuous.deriv_integral _ 0 x

theorem contDiff_bumpPrim (k : ℕ) (s : ℝ) : ContDiff ℝ ∞ (bumpPrim k s) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun x => ?_, by rw [deriv_bumpPrim]; exact contDiff_bump k s⟩
  exact ((contDiff_bump k s).continuous.integral_hasStrictDerivAt 0 x).hasDerivAt.differentiableAt

theorem bumpPrim_zero {k : ℕ} {s x : ℝ} (hx : x ≤ 1 / (k + 1)) : bumpPrim k s x = 0 := by
  have hk : (0 : ℝ) < k + 1 := by positivity
  refine (intervalIntegral.integral_congr (g := fun _ => 0) fun y hy => ?_).trans (by simp)
  have h1 : y ≤ 1 / (k + 1) := hy.2.trans (max_le (by positivity) hx)
  have h2 : (k + 1) * y ≤ 1 := by rwa [le_div_iff₀' hk] at h1
  change bump k s y = 0
  rw [bump, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]

theorem ae_eq_zero_of_products {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T) {u : ℝ × ℝ → ℝ} (hu : IntegrableOn u (box S T))
    (h : ∀ δ > 0, ∀ A B : ℝ → ℝ, ContDiff ℝ ∞ A → ContDiff ℝ ∞ B → (∀ x ≤ δ, A x = 0) → (∀ x ≤ δ, B x = 0) →
      ∫ p in box S T, deriv A p.1 * deriv B p.2 * u p = 0) : u =ᵐ[volume.restrict (box S T)] 0 := by
  refine ae_eq_zero_of_dprim hS hT hu fun s hs t ht => ?_
  have h0 : ∀ k : ℕ, ∫ p in box S T, bump k s p.1 * bump k t p.2 * u p = 0 := fun k => by
    have := h (1 / (k + 1)) (by positivity) _ _ (contDiff_bumpPrim k s) (contDiff_bumpPrim k t) (fun x hx => bumpPrim_zero hx)
      (fun x hx => bumpPrim_zero hx)
    simpa only [deriv_bumpPrim] using this
  have h1 : Tendsto (fun k : ℕ => ∫ p in box S T, bump k s p.1 * bump k t p.2 * u p) atTop
      (𝓝 (∫ p in box S T, (Ioo 0 s).indicator (fun _ => 1) p.1 * (Ioo 0 t).indicator (fun _ => 1) p.2 * u p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |u p|) (fun k => ?_) hu.abs (fun k => .of_forall fun p => ?_)
      (.of_forall fun p => ((tendsto_bump s p.1).mul (tendsto_bump t p.2)).mul_const _)
    · exact (((contDiff_bump k s).continuous.comp continuous_fst).mul
        ((contDiff_bump k t).continuous.comp continuous_snd)).aestronglyMeasurable.mul hu.aestronglyMeasurable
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

end HalfStrip.Corner
