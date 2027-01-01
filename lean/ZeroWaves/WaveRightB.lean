/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the right end: integration by parts against the test functions, and limits of test functions.
-/
import PrescribedMean.RightZero
import PrescribedMean.RightOdd

namespace ZeroWaves.RightB

open MeasureTheory Set Filter Topology PrescribedMean PrescribedMean.Right
open scoped ContDiff ENNReal

/-- The integral over a rectangle. -/
theorem box {f : ℝ × ℝ → ℝ} (hc : Continuous f) {S₀ S : ℝ} (hz : ∀ p ∈ cyl univ, S₀ < |p.1| → f p = 0) (hS1 : S₀ < S) (hS0 : 0 < S) :
    Integrable f μc ∧ ∫ p, f p ∂μc = ∫ s in (-S)..S, ∫ t in (0 : ℝ)..Real.pi, f (s, t) := by
  have hi : Integrable f μc := by
    have h3 : IntegrableOn f (Icc (-S) S ×ˢ Icc 0 Real.pi) := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    refine (h3.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)).restrict (s := cyl univ) |>.congr ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_))
    by_cases h : p ∈ Icc (-S) S ×ˢ Icc 0 Real.pi
    · rw [indicator_of_mem h]
    · refine (indicator_of_notMem h _).trans (hz p hp ?_).symm
      refine hS1.trans (not_le.1 fun h' => h ⟨abs_le.1 h', Ioo_subset_Icc_self hp.2⟩)
  refine ⟨hi, ?_⟩
  rw [μc_eq] at hi ⊢
  rw [integral_prod _ hi, intervalIntegral.integral_of_le (by linarith), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-S) S) fun s hs => ?_]
  · refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
  · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz (s, t) ⟨mem_univ _, ht⟩ (hS1.trans_le (not_lt.1 fun h' => hs ?_))
    exact ⟨(abs_lt.1 h').1, (abs_lt.1 h').2.le⟩

/-- Integration by parts. -/
theorem weak {lam : ℤ} {Z Zt Zm : ℝ × ℝ → ℝ} (hZ : Continuous Z) (hZt : Continuous Zt) (hZm : Continuous Zm)
    (h1 : ∀ s t, HasDerivAt (fun t => Z (s, t)) (Zt (s, t)) t) (h2 : ∀ s t, HasDerivAt (fun s => Zt (s, t)) (Zm (s, t)) s)
    {closed : Prop} (hw : ¬closed → ∀ s, Z (s, Real.pi) = 0) {F : ℝ × ℝ → ℝ} (hF : IsRightCore closed F) :
    ∫ p, endOp (rightV lam) F p * Z p ∂μc = ∫ p, F p * (2 * Zm p + rightV lam p * Z p) ∂μc := by
  obtain ⟨hF1, ⟨S₀, hS₀⟩, hF0, hFπ⟩ := hF
  set S := |S₀| + 1
  have hS1 : S₀ < S := by have := le_abs_self S₀; simp only [S]; linarith
  have hSp : 0 < S := by positivity
  have hS : ∀ s, ∀ t ∈ Icc 0 Real.pi, S ≤ |s| → F (s, t) = 0 := fun s t ht hs => hS₀ s t ht (hS1.le.trans hs)
  let Fs : ℝ × ℝ → ℝ := fun q => fderiv ℝ F q (1, 0)
  let Fst : ℝ × ℝ → ℝ := fun p => fderiv ℝ Fs p (0, 1)
  have hFs : ContDiff ℝ ∞ Fs := (hF1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have hFst : ContDiff ℝ ∞ Fst := (hFs.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have d1 : ∀ s t, HasDerivAt (fun s => F (s, t)) (Fs (s, t)) s := fun s t =>
    (hF1.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
  have d2 : ∀ s t, HasDerivAt (fun t => Fs (s, t)) (Fst (s, t)) t := fun s t =>
    (hFs.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have hop : ∀ p, endOp (rightV lam) F p = 2 * Fst p + rightV lam p * F p := fun p => by rw [endOp, mixed_eq hF1, mixed_symm hF1]
  have w0 : ∀ s, Fs (s, 0) = 0 := fun s => (d1 s 0).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s => hF0 s))
  have wπ : ∀ s, Z (s, Real.pi) * Fs (s, Real.pi) = 0 := fun s => by
    by_cases hc : closed
    · rw [(d1 s Real.pi).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s => hFπ hc s)), mul_zero]
    · rw [hw hc s, zero_mul]
  have cs : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ s, Continuous fun t => f (s, t) := fun hf s => hf.comp (by fun_prop)
  have ct : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ t, Continuous fun s => f (s, t) := fun hf t => hf.comp (by fun_prop)
  have e1 : ∀ s, ∫ t in (0 : ℝ)..Real.pi, Z (s, t) * Fst (s, t) = -∫ t in (0 : ℝ)..Real.pi, Zt (s, t) * Fs (s, t) := fun s => by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun t _ => h1 s t) (fun t _ => d2 s t) ((cs hZt s).intervalIntegrable _ _) ((cs hFst.continuous s).intervalIntegrable _ _), w0, wπ]
    ring
  have e2 : ∀ t ∈ Icc 0 Real.pi, ∫ s in (-S)..S, Zt (s, t) * Fs (s, t) = -∫ s in (-S)..S, Zm (s, t) * F (s, t) := fun t ht => by
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ => h2 s t) (fun s _ => d1 s t) ((ct hZm t).intervalIntegrable _ _) ((ct hFs.continuous t).intervalIntegrable _ _),
      hS S t ht (le_abs_self _), hS (-S) t ht (by rw [abs_neg]; exact le_abs_self _)]
    ring
  have c1 : Continuous fun p => Zt p * Fs p := hZt.mul hFs.continuous
  have c2 : Continuous fun p => Zm p * F p := hZm.mul hF1.continuous
  have c3 : Continuous fun p => Z p * Fst p := hZ.mul hFst.continuous
  have e3 : ∫ s in (-S)..S, ∫ t in (0 : ℝ)..Real.pi, Z (s, t) * Fst (s, t) = ∫ s in (-S)..S, ∫ t in (0 : ℝ)..Real.pi, Zm (s, t) * F (s, t) := by
    simp only [e1]
    rw [intervalIntegral.integral_neg, HalfStrip.FreeTail.Flat.swap_interval (F := fun s t => Zt (s, t) * Fs (s, t)) c1,
      intervalIntegral.integral_congr (g := fun t => -∫ s in (-S)..S, Zm (s, t) * F (s, t)) fun t ht => e2 t (by rwa [uIcc_of_le Real.pi_pos.le] at ht), intervalIntegral.integral_neg, neg_neg]
    exact (HalfStrip.FreeTail.Flat.swap_interval (F := fun s t => Zm (s, t) * F (s, t)) c2 _ _ _ _).symm
  have ci : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → Continuous fun s => ∫ t in (0 : ℝ)..Real.pi, f (s, t) := fun {f} hf =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun s t => f (s, t)) hf 0 Real.pi
  have k1 : Continuous fun p => endOp (rightV lam) F p * Z p := (continuous_endOp lam hF1).mul hZ
  have k2 : Continuous fun p => F p * (2 * Zm p + rightV lam p * Z p) := hF1.continuous.mul ((hZm.const_mul 2).add ((continuous_rightV lam).mul hZ))
  obtain ⟨i1, j1⟩ := box k1 (S₀ := S₀) (fun p hp h => by rw [endOp_zero lam hS₀ hp h, zero_mul]) hS1 hSp
  obtain ⟨i2, j2⟩ := box k2 (S₀ := S₀) (fun p hp h => by rw [hS₀ p.1 p.2 (Ioo_subset_Icc_self hp.2) h.le, zero_mul]) hS1 hSp
  rw [j1, j2, ← sub_eq_zero, ← intervalIntegral.integral_sub ((ci k1).intervalIntegrable _ _) ((ci k2).intervalIntegrable _ _)]
  have e4 : ∀ s, (∫ t in (0 : ℝ)..Real.pi, endOp (rightV lam) F (s, t) * Z (s, t)) - (∫ t in (0 : ℝ)..Real.pi, F (s, t) * (2 * Zm (s, t) + rightV lam (s, t) * Z (s, t))) =
      2 * (∫ t in (0 : ℝ)..Real.pi, Z (s, t) * Fst (s, t)) - 2 * ∫ t in (0 : ℝ)..Real.pi, Zm (s, t) * F (s, t) := fun s => by
    rw [← intervalIntegral.integral_sub ((cs k1 s).intervalIntegrable _ _) ((cs k2 s).intervalIntegrable _ _), ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (((cs c3 s).const_mul 2).intervalIntegrable _ _) (((cs c2 s).const_mul 2).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hop]
    ring
  simp only [e4]
  rw [intervalIntegral.integral_sub (((ci c3).const_mul 2).intervalIntegrable _ _) (((ci c2).const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e3, sub_self]

/-- The product of a radial function and a smooth function. -/
theorem endOp_mul (V : ℝ × ℝ → ℝ) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (s t : ℝ) :
    endOp V (fun p => w p.1 * F p) (s, t) = w s * endOp V F (s, t) + 2 * deriv w s * fderiv ℝ F (s, t) (0, 1) := by
  have h1 : ∀ s t, HasDerivAt (fun t => F (s, t)) (fderiv ℝ F (s, t) (0, 1)) t := fun s t =>
    (hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
  have h2 : ContDiff ℝ ∞ fun q => fderiv ℝ F q (0, 1) := (hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have h3 : HasDerivAt (fun s => fderiv ℝ F (s, t) (0, 1)) (deriv (fun s => fderiv ℝ F (s, t) (0, 1)) s) s :=
    (DifferentiableAt.comp (g := fun q => fderiv ℝ F q (0, 1)) (f := fun s : ℝ => (s, t)) s (h2.differentiable (by simp) (s, t)) (by fun_prop)).hasDerivAt
  have h4 : HasDerivAt w (deriv w s) s := (hw.differentiable (by simp) s).hasDerivAt
  simp only [endOp, fun s t => (h1 s t).deriv, fun s t => ((h1 s t).const_mul (w s)).deriv]
  rw [show deriv (fun s => w s * fderiv ℝ F (s, t) (0, 1)) s = _ from (h4.mul h3).deriv]; ring

theorem weight (D : ℝ) : Integrable (fun p : ℝ × ℝ => D ^ 2 * (1 + p.1 ^ 2)⁻¹) μc := by
  rw [μc_eq]
  refine ((integrable_inv_one_add_sq.mul_prod (ν := volume.restrict (Ioo 0 Real.pi)) (g := fun _ : ℝ => (1 : ℝ)) (integrable_const _)).const_mul (D ^ 2)).congr
    (Eventually.of_forall fun p => by simp)

theorem sq_le {x D s : ℝ} (h : |x| ≤ D / (1 + |s|)) : x ^ 2 ≤ D ^ 2 * (1 + s ^ 2)⁻¹ := by
  have h1 : (0 : ℝ) < 1 + |s| := by positivity
  have h2 : x ^ 2 ≤ (D / (1 + |s|)) ^ 2 := by rw [← sq_abs x]; exact pow_le_pow_left₀ (abs_nonneg x) h 2
  refine h2.trans ?_
  rw [div_pow, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg D)
  refine inv_anti₀ (by positivity) ?_
  nlinarith [abs_nonneg s, sq_abs s]

theorem memLp_weight {f : ℝ × ℝ → ℝ} (hf : Continuous f) {D : ℝ} (h : ∀ p ∈ cyl univ, |f p| ≤ D / (1 + |p.1|)) : MemLp f 2 μc := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine (weight D).mono' (hf.pow 2).aestronglyMeasurable ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_))
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact sq_le (h p hp)

/-- Convergence in `L²` from a bound. -/
theorem tendsto_of_weight {f : ℕ → ℝ × ℝ → ℝ} {g : ℝ × ℝ → ℝ} (hf : ∀ n, Continuous (f n)) (hg : Continuous g) {D : ℝ}
    (h : ∀ n, ∀ p ∈ cyl univ, |f n p - g p| ≤ D / (1 + |p.1|)) (h0 : ∀ p ∈ cyl univ, ∀ᶠ n in atTop, f n p = g p)
    {u : ℕ → Cyl univ} {v : Cyl univ} (hu : ∀ n, u n =ᵐ[μc] f n) (hv : v =ᵐ[μc] g) : Tendsto u atTop (𝓝 v) := by
  have h1 : Tendsto (fun n => ∫ p, (f n p - g p) ^ 2 ∂μc) atTop (𝓝 (∫ _, (0 : ℝ) ∂μc)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => D ^ 2 * (1 + p.1 ^ 2)⁻¹) (fun n => (((hf n).sub hg).pow 2).aestronglyMeasurable) (weight D) (fun n => ?_) ?_
    · refine (ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact sq_le (h n p hp)
    · refine (ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [h0 p hp] with n hn
      rw [hn]; simp
  rw [integral_zero] at h1
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h2 := h1.sqrt
  rw [Real.sqrt_zero] at h2
  refine h2.congr fun n => ?_
  rw [@norm_eq_sqrt_real_inner _ _ _ (u n - v), Right.inner_eq]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (u n) v, hu n, hv] with p a1 a2 a3
  rw [a1, Pi.sub_apply, a2, a3]; ring

end ZeroWaves.RightB
