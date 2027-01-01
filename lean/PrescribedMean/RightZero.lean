/-
The right end, part 11: a square integrable solution of `2 Z_{ts} + V Z = 0` is a zero mode when both walls are closed.
-/
import PrescribedMean.RightSol
import HalfStrip.FreeTailFlatBessel

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The two mixed derivatives agree. -/
theorem mixed_symm {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ ∞ F) (p : ℝ × ℝ) :
    fderiv ℝ (fun q => fderiv ℝ F q (0, 1)) p (1, 0) = fderiv ℝ (fun q => fderiv ℝ F q (1, 0)) p (0, 1) := by
  have h1 : DifferentiableAt ℝ (fderiv ℝ F) p := (hF.fderiv_right (m := ∞) (by simp)).differentiable (by simp) p
  have h2 : ∀ v w : ℝ × ℝ, fderiv ℝ (fun q => fderiv ℝ F q v) p w = fderiv ℝ (fderiv ℝ F) p w v := fun v w => by
    rw [fderiv_clm_apply h1 (differentiableAt_const v)]; simp
  rw [h2, h2]
  exact (hF.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

theorem weak_of_solution {lam : ℤ} {Z Zt Zm : ℝ × ℝ → ℝ} (hZ : Continuous Z) (hZt : Continuous Zt) (hZm : Continuous Zm)
    (h1 : ∀ s t, HasDerivAt (fun t => Z (s, t)) (Zt (s, t)) t) (h2 : ∀ s t, HasDerivAt (fun s => Zt (s, t)) (Zm (s, t)) s)
    (heq : ∀ s t, 2 * Zm (s, t) + rightV lam (s, t) * Z (s, t) = 0) {F : ℝ × ℝ → ℝ} (hF : IsRightCore True F) :
    ∫ p, Z p * endOp (rightV lam) F p ∂μc = 0 := by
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
  have wπ : ∀ s, Fs (s, Real.pi) = 0 := fun s => (d1 s Real.pi).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun s => hFπ trivial s))
  have cs : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ s, Continuous fun t => f (s, t) := fun hf s => hf.comp (by fun_prop)
  have ct : ∀ {f : ℝ × ℝ → ℝ}, Continuous f → ∀ t, Continuous fun s => f (s, t) := fun hf t => hf.comp (by fun_prop)
  -- the integral over the rectangle
  have hbox : ∫ p, Z p * endOp (rightV lam) F p ∂μc = ∫ s in (-S)..S, ∫ t in (0 : ℝ)..Real.pi, Z (s, t) * endOp (rightV lam) F (s, t) := by
    have hc : Continuous fun p => Z p * endOp (rightV lam) F p := hZ.mul (continuous_endOp lam hF1)
    have hz : ∀ p ∈ cyl univ, S₀ < |p.1| → Z p * endOp (rightV lam) F p = 0 := fun p hp h => by rw [endOp_zero lam hS₀ hp h, mul_zero]
    have hi : Integrable (fun p => Z p * endOp (rightV lam) F p) μc := by
      have h3 : IntegrableOn (fun p => Z p * endOp (rightV lam) F p) (Icc (-S) S ×ˢ Icc 0 Real.pi) := hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
      refine (h3.integrable_indicator (measurableSet_Icc.prod measurableSet_Icc)).restrict (s := cyl univ) |>.congr ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall fun p hp => ?_))
      by_cases h : p ∈ Icc (-S) S ×ˢ Icc 0 Real.pi
      · rw [indicator_of_mem h]
      · refine (indicator_of_notMem h _).trans (hz p hp ?_).symm
        refine hS1.trans (not_le.1 fun h' => h ⟨abs_le.1 h', Ioo_subset_Icc_self hp.2⟩)
    rw [μc_eq] at hi ⊢
    rw [integral_prod _ hi, intervalIntegral.integral_of_le (by linarith), ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioc (-S) S) fun s hs => ?_]
    · refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
      rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]
    · refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => hz (s, t) ⟨mem_univ _, ht⟩ (hS1.trans_le (not_lt.1 fun h' => hs ?_))
      exact ⟨(abs_lt.1 h').1, (abs_lt.1 h').2.le⟩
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
  rw [hbox]
  have e4 : ∀ s, ∫ t in (0 : ℝ)..Real.pi, Z (s, t) * endOp (rightV lam) F (s, t) =
      2 * (∫ t in (0 : ℝ)..Real.pi, Z (s, t) * Fst (s, t)) - 2 * ∫ t in (0 : ℝ)..Real.pi, Zm (s, t) * F (s, t) := fun s => by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub
      (((cs c3 s).const_mul 2).intervalIntegrable _ _) (((cs c2 s).const_mul 2).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [hop]
    linear_combination F (s, t) * heq s t
  simp only [e4]
  rw [intervalIntegral.integral_sub (((ci c3).const_mul 2).intervalIntegrable _ _) (((ci c2).const_mul 2).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, e3, sub_self]

/-- The explicit functions are zero modes if they are square integrable. -/
theorem ZZ_mem {σ : ℤ} {k : ℕ} {g : ℝ → ℝ} {e : ℝ} (hσ : σ ^ 2 = 1) (hg : Continuous g) (hm : MemLp (ZZ σ k g e) 2 μc) : hm.toLp _ ∈ zeroModes (rightGraph (2 * (σ * k))) := by
  have hσ' : (σ : ℝ) ^ 2 = 1 := by exact_mod_cast hσ
  refine mem_zeroModes fun F hF => ?_
  have hu := continuous_uu
  rw [← weak_of_solution (lam := 2 * (σ * k)) (continuous_ZZ (σ := σ) (k := k) (e := e) hg) (continuous_ZT hg)
    (Zm := fun p => -(uu p.1 * Real.sin p.2 / 4) * (uu p.1 * -Real.cos p.2 - 2 * σ * k) * ZZ σ k g e p)
    ((by fun_prop : Continuous fun p : ℝ × ℝ => -(uu p.1 * Real.sin p.2 / 4) * (uu p.1 * -Real.cos p.2 - 2 * σ * k)).mul (continuous_ZZ hg))
    (fun s t => ZZ_t hg s t) (fun s t => ZT_s hσ' hg s t) (fun s t => ?_) (F := F) ⟨hF.1, hF.2.1, hF.2.2.1, fun _ => hF.2.2.2 (even_two_mul _)⟩]
  · refine integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp] with p hp
    rw [hp]
  · simp only [rightV, uu]; push_cast; ring

end PrescribedMean.Right
