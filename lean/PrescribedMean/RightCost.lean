/-
The right end, part 4: a zero mode with the mean `h(s) = η(s - S)` near `(S, S + 1)` has norm at least `c e^{-S/2}`. This gives the impossible mean, the lower bounds
of the costs, and that the means are never everything.
-/
import PrescribedMean.RightSourceBound
import Mathlib.Analysis.Calculus.BumpFunction.Normed

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The source for a translated bump. -/
theorem exists_source (lam : ℤ) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) : ∃ C > 0, ∀ S ≤ (-1 : ℝ), ∃ F, IsRightCore (Even lam) F ∧
    MemLp (fun p : ℝ × ℝ => η (p.1 - S) / √Real.pi - endOp (rightV lam) F p) 2 μc ∧
    ∫ p, (η (p.1 - S) / √Real.pi - endOp (rightV lam) F p) ^ 2 ∂μc ≤ C ^ 2 * Real.exp S := by
  obtain ⟨C, hC, hb⟩ := src_err lam
  have hcs : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (h2.trans Ioo_subset_Icc_self)
  have hd : ∀ s, HasDerivAt η (deriv η s) s := fun s => (h1.differentiable (by simp) s).hasDerivAt
  obtain ⟨M1, hM1⟩ := hcs.exists_bound_of_continuous h1.continuous
  obtain ⟨M2, hM2⟩ := hcs.deriv.exists_bound_of_continuous (h1.continuous_deriv (by simp))
  set M := max (max M1 M2) 1
  have hM : 0 < M := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hz : ∀ x, x ∉ Ioo (0 : ℝ) 1 → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h2 h)
  refine ⟨√(120 * (C * M) ^ 2), by positivity, fun S hS => ?_⟩
  set ε := 2 * Real.exp S with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    have : Real.exp S ≤ Real.exp (-1) := Real.exp_le_exp.2 hS
    have h3 := Real.exp_neg_one_lt_d9
    linarith
  let h : ℝ → ℝ := fun s => η (s - S)
  have hh : ContDiff ℝ ∞ h := h1.comp (contDiff_id.sub contDiff_const)
  have hF : IsRightCore (Even lam) (src lam ε h) := by
    refine ⟨contDiff_src lam hε0 hh, ⟨|S| + 1, fun s t _ hs => ?_⟩, fun s => by simp [src, aa], fun _ s => by simp [src, aa]⟩
    have : h s = 0 := hz _ fun h => by
      have := abs_sub_abs_le_abs_sub s S
      rw [abs_of_pos h.1] at this; linarith [h.2]
    simp [src, this]
  have hm : MemLp (fun p : ℝ × ℝ => η (p.1 - S) / √Real.pi) 2 μc := by
    refine memLp_of_box (S := |S| + 1) (by have := h1.continuous; fun_prop) fun p _ hs => ?_
    rw [hz _ fun h => by have := abs_sub_abs_le_abs_sub p.1 S; rw [abs_of_pos h.1] at this; linarith [h.2], zero_div]
  have hm2 := hm.sub (memLp_endOp lam hF)
  refine ⟨src lam ε h, hF, hm2, ?_⟩
  have hw : Continuous (ww ε) := by
    unfold ww
    exact ((continuous_const.div (by fun_prop) fun t => by positivity).add continuous_const).add (continuous_const.div (by fun_prop) fun t => by positivity)
  have hwi : Integrable (ww ε) (volume.restrict (Ioo 0 Real.pi)) := (hw.integrableOn_Icc (a := 0) (b := Real.pi)).mono_set Ioo_subset_Icc_self
  have hpt : ∀ p ∈ cyl univ, (η (p.1 - S) / √Real.pi - endOp (rightV lam) (src lam ε h) p) ^ 2 ≤ (Icc S (S + 1)).indicator (fun _ => 3 * (C * M) ^ 2) p.1 * ww ε p.2 := by
    rintro ⟨s, t⟩ -
    by_cases hs : s ∈ Icc S (S + 1)
    · rw [indicator_of_mem hs]
      have h3 := hb (M := M) (h := h) (h' := fun s => deriv η (s - S)) (t := t) hε.symm hs (fun s => (hd (s - S)).comp_sub_const s S)
        ((hM1 _).trans ((le_max_left _ _).trans (le_max_left _ _))) ((hM2 _).trans ((le_max_right _ _).trans (le_max_left _ _)))
      have w0 : 0 ≤ ww ε t := by unfold ww; positivity
      have w3 : ww ε t ≤ 3 := by
        have a1 : ε ^ 2 / (Real.sin t ^ 2 + ε ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg (Real.sin t)]) (by positivity)
        have a2 : ε ^ 2 / (Real.cos t ^ 2 + ε ^ 2) ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg (Real.cos t)]) (by positivity)
        unfold ww; linarith
      have h4 : (η (s - S) / √Real.pi - endOp (rightV lam) (src lam ε h) (s, t)) ^ 2 ≤ (C * M * ww ε t) ^ 2 := by
        rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      calc _ ≤ (C * M * ww ε t) ^ 2 := h4
        _ = (C * M) ^ 2 * (ww ε t * ww ε t) := by ring
        _ ≤ (C * M) ^ 2 * (3 * ww ε t) := by gcongr
        _ = _ := by ring
    · rw [indicator_of_notMem hs, zero_mul]
      have hn : ∀ᶠ s' in 𝓝 s, h s' = 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hs] with s' hs' using hz _ fun h => hs' ⟨by linarith [h.1], by linarith [h.2]⟩
      have h5 : endOp (rightV lam) (src lam ε h) (s, t) = 0 := by
        have h6 : (fun s => deriv (fun t => src lam ε h (s, t)) t) =ᶠ[𝓝 s] fun _ => 0 := by
          filter_upwards [hn] with s' hs'
          simp [src, hs']
        rw [endOp, h6.deriv_eq]; simp [src, hn.self_of_nhds]
      rw [h5, show η (s - S) = 0 from hn.self_of_nhds]; simp
  have hii : Integrable (fun p : ℝ × ℝ => (Icc S (S + 1)).indicator (fun _ => 3 * (C * M) ^ 2) p.1 * ww ε p.2) μc := by
    rw [μc_eq]
    exact Integrable.mul_prod (f := (Icc S (S + 1)).indicator fun _ => 3 * (C * M) ^ 2) ((integrable_indicator_iff measurableSet_Icc).2 continuous_const.integrableOn_Icc) hwi
  calc _ ≤ ∫ p, (Icc S (S + 1)).indicator (fun _ => 3 * (C * M) ^ 2) p.1 * ww ε p.2 ∂μc :=
        integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _) hii ((ae_restrict_iff' measurableSet_cyl).2 (Eventually.of_forall hpt))
    _ = 3 * (C * M) ^ 2 * ∫ t in Ioo 0 Real.pi, ww ε t := by
        rw [μc_eq, integral_prod_mul, integral_indicator measurableSet_Icc]; simp
    _ ≤ 3 * (C * M) ^ 2 * (20 * ε) := by gcongr; exact integral_ww hε0
    _ = _ := by rw [Real.sq_sqrt (by positivity), hε]; ring

/-- The main estimate: a zero mode whose mean near `(S, S+1)` is `a η(s - S)` has a large norm. -/
theorem norm_ge (lam : ℤ) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) (h2 : tsupport η ⊆ Ioo 0 1) (h3 : ∫ x, η x ^ 2 = 1) : ∃ C > 0, ∀ S ≤ (-1 : ℝ), ∀ (K : Set ℝ) (h : Rad K) (Z : Cyl univ)
    (a : ℝ), MeasurableSet K → Ioo S (S + 1) ⊆ K → (∀ᵐ s ∂volume.restrict K, s ∈ Ioo S (S + 1) → h s = a * η (s - S)) → Z ∈ zeroModes (rightGraph lam) → IsMean K Z h →
    |a| ≤ C * Real.exp (S / 2) * ‖Z‖ := by
  obtain ⟨C, hC, hF⟩ := exists_source lam h1 h2
  refine ⟨C, hC, fun S hS K h Z a hK hSK hh hZ hm => ?_⟩
  obtain ⟨F, hF1, hF2, hF3⟩ := hF S hS
  have hz : ∀ x, x ∉ Ioo (0 : ℝ) 1 → η x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun h => hx (h2 h)
  have hcs : HasCompactSupport η := isCompact_Icc.of_isClosed_subset (isClosed_tsupport η) (h2.trans Ioo_subset_Icc_self)
  have hz' : ∀ s, s ∉ Ioo S (S + 1) → η (s - S) = 0 := fun s hs => hz _ fun h => hs ⟨by linarith [h.1], by linarith [h.2]⟩
  have hφ : MemLp (fun s => η (s - S)) 2 volume := (h1.continuous.memLp_of_hasCompactSupport hcs).comp_measurePreserving (measurePreserving_sub_right volume S)
  have e1 := pair_mean hm hφ fun s hs => hz' s fun h => hs (hSK h)
  have e2 : ∫ s in K, h s * η (s - S) = a := by
    calc _ = ∫ s in K, a * η (s - S) ^ 2 := by
          refine integral_congr_ae ?_
          filter_upwards [hh] with s hs
          by_cases h : s ∈ Ioo S (S + 1)
          · rw [hs h]; ring
          · rw [hz' s h]; ring
      _ = ∫ s, a * η (s - S) ^ 2 := setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by rw [hz' s fun h => hs (hSK h)]; ring
      _ = a := by rw [integral_const_mul, integral_sub_right_eq_self (fun x => η x ^ 2) S, h3, mul_one]
  have hi1 : Integrable (fun p => Z p * (η (p.1 - S) / √Real.pi)) μc := by
    refine ((Lp.memLp Z).integrable_mul ((memLp_fst hφ).const_mul (√Real.pi)⁻¹)).congr (Eventually.of_forall fun p => ?_)
    simp only [Pi.mul_apply]; ring
  have hi2 : Integrable (fun p => Z p * endOp (rightV lam) F p) μc := (Lp.memLp Z).integrable_mul (memLp_endOp lam hF1)
  have e3 : ∫ p, Z p * (η (p.1 - S) / √Real.pi - endOp (rightV lam) F p) ∂μc = a := by
    simp only [mul_sub]
    rw [integral_sub hi1 hi2, zeroMode_orth hZ hF1, sub_zero, e1, e2]
  calc |a| ≤ ‖Z‖ * √(∫ p, (η (p.1 - S) / √Real.pi - endOp (rightV lam) F p) ^ 2 ∂μc) := by rw [← e3]; exact abs_pair_le Z hF2
    _ ≤ ‖Z‖ * √(C ^ 2 * Real.exp S) := by gcongr
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hC.le, show Real.exp S = Real.exp (S / 2) ^ 2 by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring,
                  Real.sqrt_sq (Real.exp_pos _).le]; ring

end PrescribedMean.Right
