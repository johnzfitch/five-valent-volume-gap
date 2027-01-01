/-
The left end, part 39: the estimate of part 38 for a function that satisfies the equation in the unit square at the corner.
-/
import PrescribedMean.LeftSharpQuad
import HalfStrip.CornerStar

namespace PrescribedMean.LeftSharpCor

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftSharp LeftSharpQuad
open scoped ENNReal

/-- The integral of the function that dominates outside the square. -/
noncomputable def T0 : ℝ := (∫⁻ p in quad, ENNReal.ofReal (((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ))).toReal

theorem T0_nonneg : 0 ≤ T0 := ENNReal.toReal_nonneg

theorem T0_eq : ∫⁻ p in quad, ENNReal.ofReal (((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) = ENNReal.ofReal T0 :=
  (ENNReal.ofReal_toReal lintegral_tail_lt_top.ne).symm

theorem corner (m : ℕ) {L δ : ℝ} (hL : Par L δ) {h g F : ℝ × ℝ → ℝ} (hi : IntegrableOn h (box 1 1)) (hF : ∀ p ∈ box 1 1, F p = dprim h p)
    (hg : MemLp g 2 (volume.restrict (box 1 1))) (he : ∀ᵐ p ∂volume.restrict (box 1 1), h p = g p + (4 * (m : ℝ) ^ 2 - 1) * (cw p * F p))
    {M : ℝ} (hM : 0 ≤ M) (hd : ∀ p ∈ box 1 1, |F p| ≤ M * (p.1 * p.2) ^ (3 / 8 : ℝ)) :
    ∫⁻ p in box 1 1, ENNReal.ofReal (oq L p * F p ^ 2) ≤
      ENNReal.ofReal (sC m δ * Real.exp (-L) * ((∫ p in box 1 1, g p ^ 2) + (4 * (m : ℝ) ^ 2 - 1) ^ 2 * 16 * T0 * M ^ 2)) := by
  set B := box 1 1 with hB
  have hBm : MeasurableSet B := measurableSet_box _ _
  have hBq : B ⊆ quad := box_subset_quad _ _
  have hp1 : ∀ p ∈ B, p.1 * p.2 ≤ 1 := fun p hp => by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  set hh := B.indicator h with hhd
  have mh : AEStronglyMeasurable hh (volume.restrict quad) := by
    rw [hhd, aestronglyMeasurable_indicator_iff hBm, Measure.restrict_restrict hBm, inter_eq_self_of_subset_left hBq]
    exact hi.aestronglyMeasurable
  have hhi : ∀ p ∈ quad, |dprim hh p| ≤ M := fun p hp => by
    have hq : (min p.1 1, min p.2 1) ∈ B := ⟨⟨lt_min hp.1 one_pos, min_le_right _ _⟩, ⟨lt_min hp.2 one_pos, min_le_right _ _⟩⟩
    have e : dprim hh p = F (min p.1 1, min p.2 1) := by
      rw [hF _ hq, dprim, dprim, hhd, setIntegral_indicator hBm]
      congr 2
      rw [hB, box, box, box, prod_inter_prod, Ioc_inter_Ioc, Ioc_inter_Ioc, sup_idem]
    rw [e]
    refine (hd _ hq).trans (mul_le_of_le_one_right hM (Real.rpow_le_one (mul_pos hq.1.1 hq.2.1).le (hp1 _ hq) (by norm_num)))
  have hdF : ∀ p ∈ B, dprim hh p = F p := fun p hp => by
    rw [hF p hp]
    exact setIntegral_congr_fun (measurableSet_box _ _) fun q hq => indicator_of_mem (box_subset hp hq) h
  have hgi : Integrable (fun p => g p ^ 2) (volume.restrict B) := hg.integrable_sq
  have hG0 : 0 ≤ ∫ p in B, g p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hd' : ∀ p ∈ B, |cw p * F p| ≤ M * (p.1 * p.2) ^ (3 / 8 - 1 : ℝ) := fun p hp => by
    have h1 := hp.1.1
    have h2 := hp.2.1
    have h12 := mul_pos h1 h2
    have h3 : cw p ≤ (p.1 * p.2)⁻¹ := by
      rw [cw, inv_eq_one_div, div_le_div_iff₀ (by positivity) h12]
      nlinarith [sq_nonneg (p.1 - p.2), sq_nonneg (p.1 ^ 2 - p.2 ^ 2), mul_pos h12 h12]
    rw [abs_mul, abs_of_nonneg (cw_nonneg h1.le h2.le), Real.rpow_sub h12, Real.rpow_one]
    calc _ ≤ (p.1 * p.2)⁻¹ * (M * (p.1 * p.2) ^ (3 / 8 : ℝ)) := mul_le_mul h3 (hd p hp) (abs_nonneg _) (by positivity)
      _ = _ := by rw [div_eq_mul_inv]; ring
  have hright : ∫⁻ p in quad, ENNReal.ofReal (den (ww L δ) p * (hh p - κ * (cw p * dprim hh p)) ^ 2) ≤
      ENNReal.ofReal ((∫ p in B, g p ^ 2) + κ ^ 2 * 16 * T0 * M ^ 2) := by
    have hT := T0_nonneg
    rw [← lintegral_inter_add_sdiff _ quad hBm, inter_eq_self_of_subset_right hBq, ENNReal.ofReal_add hG0 (by positivity)]
    refine add_le_add ?_ ?_
    · rw [ofReal_integral_eq_lintegral_ofReal hgi (.of_forall fun _ => sq_nonneg _)]
      refine lintegral_mono_ae ?_
      filter_upwards [he, ae_restrict_mem hBm] with p h3 h4
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : hh p - κ * (cw p * dprim hh p) = g p := by rw [hdF p h4, hhd, indicator_of_mem h4, h3]; ring
      rw [e1]
      refine mul_le_of_le_one_left (sq_nonneg _) ((den_le (ep_pos L).le (hBq h4)).trans (Real.rpow_le_one ?_ ?_ (by linarith [hL.d0])))
      · exact (mul_pos h4.1.1 h4.2.1).le
      · exact hp1 p h4
    · rw [show κ ^ 2 * 16 * T0 * M ^ 2 = κ ^ 2 * M ^ 2 * 16 * T0 by ring, ENNReal.ofReal_mul (by positivity), ← T0_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (measurableSet_quad.diff hBm) fun p hp => ?_).trans (lintegral_mono_set sdiff_subset)
      have h12 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.1.2
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hhd, indicator_of_notMem hp.2, zero_sub, neg_sq, mul_pow, mul_pow]
      have h3 : den (ww L δ) p ≤ _ := den_le (γ₁ := 5 / 16) (γ₂ := (1 - δ) / 2) (ep_pos L).le hp.1
      have h4 := tail_point one_pos le_rfl (e := 1 - 2 * ((1 - δ) / 2)) (by linarith [hL.d0]) (by linarith [hL.d1]) hp.1 hp.2
      norm_num at h4
      have h5 : dprim hh p ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hhi p hp.1) 2
      calc _ ≤ (p.1 * p.2) ^ (1 - 2 * ((1 - δ) / 2)) * (κ ^ 2 * (cw p ^ 2 * M ^ 2)) := by gcongr
        _ = κ ^ 2 * M ^ 2 * ((p.1 * p.2) ^ (1 - 2 * ((1 - δ) / 2)) * cw p ^ 2) := by ring
        _ ≤ κ ^ 2 * M ^ 2 * (16 * ((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
  have hleft : ∫⁻ p in quad, ENNReal.ofReal (den (ww L δ) p * hh p ^ 2) < ⊤ := by
    have hε := ep_pos L
    have i1 : Integrable (fun p => (ep L)⁻¹ * (2 * g p ^ 2 + 2 * κ ^ 2 * M ^ 2 * (p.1 * p.2) ^ (-(7 / 8) : ℝ))) (volume.restrict B) :=
      ((hgi.const_mul 2).add ((integrableOn_rpow_mul (a := -(7 / 8)) (by norm_num) 1 1).const_mul _)).const_mul _
    rw [← lintegral_inter_add_sdiff _ quad hBm, inter_eq_self_of_subset_right hBq]
    have z : ∫⁻ p in quad \ B, ENNReal.ofReal (den (ww L δ) p * hh p ^ 2) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) (measurableSet_quad.diff hBm) fun p hp => ?_, lintegral_zero]
      simp only [hhd, indicator_of_notMem hp.2]; simp
    rw [z, add_zero]
    refine (lintegral_mono_ae ?_).trans_lt i1.lintegral_lt_top
    filter_upwards [he, ae_restrict_mem hBm] with p h3 h4
    have h12 : 0 < p.1 * p.2 := mul_pos h4.1.1 h4.2.1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hhd, indicator_of_mem h4, h3]
    have e1 : (κ * (cw p * F p)) ^ 2 ≤ κ ^ 2 * (M ^ 2 * (p.1 * p.2) ^ (-(5 / 4) : ℝ)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : (p.1 * p.2) ^ (-(5 / 4) : ℝ) = ((p.1 * p.2) ^ (3 / 8 - 1 : ℝ)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h12.le]; norm_num
      rw [this, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd' p h4) 2
    have e2 : (p.1 * p.2) ^ (1 - 2 * (5 / 16) : ℝ) * (p.1 * p.2) ^ (-(5 / 4) : ℝ) = (p.1 * p.2) ^ (-(7 / 8) : ℝ) := by
      rw [← Real.rpow_add h12]; norm_num
    have e3 : (p.1 * p.2) ^ (1 - 2 * (5 / 16) : ℝ) ≤ 1 := Real.rpow_le_one h12.le (hp1 p h4) (by norm_num)
    calc _ ≤ (ep L)⁻¹ * (p.1 * p.2) ^ (1 - 2 * (5 / 16) : ℝ) * (2 * g p ^ 2 + 2 * (κ ^ 2 * (M ^ 2 * (p.1 * p.2) ^ (-(5 / 4) : ℝ)))) := by
          refine mul_le_mul (den_le' hε (hBq h4)) ?_ (sq_nonneg _) (by positivity)
          linarith [add_sq_le (a := g p) (b := κ * (cw p * F p))]
      _ = (ep L)⁻¹ * ((p.1 * p.2) ^ (1 - 2 * (5 / 16) : ℝ) * (2 * g p ^ 2) + 2 * κ ^ 2 * M ^ 2 * ((p.1 * p.2) ^ (1 - 2 * (5 / 16) : ℝ) * (p.1 * p.2) ^ (-(5 / 4) : ℝ))) := by ring
      _ ≤ _ := by
          rw [e2]
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (by positivity) e3) le_rfl) (by positivity)
  have key := quad_est (m := m) hL mh hleft
  rw [ENNReal.ofReal_mul (mul_nonneg (sC_nonneg hL.d0) (Real.exp_pos _).le)]
  refine le_trans ?_ (key.trans (mul_le_mul_of_nonneg_left hright bot_le))
  refine le_trans (le_of_eq ?_) (lintegral_mono_set hBq)
  exact setLIntegral_congr_fun hBm fun p hp => by simp only [hdF p hp]

end PrescribedMean.LeftSharpCor
