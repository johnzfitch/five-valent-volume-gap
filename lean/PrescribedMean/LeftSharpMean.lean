/-
The left end, part 40: the mean of an image on `(0, e^{-L})`.
-/
import PrescribedMean.LeftSharpCor
import PrescribedMean.LeftFlip

namespace PrescribedMean.LeftSharpMean

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftRange LeftSol LeftApri LeftSeq LeftFlip LeftSharp LeftSharpQuad LeftSharpCor
open scoped ENNReal

theorem hf1 (n : ℕ) : ((n : ℕ) : ℝ) = ((2 * n : ℕ) : ℝ) / 2 := (hf2 n).symm

theorem corner_sol (m n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ L δ, Par L δ → ∀ F G M, Sol m (2 * n) F G → eg F G ≤ M →
    ∫⁻ p in box 1 1, ENNReal.ofReal (oq L p * F p ^ 2) ≤ ENNReal.ofReal (sC m δ * Real.exp (-L) * (C * M)) := by
  obtain ⟨C, hC, hap⟩ := apri_sol m (2 * n) (Or.inl (ev2 n))
  obtain ⟨D, hD, hpot⟩ := Corner.potential_bound m n 0 0
  have hT := T0_nonneg
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  refine ⟨1 / 2 + 2 * D ^ 2 * C + κ ^ 2 * 16 * T0 * C, by positivity, fun L δ hL F G M hS hM => ?_⟩
  have hM0 : 0 ≤ M := le_trans (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)) hM
  have hE := Est.mono (hap F G hS 2 le_rfl) (mul_le_mul_of_nonneg_left hM hC)
  have hDo := hS.1
  rw [hf2] at hDo
  have hle := box_le_strip (ρ := 1) le_rfl
  have hBm := measurableSet_box 1 1
  have hcs : box 1 1 ⊆ closedStrip := fun p hp => ⟨hp.1.1.le, hp.2.1.le, by linarith [hp.2.2, Real.pi_gt_three]⟩
  have hF1 : ∀ p ∈ box 1 1, |F p| ≤ √(C * M) := fun p hp => (hE.c0 p hp).trans (mul_le_of_le_one_right (Real.sqrt_nonneg _)
    (Real.rpow_le_one (mul_pos hp.1.1 hp.2.1).le (by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]) (by norm_num)))
  have hFm : AEStronglyMeasurable F (volume.restrict (box 1 1)) := (hDo.cont.mono hcs).aestronglyMeasurable hBm
  have hG : MemLp G 2 (volume.restrict (box 1 1)) := hDo.img.mono_measure hle
  have hmem : ∀ᵐ p ∂volume.restrict (box 1 1), p ∈ box 1 1 := ae_restrict_mem hBm
  have hFL : MemLp F 2 (volume.restrict (box 1 1)) := MemLp.of_bound hFm (√(C * M)) (hmem.mono fun p hp => by rw [Real.norm_eq_abs]; exact hF1 p hp)
  set g : ℝ × ℝ → ℝ := fun p => 1 / 2 * G p - (V m n p / 2 + κ * cw p) * F p with hg
  have hgL : MemLp g 2 (volume.restrict (box 1 1)) := (hG.const_mul (1 / 2)).sub
    (memLp_two_of_bound hFL (by unfold V; fun_prop) (hmem.mono fun p hp => hpot p hp))
  have h1 := corner m hL (h := mix m n F G) (g := g) (F := F) (hDo.int 1 1 zero_le_one ⟨zero_le_one, by linarith [Real.pi_gt_three]⟩)
    (fun p hp => hDo.eq p.1 p.2 hp.1.1.le ⟨hp.2.1.le, by linarith [hp.2.2, Real.pi_gt_three]⟩) hgL
    (.of_forall fun p => by simp only [hg, mix]; ring) (Real.sqrt_nonneg (C * M)) fun p hp => hE.c0 p hp
  refine h1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (sC_nonneg hL.d0) (Real.exp_pos _).le)))
  rw [Real.sq_sqrt (by positivity)]
  have i1 : IntegrableOn (fun p => G p ^ 2) (box 1 1) := hG.integrable_sq
  have hfin : volume (box 1 1) = 1 := by rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc]; simp
  have h2 : ∫ p in box 1 1, g p ^ 2 ≤ 1 / 2 * M + 2 * D ^ 2 * (C * M) := by
    have i2 : IntegrableOn (fun _ : ℝ × ℝ => 2 * D ^ 2 * (C * M)) (box 1 1) := integrableOn_const (by rw [hfin]; exact ENNReal.one_ne_top)
    refine (integral_mono_ae hgL.integrable_sq ((i1.const_mul (1 / 2)).add i2) (hmem.mono fun p hp => ?_)).trans ?_
    · have a1 : ((V m n p / 2 + κ * cw p) * F p) ^ 2 ≤ D ^ 2 * (C * M) := by
        rw [mul_pow, ← sq_abs, ← sq_abs (F p), ← Real.sq_sqrt (show 0 ≤ C * M by positivity)]
        exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hpot p hp) 2) (pow_le_pow_left₀ (abs_nonneg _) (hF1 p hp) 2) (sq_nonneg _) (sq_nonneg _)
      change g p ^ 2 ≤ 1 / 2 * G p ^ 2 + 2 * D ^ 2 * (C * M)
      simp only [hg]
      nlinarith [sq_nonneg (1 / 2 * G p + (V m n p / 2 + κ * cw p) * F p)]
    · change ∫ p in box 1 1, (1 / 2 * G p ^ 2 + 2 * D ^ 2 * (C * M)) ≤ _
      rw [integral_add (i1.const_mul (1 / 2)) i2, integral_const_mul, setIntegral_const, measureReal_def, hfin, ENNReal.toReal_one, one_smul]
      have a2 : ∫ p in box 1 1, G p ^ 2 ≤ M := by
        refine le_trans ?_ hM
        refine le_trans ?_ (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _))
        exact integral_mono_measure hle (.of_forall fun _ => sq_nonneg _) hDo.img.integrable_sq
      linarith
  linarith

/-- Cauchy-Schwarz, from the inequality of the means. -/
theorem cs_of {X p q : ℝ} (hX : 0 ≤ X) (hp : 0 ≤ p) (hq : 0 ≤ q) (h : ∀ l > 0, X ≤ (l * p + q / l) / 2) : X ^ 2 ≤ p * q := by
  rcases hX.eq_or_lt with h0 | hX0
  · rw [← h0]; simpa using mul_nonneg hp hq
  rcases hp.eq_or_lt with h0 | hp0
  · have := h (q / X + 1) (by positivity)
    rw [← h0, mul_zero, zero_add] at this
    have h3 : q / (q / X + 1) ≤ X := by rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith
    linarith
  · have := h (X / p) (by positivity)
    have e : (X / p * p + q / (X / p)) / 2 = (X + p * q / X) / 2 := by field_simp
    rw [e] at this
    have h3 : X ≤ p * q / X := by linarith
    rw [le_div_iff₀ hX0] at h3; linarith

/-- The integral of the potential of the corner. -/
theorem cw_int {s : ℝ} (hs : 0 < s) : (IntegrableOn (fun t => cw (s, t)) (Ioc 0 1)) ∧ ∫ t in Ioc (0 : ℝ) 1, cw (s, t) ≤ 1 / (2 * s) := by
  have hpos : ∀ t : ℝ, 0 < s ^ 2 + t ^ 2 := fun t => by positivity
  have hc : Continuous fun t : ℝ => cw (s, t) := by
    unfold cw; exact Continuous.div (by fun_prop) (by fun_prop) fun t => (pow_pos (hpos t) 2).ne'
  refine ⟨hc.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self, ?_⟩
  have hd : ∀ t, HasDerivAt (fun t : ℝ => -(s / 2) * (s ^ 2 + t ^ 2)⁻¹) (cw (s, t)) t := fun t => by
    have h1 : HasDerivAt (fun t : ℝ => s ^ 2 + t ^ 2) (2 * t) t := by simpa using (hasDerivAt_pow 2 t).const_add (s ^ 2)
    refine ((h1.inv (hpos t).ne').const_mul (-(s / 2))).congr_deriv ?_
    simp only [cw]; ring
  rw [← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable _ _)]
  have h2 : 0 ≤ s / 2 * (s ^ 2 + 1 ^ 2)⁻¹ := by positivity
  have h3 : s / 2 * (s ^ 2 + 0 ^ 2)⁻¹ = 1 / (2 * s) := by field_simp; ring
  linarith

/-- One corner. -/
theorem corner_slice {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) {L K : ℝ} (hL : 0 ≤ L)
    (hK : ∫⁻ p in box 1 1, ENNReal.ofReal (oq L p * F p ^ 2) ≤ ENNReal.ofReal K) :
    ∫⁻ s in Ioo 0 (Real.exp (-L)), ENNReal.ofReal ((∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |F (s, t)|) ^ 2) ≤ ENNReal.ofReal K := by
  have h1 : Real.exp (-L) ≤ 1 := by rw [← Real.exp_zero]; exact Real.exp_le_exp.2 (by linarith)
  have hcs : box 1 1 ⊆ closedStrip := fun p hp => ⟨hp.1.1.le, hp.2.1.le, by linarith [hp.2.2, Real.pi_gt_three]⟩
  have hBm := measurableSet_box 1 1
  have hsub : Ioo 0 (Real.exp (-L)) ×ˢ Ioc (0 : ℝ) 1 ⊆ box 1 1 := fun p hp => ⟨⟨hp.1.1, hp.1.2.le.trans h1⟩, hp.2⟩
  have hsl : ∀ s ∈ Ioo 0 (Real.exp (-L)), ENNReal.ofReal ((∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |F (s, t)|) ^ 2) ≤
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (oq L (s, t) * F (s, t) ^ 2) := fun s hs => by
    have hs0 : 0 < s := hs.1
    obtain ⟨c1, c2⟩ := cw_int hs0
    have cF : ContinuousOn (fun t => F (s, t)) (Icc 0 1) := hF.comp (by fun_prop) fun t ht => ⟨hs0.le, ht.1, by linarith [ht.2, Real.pi_gt_three]⟩
    have ccw : ContinuousOn (fun t : ℝ => cw (s, t)) (Icc 0 1) := by
      unfold cw; exact ContinuousOn.div (by fun_prop) (by fun_prop) fun t _ => (by positivity : 0 < (s ^ 2 + t ^ 2) ^ 2).ne'
    have i1 : IntegrableOn (fun t => cw (s, t) * |F (s, t)|) (Ioc 0 1) := (ccw.mul cF.abs).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have i2 : IntegrableOn (fun t => cw (s, t) * F (s, t) ^ 2) (Ioc 0 1) := (ccw.mul (cF.pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have cp : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ cw (s, t) := fun t ht => cw_nonneg hs0.le ht.1.le
    have n1 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, cw (s, t) := setIntegral_nonneg measurableSet_Ioc cp
    have n2 : 0 ≤ ∫ t in Ioc (0 : ℝ) 1, cw (s, t) * F (s, t) ^ 2 := setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (cp t ht) (sq_nonneg _)
    have key := cs_of (X := ∫ t in Ioc (0 : ℝ) 1, cw (s, t) * |F (s, t)|) (setIntegral_nonneg measurableSet_Ioc fun t ht => mul_nonneg (cp t ht) (abs_nonneg _)) n1 n2 fun l hl => by
      rw [← integral_const_mul, ← integral_div, ← integral_add (c1.const_mul l) (i2.div_const l), ← integral_div]
      refine setIntegral_mono_on i1 (((c1.const_mul l).add (i2.div_const l)).div_const 2) measurableSet_Ioc fun t ht => ?_
      have e : (l * cw (s, t) + cw (s, t) * F (s, t) ^ 2 / l) / 2 - cw (s, t) * |F (s, t)| = cw (s, t) * (l - |F (s, t)|) ^ 2 / (2 * l) := by
        rw [← sq_abs (F (s, t))]; field_simp; ring
      have : 0 ≤ cw (s, t) * (l - |F (s, t)|) ^ 2 / (2 * l) := div_nonneg (mul_nonneg (cp t ht) (sq_nonneg _)) (by positivity)
      linarith
    have e3 : ∀ t ∈ Ioc (0 : ℝ) 1, oq L (s, t) * F (s, t) ^ 2 = 1 / s * (cw (s, t) * F (s, t) ^ 2) := fun t _ => by
      rw [oq, ite_eq_left (show (s, t).1 < Real.exp (-L) from hs.2)]; ring
    rw [setLIntegral_congr_fun (g := fun t => ENNReal.ofReal (1 / s * (cw (s, t) * F (s, t) ^ 2))) measurableSet_Ioc fun t ht => by simp only [e3 t ht],
      ← ofReal_integral_eq_lintegral_ofReal (i2.const_mul (1 / s)) ((ae_restrict_mem measurableSet_Ioc).mono fun t ht => mul_nonneg (by positivity) (mul_nonneg (cp t ht) (sq_nonneg _))),
      integral_const_mul]
    refine ENNReal.ofReal_le_ofReal (key.trans (mul_le_mul_of_nonneg_right (c2.trans ?_) n2))
    exact one_div_le_one_div_of_le hs0 (by linarith)
  refine (setLIntegral_mono' measurableSet_Ioo hsl).trans (le_trans ?_ hK)
  refine le_trans (le_of_eq ?_) (lintegral_mono_set hsub)
  have hm : AEMeasurable (fun p => ENNReal.ofReal (oq L p * F p ^ 2)) (volume.restrict (Ioo 0 (Real.exp (-L)) ×ˢ Ioc (0 : ℝ) 1)) := by
    have : AEMeasurable F (volume.restrict (Ioo 0 (Real.exp (-L)) ×ˢ Ioc (0 : ℝ) 1)) :=
      ((hF.mono (hsub.trans hcs)).aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioc)).aemeasurable
    exact ((oq_meas L).aemeasurable.mul (this.pow_const 2)).ennreal_ofReal
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hm ⊢
  exact (lintegral_prod _ hm).symm

end PrescribedMean.LeftSharpMean
