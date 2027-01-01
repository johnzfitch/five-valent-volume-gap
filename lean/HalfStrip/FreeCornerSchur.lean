/-
Hilbert's inequality for the kernel `1/√(a² + y²)` in the form that the free corner needs, and the bound of the `t` derivative of the
solution of the model equation (the estimates in Lemma 4.1 of `patterns.tex`).
-/
import HalfStrip.FreeCornerFubini
import HalfStrip.LocalSlice

namespace HalfStrip.FreeCorner

open MeasureTheory Set HalfStrip.Corner
open scoped ENNReal

/-- The kernel `1/√(a² + y²)`. -/
noncomputable def hk (a y : ℝ) : ℝ≥0∞ := ENNReal.ofReal ((a ^ 2 + y ^ 2) ^ (-(1 / 2) : ℝ))

@[fun_prop]
theorem measurable_hk {α : Type*} [MeasurableSpace α] {f g : α → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun x => hk (f x) (g x) := by unfold hk; fun_prop

theorem hk_comm (a y : ℝ) : hk a y = hk y a := by rw [hk, hk, add_comm]

/-- The weight `1/√a`. -/
noncomputable def wk (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ (-(1 / 2) : ℝ))

@[fun_prop]
theorem measurable_wk {α : Type*} [MeasurableSpace α] {f : α → ℝ} (hf : Measurable f) : Measurable fun x => wk (f x) := by unfold wk; fun_prop

theorem wk_ne {a : ℝ} (ha : 0 < a) : wk a ≠ 0 ∧ wk a ≠ ⊤ := ⟨by simpa [wk] using by positivity, ENNReal.ofReal_ne_top⟩

theorem hk_ne {a y : ℝ} (ha : 0 < a) : hk a y ≠ 0 ∧ hk a y ≠ ⊤ := ⟨by simpa [hk] using by positivity, ENNReal.ofReal_ne_top⟩

theorem lintegral_hk_wk {y : ℝ} (hy : 0 < y) : ∫⁻ a in Ioi 0, hk a y * wk a ≤ 4 * wk y := by
  have hi : ∀ x : ℝ, 0 < x → (x ^ 2) ^ (-(1 / 2) : ℝ) = x ^ (-1 : ℝ) := fun x hx => by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_mul hx.le]; norm_num
  have a1 : ∫⁻ a in Ioc 0 y, hk a y * wk a ≤ 2 * wk y := by
    calc _ ≤ ∫⁻ a in Ioc 0 y, ENNReal.ofReal (y ^ (-1 : ℝ)) * ENNReal.ofReal (a ^ (-(1 / 2) : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioc fun a ha => ?_
          have ha0 : 0 < a := ha.1
          rw [hk, wk, ← hi y hy]
          gcongr ENNReal.ofReal ?_ * _
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
      _ = _ := by
          rw [lintegral_const_mul _ (by fun_prop), lintegral_Ioc_inv_sqrt hy.le, wk, ← ENNReal.ofReal_mul (by positivity),
            show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num), mul_left_comm, ← Real.rpow_add hy]
          norm_num
  have a2 : ∫⁻ a in Ioi y, hk a y * wk a ≤ 2 * wk y := by
    calc _ ≤ ∫⁻ a in Ioi y, ENNReal.ofReal (a ^ (-(3 / 2) : ℝ)) := by
          refine setLIntegral_mono' measurableSet_Ioi fun a ha => ?_
          have ha0 : 0 < a := hy.trans ha
          rw [hk, wk, ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have : a ^ (-(3 / 2) : ℝ) = (a ^ 2) ^ (-(1 / 2) : ℝ) * a ^ (-(1 / 2) : ℝ) := by
            rw [hi a ha0, ← Real.rpow_add ha0]; norm_num
          rw [this]
          gcongr ?_ * _
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith) (by norm_num)
      _ = _ := by
          rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hy)
            ((ae_restrict_mem measurableSet_Ioi).mono fun x hx => Real.rpow_nonneg (hy.trans hx).le _), integral_Ioi_rpow_of_lt (by norm_num) hy,
            wk, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          norm_num
          ring
  rw [← Ioc_union_Ioi_eq_Ioi hy.le]
  refine (lintegral_union_le _ _ _).trans ((add_le_add a1 a2).trans_eq ?_)
  rw [← add_mul]; norm_num

/-- Hilbert's inequality: Schur's test with the weight `1/√a`. -/
theorem lintegral_hilbert {S T : ℝ} {f : ℝ × ℝ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict (box S T))) :
    ∫⁻ y in Ioi 0, (∫⁻ q in box S T, f q * hk q.1 y) ^ 2 ≤ 16 * ENNReal.ofReal T * ∫⁻ q in box S T, f q ^ 2 := by
  set μ := volume.restrict (box S T) with hμ
  have hmem : ∀ᵐ q ∂μ, q ∈ box S T := ae_restrict_mem (measurableSet_box S T)
  have h1 : ∀ y ∈ Ioi (0 : ℝ), (∫⁻ q, f q * hk q.1 y ∂μ) ^ 2 ≤
      4 * ENNReal.ofReal T * ∫⁻ q, wk y * (f q ^ 2 * (hk q.1 y / wk q.1)) ∂μ := fun y hy => by
    have b1 := sq_lintegral_le (ν := μ) (f := fun q => f q * hk q.1 y) (w := fun q => hk q.1 y * wk q.1)
      (hf.mul (by fun_prop)) (by fun_prop) (hmem.mono fun q hq =>
        ⟨mul_ne_zero (hk_ne hq.1.1).1 (wk_ne hq.1.1).1, ENNReal.mul_ne_top (hk_ne hq.1.1).2 (wk_ne hq.1.1).2⟩)
    have b2 : ∫⁻ q, hk q.1 y * wk q.1 ∂μ ≤ 4 * wk y * ENNReal.ofReal T := by
      have := lintegral_prod_mul (μ := volume.restrict (Ioc 0 S)) (ν := volume.restrict (Ioc 0 T)) (f := fun a => hk a y * wk a)
        (g := fun _ => 1) (by fun_prop) (by fun_prop)
      simp only [mul_one] at this
      rw [hμ, restrict_box_eq, this, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero]
      gcongr
      exact (lintegral_mono_set Ioc_subset_Ioi_self).trans (lintegral_hk_wk hy)
    have b3 : ∫⁻ q, (f q * hk q.1 y) ^ 2 / (hk q.1 y * wk q.1) ∂μ = ∫⁻ q, f q ^ 2 * (hk q.1 y / wk q.1) ∂μ := by
      refine lintegral_congr_ae (hmem.mono fun q hq => ?_)
      simp only
      rw [mul_pow, mul_div_assoc, sq (hk q.1 y), ENNReal.mul_div_mul_left _ _ (hk_ne hq.1.1).1 (hk_ne hq.1.1).2]
    rw [lintegral_const_mul' _ _ (wk_ne hy).2]
    calc _ ≤ 4 * wk y * ENNReal.ofReal T * ∫⁻ q, f q ^ 2 * (hk q.1 y / wk q.1) ∂μ := b1.trans (by rw [b3]; gcongr)
      _ = _ := by ring
  have hfm : AEMeasurable (Function.uncurry fun (y : ℝ) (q : ℝ × ℝ) => wk y * (f q ^ 2 * (hk q.1 y / wk q.1))) ((volume.restrict (Ioi 0)).prod μ) := by
    have h2 : AEMeasurable (fun x : ℝ × (ℝ × ℝ) => f x.2) ((volume.restrict (Ioi 0)).prod μ) :=
      hf.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
    exact (by fun_prop : Measurable fun x : ℝ × (ℝ × ℝ) => wk x.1).aemeasurable.mul ((h2.pow_const 2).mul
      ((by fun_prop : Measurable fun x : ℝ × (ℝ × ℝ) => hk x.2.1 x.1).div (by fun_prop : Measurable fun x : ℝ × (ℝ × ℝ) => wk x.2.1)).aemeasurable)
  refine (setLIntegral_mono' measurableSet_Ioi h1).trans ?_
  rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top), lintegral_lintegral_swap hfm]
  have h3 : ∫⁻ q, (∫⁻ y in Ioi (0 : ℝ), wk y * (f q ^ 2 * (hk q.1 y / wk q.1))) ∂μ ≤ ∫⁻ q, 4 * f q ^ 2 ∂μ := by
    refine lintegral_mono_ae (hmem.mono fun q hq => ?_)
    have e : ∀ y, wk y * (f q ^ 2 * (hk q.1 y / wk q.1)) = f q ^ 2 / wk q.1 * (hk y q.1 * wk y) := fun y => by
      rw [hk_comm, div_eq_mul_inv, div_eq_mul_inv]; ring
    simp_rw [e]
    rw [lintegral_const_mul _ (by fun_prop)]
    calc _ ≤ f q ^ 2 / wk q.1 * (4 * wk q.1) := by gcongr; exact lintegral_hk_wk hq.1.1
      _ = 4 * (f q ^ 2 / wk q.1 * wk q.1) := by ring
      _ = _ := by rw [ENNReal.div_mul_cancel (wk_ne hq.1.1).1 (wk_ne hq.1.1).2]
  rw [lintegral_const_mul' _ _ (by simp)] at h3
  calc _ ≤ 4 * ENNReal.ofReal T * (4 * ∫⁻ q, f q ^ 2 ∂μ) := by gcongr
    _ = _ := by ring

/-- The integral of the model of the potential from the point `a` on. -/
theorem lintegral_cw_le {a y : ℝ} (ha : 0 < a) (hy : 0 < y) : ∫⁻ x in Ioi a, ENNReal.ofReal (cw (x, y)) ≤ hk a y := by
  have h1 := lintegral_Ioi_model (a := 1) ha (sq_nonneg y) one_pos
  have e : ∀ x ∈ Ioi a, ENNReal.ofReal (cw (x, y)) = ENNReal.ofReal y * ENNReal.ofReal (x * (x ^ 2 + y ^ 2) ^ (-1 - 1 : ℝ)) := fun x hx => by
    have hx0 : 0 < x := ha.trans hx
    rw [← ENNReal.ofReal_mul hy.le, cw, show (-1 - 1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity), Real.rpow_natCast]
    congr 1; simp only; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi e, lintegral_const_mul _ (by fun_prop), h1, ← ENNReal.ofReal_mul hy.le, hk]
  refine ENNReal.ofReal_le_ofReal ?_
  set R := a ^ 2 + y ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have h2 : y ≤ R ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 : R ^ (-(1 / 2) : ℝ) = R ^ (1 / 2 : ℝ) * R ^ (-1 : ℝ) := by rw [← Real.rpow_add hR0]; norm_num
  rw [h3]
  have h4 : 0 ≤ R ^ (-1 : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_right h2 h4, mul_nonneg hy.le h4]

end HalfStrip.FreeCorner
