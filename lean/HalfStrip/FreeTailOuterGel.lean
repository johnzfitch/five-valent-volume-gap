/-
The outer part of a tail, 24: the functions `g`, `e`, `l` of the pairings, in the weighted spaces.
-/
import HalfStrip.FreeTailOuterFam

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

variable {c lam U₀ δ : ℝ} {f k : ℝ × ℝ → ℝ} {Ψ : ℝ × ℝ → ℝ}

theorem T0_sq (h : Tst c Ψ) {a : ℝ → ℝ} (ha : Measurable a) :
    ∫⁻ v in Ioo (-c) c, T0 Ψ v ^ 2 * ENNReal.ofReal (a v) = ∫⁻ p in band c, ENNReal.ofReal (Ψ p ^ 2 * a p.2) := by
  have hm := h.cd.continuous.measurable
  rw [band_measure, lintegral_prod_symm' _ (by fun_prop)]
  congr 1; ext v
  have : Measurable (sl Ψ v) := (h.bdd v).meas
  rw [T0, rpow_half_sq, ← lintegral_mul_const _ (by fun_prop)]
  congr 1; ext U
  rw [enorm_sq, sl, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (sq_nonneg _)]

theorem T1_sq (h : Tst c Ψ) {a : ℝ → ℝ} (ha : Measurable a) :
    ∫⁻ v in Ioo (-c) c, T1 Ψ v ^ 2 * ENNReal.ofReal (a v) = ∫⁻ p in band c, ENNReal.ofReal (Ψ p ^ 2 * (bra p.1 * a p.2)) := by
  have hm := h.cd.continuous.measurable
  have hb := continuous_bra.measurable
  rw [band_measure, lintegral_prod_symm' _ (by fun_prop)]
  congr 1; ext v
  have : Measurable (sl Ψ v) := (h.bdd v).meas
  rw [T1, rpow_half_sq, ← lintegral_mul_const _ (by fun_prop)]
  congr 1; ext U
  rw [enorm_sq, sl, Complex.norm_real, Real.norm_eq_abs, sq_abs, ← ENNReal.ofReal_mul (bra_pos U).le, ← ENNReal.ofReal_mul (mul_nonneg (bra_pos U).le (sq_nonneg _))]
  congr 1; ring

theorem Nk_sq_int (ht : IsTail c lam U₀ f k) : ∫⁻ v in Ioo (-c) c, Nk k v ^ 2 * ENNReal.ofReal (wall c v) < ⊤ := by
  have hk := ht.meas'
  have hb := continuous_bra.measurable
  have hw := measurable_wall c
  refine lt_of_eq_of_lt ?_ ht.normk
  rw [band_measure, lintegral_prod_symm' _ (by fun_prop)]
  congr 1; ext v
  rw [Nk, rpow_half_sq, ← lintegral_mul_const _ (by fun_prop)]
  congr 1; ext U
  rw [← ENNReal.ofReal_mul (mul_nonneg (bra_pos U).le (sq_nonneg _))]; congr 1
  ring

theorem half_ne {X : ℝ≥0∞} (h : X < ⊤) : X ^ (1 / 2 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) h.ne

theorem exists_fun (hc : 0 < c) (hU : 1 ≤ U₀) (hδ : 0 < δ) (ht : IsTail c lam U₀ f k) : ∃ g e l : ℝ × ℝ → ℝ, Measurable g ∧ Measurable e ∧ Measurable l ∧
    ∫⁻ p in band c, ENNReal.ofReal (g p ^ 2 / wall c p.2) < ⊤ ∧ ∫⁻ p in band c, ENNReal.ofReal (e p ^ 2 * wall c p.2 / bra p.1) < ⊤ ∧
    ∫⁻ p in band c, ENNReal.ofReal (l p ^ 2 * wall c p.2) < ⊤ ∧
    ∀ Ψ, Tst c Ψ → Integrable (fun p => g p * Ψ p) (volume.restrict (band c)) ∧ Integrable (fun p => e p * Ψ p) (volume.restrict (band c)) ∧
      Integrable (fun p => l p * Ψ p) (volume.restrict (band c)) ∧ Pr c δ f Ψ = ∫ p in band c, g p * Ψ p ∧ Pr c δ k Ψ = ∫ p in band c, l p * Ψ p ∧
      ∫ p in band c, g p * dV Ψ p = -∫ p in band c, e p * Ψ p ∧ ∫ p in band c, g p * ZT lam Ψ p = ∫ p in band c, l p * Ψ p := by
  obtain ⟨C, hC, P⟩ := outer_pairing hc hU hδ ht
  have hw := measurable_wall c
  have hb := continuous_bra.measurable
  have wp : ∀ p ∈ band c, 0 < wall c p.2 := fun p hp => wall_pos hp.2
  have mN := measurable_Nk ht.meas'
  -- the integrability of the test functions with the three weights
  have f1 : ∀ Ψ, Tst c Ψ → ∫⁻ p in band c, ENNReal.ofReal (Ψ p ^ 2 * (wall c p.2)⁻¹) < ⊤ := fun Ψ hΨ => by
    refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_band c) fun p hp => ENNReal.ofReal_le_ofReal ?_) (hΨ.int_sq hc)
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (inv_pos.mpr (wp p hp)).le (one_le_bra _)) (sq_nonneg _)
  have f0 : ∀ Ψ, Tst c Ψ → ∫⁻ p in band c, ENNReal.ofReal (Ψ p ^ 2 * wall c p.2) < ⊤ := fun Ψ hΨ => by
    have : ∫⁻ p in band c, ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (Ψ p ^ 2 * (wall c p.2)⁻¹) < ⊤ := by
      rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_lt_top (by simp) (f1 Ψ hΨ)
    refine lt_of_le_of_lt (setLIntegral_mono' (measurableSet_band c) fun p hp => ?_) this
    rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := wp p hp
    have h2 : wall c p.2 ≤ c ^ 2 * (wall c p.2)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ h1, ← sq]; exact pow_le_pow_left₀ h1.le (wall_le hc _) 2
    calc _ ≤ Ψ p ^ 2 * (c ^ 2 * (wall c p.2)⁻¹) := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
      _ = _ := by ring
  -- the function `g`
  obtain ⟨Nf, hNf⟩ := Pr_linear hδ fun Ψ hΨ => (P Ψ hΨ).1
  obtain ⟨g, mg, ng, rg⟩ := riesz (c := c) (om := fun p => wall c p.2) (by fun_prop) wp f0 Nf (C := C * (∫⁻ v in Ioo (-c) c, ENNReal.ofReal (wall c v)⁻¹) ^ (1 / 2 : ℝ))
    (ENNReal.mul_ne_top hC (half_ne (wall_inv_int hc))) (fun Ψ => by
      rw [hNf]
      refine (Pr_enorm _ _).trans ((P Ψ Ψ.2).2.2.1.trans ?_)
      rw [mul_assoc, ← T0_sq Ψ.2 hw]
      refine mul_le_mul_right ?_ _
      have := cs_wall (c := c) (F := T0 (Ψ : ℝ × ℝ → ℝ)) (G := fun _ => 1) (Tst.meas_T0 Ψ.2) measurable_const
      simp only [mul_one, one_pow, one_mul] at this
      rwa [mul_comm] at this)
  -- the function `l`
  obtain ⟨Nl, hNl⟩ := Pr_linear hδ fun Ψ hΨ => (P Ψ hΨ).2.1
  obtain ⟨l, ml, nl, rl⟩ := riesz (c := c) (om := fun p => (wall c p.2)⁻¹) (by fun_prop) (fun p hp => inv_pos.mpr (wp p hp)) f1 Nl
    (C := C * (∫⁻ v in Ioo (-c) c, Nk k v ^ 2 * ENNReal.ofReal (wall c v)) ^ (1 / 2 : ℝ))
    (ENNReal.mul_ne_top hC (half_ne (Nk_sq_int ht))) (fun Ψ => by
      rw [hNl]
      refine (Pr_enorm _ _).trans ((P Ψ Ψ.2).2.2.2.2.2.trans ?_)
      rw [mul_assoc, ← T0_sq Ψ.2 (a := fun v => (wall c v)⁻¹) (by fun_prop)]
      exact mul_le_mul_right (cs_wall mN (Tst.meas_T0 Ψ.2)) _)
  -- the function `e`
  let D : TT c →ₗ[ℝ] TT c :=
    { toFun := fun Ψ => ⟨dV (Ψ : ℝ × ℝ → ℝ), Tst.dV Ψ.2⟩
      map_add' := fun Ψ Θ => by
        ext p
        have h1 : DifferentiableAt ℝ (Ψ : ℝ × ℝ → ℝ) p := (Tst.cd Ψ.2).differentiable (by simp) p
        have h2 : DifferentiableAt ℝ (Θ : ℝ × ℝ → ℝ) p := (Tst.cd Θ.2).differentiable (by simp) p
        simp only [Submodule.coe_add, Pi.add_apply, dV]
        rw [fderiv_add h1 h2]; rfl
      map_smul' := fun a Ψ => by
        ext p
        have h1 : DifferentiableAt ℝ (Ψ : ℝ × ℝ → ℝ) p := (Tst.cd Ψ.2).differentiable (by simp) p
        simp only [Submodule.coe_smul, Pi.smul_apply, dV, RingHom.id_apply]
        rw [fderiv_const_smul h1]; rfl }
  have hNe : ∀ Ψ : TT c, (Nf.comp D) Ψ = Pr c δ f (dV (Ψ : ℝ × ℝ → ℝ)) := fun Ψ => hNf _
  have f2 : ∫⁻ v in Ioo (-c) c, (1 + Nk k v) ^ 2 * ENNReal.ofReal (wall c v) < ⊤ := by
    have h1 : ∀ v, (1 + Nk k v) ^ 2 * ENNReal.ofReal (wall c v) ≤ 4 * ENNReal.ofReal (wall c v) + 4 * (Nk k v ^ 2 * ENNReal.ofReal (wall c v)) := by
      intro v
      have : (1 + Nk k v) ^ 2 ≤ 4 + 4 * Nk k v ^ 2 := by
        rcases le_total (Nk k v) 1 with h | h
        · calc _ ≤ (1 + 1 : ℝ≥0∞) ^ 2 := by gcongr
            _ = 4 := by norm_num
            _ ≤ _ := le_self_add
        · calc _ ≤ (Nk k v + Nk k v) ^ 2 := by gcongr
            _ = 4 * Nk k v ^ 2 := by ring
            _ ≤ _ := le_add_self
      calc _ ≤ (4 + 4 * Nk k v ^ 2) * ENNReal.ofReal (wall c v) := mul_le_mul_left this _
        _ = _ := by ring
    refine (lintegral_mono h1).trans_lt ?_
    rw [lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ (by simp), lintegral_const_mul' _ _ (by simp)]
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by simp) (wall_int hc), ENNReal.mul_lt_top (by simp) (Nk_sq_int ht)⟩
  obtain ⟨e, me, ne, re⟩ := riesz (c := c) (om := fun p => bra p.1 * (wall c p.2)⁻¹) (by fun_prop) (fun p hp => mul_pos (bra_pos _) (inv_pos.mpr (wp p hp)))
    (fun Ψ hΨ => hΨ.int_sq hc) (Nf.comp D) (C := C * (∫⁻ v in Ioo (-c) c, (1 + Nk k v) ^ 2 * ENNReal.ofReal (wall c v)) ^ (1 / 2 : ℝ))
    (ENNReal.mul_ne_top hC (half_ne f2)) (fun Ψ => by
      rw [hNe]
      refine (Pr_enorm _ _).trans ((P Ψ Ψ.2).2.2.2.1.trans ?_)
      rw [mul_assoc, ← T1_sq Ψ.2 (a := fun v => (wall c v)⁻¹) (by fun_prop)]
      exact mul_le_mul_right (cs_wall (F := fun v => 1 + Nk k v) (by fun_prop) (Tst.meas_T1 Ψ.2)) _)
  refine ⟨g, fun p => -e p, l, mg, me.neg, ml, ng, ?_, ?_, fun Ψ hΨ => ?_⟩
  · refine lt_of_eq_of_lt ?_ ne
    congr 1; ext p; congr 1
    rw [neg_sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv, inv_inv]; ring
  · refine lt_of_eq_of_lt ?_ nl
    congr 1; ext p; congr 1
    rw [div_eq_mul_inv, inv_inv]
  · have a1 := rg ⟨Ψ, hΨ⟩
    have a2 := re ⟨Ψ, hΨ⟩
    have a3 := rl ⟨Ψ, hΨ⟩
    have a4 := rg ⟨dV Ψ, hΨ.dV⟩
    have a5 := rg ⟨ZT lam Ψ, hΨ.ZT⟩
    rw [hNf] at a1 a4 a5
    rw [hNe] at a2
    rw [hNl] at a3
    refine ⟨a1.1, a2.1.neg.congr (ae_of_all _ fun p => (neg_mul _ _).symm), a3.1, a1.2, a3.2, ?_, ?_⟩
    · simp only [neg_mul]; rw [integral_neg, neg_neg]; exact a4.2.symm.trans a2.2
    · have : Pr c δ f (ZT lam Ψ) = Pr c δ k Ψ := by rw [Pr, Pr, (P Ψ hΨ).2.2.2.2.1]
      exact a5.2.symm.trans (this.trans a3.2)

end HalfStrip.FreeTail.Outer
