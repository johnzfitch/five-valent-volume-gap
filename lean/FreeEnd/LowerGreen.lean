/-
The lower bound of `form_limit`, part 14: Green's formula between the two ends. The image tested with the derivative of a mode gives the
coefficient of the mode, two boundary terms and a small error.
-/
import FreeEnd.LowerMass
import FreeEnd.LowerSum
import FreeEnd.LowerTrace

namespace FreeEnd.Lower.Green

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Upper FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy FreeEnd.Lower.Sum

variable {m dn : ℕ} {lam : ℤ} {X c : ℝ} {F : ℝ × ℝ → ℝ}

theorem hasDerivAt_md' (l : Prop) (k x : ℝ) : HasDerivAt (md' l k) (-((Real.pi * k) ^ 2 * md l k x)) x := by
  have h : HasDerivAt (fun x => Real.pi * k * x) (Real.pi * k * 1) x := (hasDerivAt_id x).const_mul _
  unfold md md'
  split_ifs
  · exact ((h.sin.const_mul (Real.pi * k)).neg).congr_deriv (by ring)
  · exact (h.cos.const_mul (Real.pi * k)).congr_deriv (by ring)

theorem abs_md'_le (l : Prop) (k x : ℝ) : |md' l k x| ≤ |Real.pi * k| := by
  unfold md'; split_ifs
  · rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  · rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

/-- The test function of a mode. -/
noncomputable def psi (l : Prop) (k : ℝ) (R : ℕ) (b T : ℝ) (p : ℝ × ℝ) : ℝ := md' l k ((p.1 - b) / (T - b)) * Real.cos (R / 2 * p.2)

theorem continuous_psi (l : Prop) (k : ℝ) (R : ℕ) (b T : ℝ) : Continuous (psi l k R b T) := by
  have := continuous_md' l k
  unfold psi; fun_prop

theorem abs_psi_le (l : Prop) (k : ℝ) (R : ℕ) (b T : ℝ) (p : ℝ × ℝ) : |psi l k R b T p| ≤ |Real.pi * k| := by
  rw [psi, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans (abs_md'_le _ _ _)

/-- A double integral over a rectangle. -/
theorem iter {f : ℝ × ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) : IntegrableOn f (Ioc a b ×ˢ Ioo 0 Real.pi) ∧
    ∫ p in Ioc a b ×ˢ Ioo 0 Real.pi, f p = ∫ s in a..b, ∫ t in (0 : ℝ)..Real.pi, f (s, t) := by
  have hi : IntegrableOn f (Ioc a b ×ˢ Ioo 0 Real.pi) :=
    (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioo_subset_Icc_self)
  refine ⟨hi, ?_⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi, intervalIntegral.integral_of_le hab]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => ?_
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo]

/-- The main part. -/
theorem main_part (h : Good m dn lam X c F) {R : ℕ} (hRd : R % 2 = dn % 2) (l : Prop) (k : ℝ) {b T : ℝ} (hb : 0 ≤ b) (hbT : b < T) :
    ∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, 2 * mixed F p * psi l k R b T p = R * (md' l k 1 * mom R (fun t => F (T, t)) - md' l k 0 * mom R (fun t => F (b, t)) +
      (Real.pi * k) ^ 2 * ∫ x in (0 : ℝ)..1, mom R (fun t => F (b + (T - b) * x, t)) * md l k x) := by
  have hF := h.two
  have c1 := mixed_continuous hF
  have c2 := continuous_Ft hF
  have c3 := continuous_psi l k R b T
  have c4 := continuous_md' l k
  have c5 := continuous_md l k
  have hd : 0 < T - b := sub_pos.2 hbT
  set M : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..Real.pi, Ft F (s, t) * Real.cos (R / 2 * t) with hM
  set M' : ℝ → ℝ := fun s => ∫ t in (0 : ℝ)..Real.pi, mixed F (s, t) * Real.cos (R / 2 * t) with hM'
  have dM : ∀ s, HasDerivAt M (M' s) s := fun s =>
    hasDerivAt_param (k := fun p => Ft F p * Real.cos (R / 2 * p.2)) (k' := fun p => mixed F p * Real.cos (R / 2 * p.2)) (by fun_prop) (by fun_prop)
      (fun s t => (hasDerivAt_fst hF s t).mul_const (Real.cos (R / 2 * t))) 0 Real.pi s
  have cM : Continuous M := continuous_iff_continuousAt.2 fun s => (dM s).continuousAt
  have cM' : Continuous M' := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (by fun_prop) _ _
  have e1 : ∀ s, 0 ≤ s → M s = R / 2 * mom R fun t => F (s, t) := fun s hs => h.parts hRd hs
  have dg : ∀ s, HasDerivAt (fun s => md' l k ((s - b) / (T - b))) (-((Real.pi * k) ^ 2 * md l k ((s - b) / (T - b))) * (1 / (T - b))) s := fun s =>
    HasDerivAt.comp (h₂ := md' l k) s (hasDerivAt_md' l k _) (((hasDerivAt_id s).sub_const b).div_const (T - b))
  rw [(iter (by fun_prop) hbT.le).2]
  have e2 : ∀ s, ∫ t in (0 : ℝ)..Real.pi, 2 * mixed F (s, t) * psi l k R b T (s, t) = 2 * (md' l k ((s - b) / (T - b)) * M' s) := fun s => by
    rw [hM', ← mul_assoc, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ => by simp only [psi]; ring
  simp_rw [e2]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun s _ => dg s) (fun s _ => dM s)
    ((by fun_prop : Continuous _).intervalIntegrable _ _) (cM'.intervalIntegrable _ _), div_self hd.ne', sub_self, zero_div, e1 T (hb.trans hbT.le), e1 b hb]
  have e3 : ∫ s in b..T, -((Real.pi * k) ^ 2 * md l k ((s - b) / (T - b))) * (1 / (T - b)) * M s =
      -((Real.pi * k) ^ 2 * (R / 2 * ∫ x in (0 : ℝ)..1, mom R (fun t => F (b + (T - b) * x, t)) * md l k x)) := by
    have h1 := intervalIntegral.mul_integral_comp_mul_add (a := 0) (b := 1)
      (f := fun s => -((Real.pi * k) ^ 2 * md l k ((s - b) / (T - b))) * (1 / (T - b)) * M s) (T - b) b
    rw [mul_zero, zero_add, mul_one, sub_add_cancel] at h1
    rw [← h1, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [uIcc_of_le zero_le_one] at hx
    rw [e1 _ (by nlinarith [mul_nonneg hd.le hx.1]), add_sub_cancel_right, mul_div_cancel_left₀ _ hd.ne', add_comm ((T - b) * x)]
    field_simp
  rw [e3]
  ring

/-- **Green's formula between the ends.** -/
theorem green_mid (m dn : ℕ) (lam : ℤ) (X : ℝ) {R : ℕ} (hRd : R % 2 = dn % 2) (l : Prop) (k : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F →
    ∀ b T, 1 ≤ b → b < T → T ≤ len c → |(∫ p in Ioc b T ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) lam c F p * psi l k R b T p) -
      R * (md' l k 1 * mom R (fun t => F (T, t)) - md' l k 0 * mom R (fun t => F (b, t)) +
        (Real.pi * k) ^ 2 * ∫ x in (0 : ℝ)..1, mom R (fun t => F (b + (T - b) * x, t)) * md l k x)| ≤ C * (Real.exp (-b) + c ^ 2 * Real.exp T) := by
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  set M := √(Real.pi * Z) with hM
  set B := cP m (dn / 2) lam with hB
  have hpi := Real.pi_pos
  have hB0 : 0 ≤ B := cP_nonneg _ _ _
  refine ⟨Real.pi * (B * M * |Real.pi * k|), by positivity, fun c F h b T hb hbT hT => ?_⟩
  have hz := hZ c F h
  have c1 := mixed_continuous h.two
  have c3 := continuous_psi l k R b T
  rw [← main_part h hRd l k (by linarith) hbT]
  have hsub : Ioc b T ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (fun x hx => (by linarith [hx.1] : (0 : ℝ) < x)) subset_rfl
  have hBm : MeasurableSet (Ioc b T ×ˢ Ioo 0 Real.pi) := measurableSet_Ioc.prod measurableSet_Ioo
  have hfin : IsFiniteMeasure (volume.restrict (Ioc b T ×ˢ Ioo 0 Real.pi)) := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo]
    exact ENNReal.mul_lt_top (by simp) (by simp)⟩
  have ig : IntegrableOn (fun p => stripL m (dn / 2) lam c F p * psi l k R b T p) (Ioc b T ×ˢ Ioo 0 Real.pi) := by
    refine Integrable.mul_bdd (c := |Real.pi * k|) ?_ c3.aestronglyMeasurable (.of_forall fun p => abs_psi_le _ _ _ _ _ p)
    exact ((stripL_memLp h.core _ _ _ _).mono_measure (Measure.restrict_mono hsub le_rfl)).integrable (by norm_num)
  have im : IntegrableOn (fun p => 2 * mixed F p * psi l k R b T p) (Ioc b T ×ˢ Ioo 0 Real.pi) := (iter (by fun_prop) hbT.le).1
  rw [← integral_sub ig im]
  have hw : Continuous fun p : ℝ × ℝ => B * M * |Real.pi * k| * (Real.exp (-p.1) + c ^ 2 * Real.exp p.1) := by fun_prop
  obtain ⟨i1, i2⟩ := iter hw hbT.le
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le i1 ?_).trans ?_
  · filter_upwards [ae_restrict_mem hBm] with p hp
    have hp1 : p.1 ∈ Icc 1 (len c + 4) := ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩
    have h1 := h.pot_le hp1 p.2
    have h2 : |F p| ≤ M := by
      refine Real.abs_le_sqrt ?_
      have := P_sq h.two p.1 (Ioo_subset_Icc_self hp.2)
      rw [h.P_eq (by linarith [hp1.1])] at this
      exact this.trans (mul_le_mul hp.2.2.le (hz _ ⟨by linarith [hp1.1], hp1.2⟩) (z_nonneg _) hpi.le)
    have e : stripL m (dn / 2) lam c F p * psi l k R b T p - 2 * mixed F p * psi l k R b T p =
        potential m (dn / 2) lam c p * F p * psi l k R b T p := by simp only [stripL, mixed]; ring
    rw [e, Real.norm_eq_abs, abs_mul, abs_mul]
    calc _ ≤ B * (Real.exp (-p.1) + c ^ 2 * Real.exp p.1) * M * |Real.pi * k| :=
          mul_le_mul (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)) (abs_psi_le _ _ _ _ _ p) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  · rw [i2]
    simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have h3 : ∫ x in b..T, (Real.exp (-x) + c ^ 2 * Real.exp x) ≤ Real.exp (-b) + c ^ 2 * Real.exp T := by
      have h4 : ∀ x, HasDerivAt (fun x => -Real.exp (-x) + c ^ 2 * Real.exp x) (Real.exp (-x) + c ^ 2 * Real.exp x) x := fun x => by
        have h5 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-x) * -1) x := (hasDerivAt_neg x).exp
        exact (h5.neg.add ((Real.hasDerivAt_exp x).const_mul (c ^ 2))).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => h4 x) ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      have := Real.exp_pos (-T)
      have : 0 ≤ c ^ 2 * Real.exp b := by positivity
      linarith
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ B * M * |Real.pi * k|)) hpi.le).trans
      (le_of_eq (mul_assoc _ _ _).symm)

end FreeEnd.Lower.Green
