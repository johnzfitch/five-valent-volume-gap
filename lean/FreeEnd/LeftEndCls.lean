/-
The left end, part 18: the class `Sl m n` of the solutions on `(0, ∞) × (0, π)` that are `O((s t)^γ)` at the sides `s = 0` and `t = 0`, `n` real;
nothing is required at `t = π`. Bounds of single and double primitives of functions with the singularity of the potential at the corner.
-/
import FreeEnd.LeftEndFam

namespace FreeEnd.LeftEnd

open Set HalfStrip HalfStrip.Corner MeasureTheory Filter Topology

/-- `∫ s b (s² + b²)^{β - 2} db` over `(0, t)`, `β < 1`. -/
theorem line_int {β s t : ℝ} (hβ : β < 1) (hs : 0 < s) (ht : 0 ≤ t) : IntegrableOn (fun b => s * b * (s ^ 2 + b ^ 2) ^ (β - 2)) (Ioc 0 t) ∧
    ∫ b in Ioc 0 t, s * b * (s ^ 2 + b ^ 2) ^ (β - 2) ≤ s ^ (2 * β - 1) / (2 * (1 - β)) := by
  have hp : ∀ b : ℝ, 0 < s ^ 2 + b ^ 2 := fun b => by positivity
  have hc : Continuous fun b : ℝ => s * b * (s ^ 2 + b ^ 2) ^ (β - 2) :=
    (continuous_const.mul continuous_id).mul ((by fun_prop : Continuous fun b : ℝ => s ^ 2 + b ^ 2).rpow_const fun b => .inl (hp b).ne')
  refine ⟨(hc.integrableOn_Icc).mono_set Ioc_subset_Icc_self, ?_⟩
  have hd : ∀ b : ℝ, HasDerivAt (fun b => s / (2 * (β - 1)) * (s ^ 2 + b ^ 2) ^ (β - 1)) (s * b * (s ^ 2 + b ^ 2) ^ (β - 2)) b := fun b => by
    have h1 : HasDerivAt (fun b : ℝ => s ^ 2 + b ^ 2) (2 * b) b := by simpa using (hasDerivAt_pow 2 b).const_add (s ^ 2)
    have h2 := (h1.rpow_const (p := β - 1) (.inl (hp b).ne')).const_mul (s / (2 * (β - 1)))
    refine h2.congr_deriv ?_
    have : β - 1 ≠ 0 := by linarith
    rw [show β - 1 - 1 = β - 2 by ring]; field_simp
  rw [← intervalIntegral.integral_of_le ht, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun b _ => hd b) (hc.intervalIntegrable _ _)]
  have h3 : s ^ (2 * β - 1) = s * (s ^ 2 + 0 ^ 2) ^ (β - 1) := by
    rw [show s ^ 2 + 0 ^ 2 = s ^ 2 by ring, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs.le]
    nth_rewrite 2 [← Real.rpow_one s]
    rw [← Real.rpow_add hs]; congr 1; push_cast; ring
  have h4 : 0 ≤ (s ^ 2 + t ^ 2) ^ (β - 1) := Real.rpow_nonneg (hp t).le _
  have h5 : s / (2 * (β - 1)) = -(s / (2 * (1 - β))) := by rw [← div_neg]; congr 1; ring
  have h6 : 0 ≤ s / (2 * (1 - β)) := div_nonneg hs.le (by linarith)
  rw [h3, h5]
  have := mul_nonneg h6 h4
  calc _ ≤ s / (2 * (1 - β)) * (s ^ 2 + 0 ^ 2) ^ (β - 1) := by linarith
    _ = _ := by ring

theorem cw_eq_rpow {s b : ℝ} (hs : 0 < s) : cw (s, b) = s * b * (s ^ 2 + b ^ 2) ^ ((0 : ℝ) - 2) := by
  have : 0 < s ^ 2 + b ^ 2 := by positivity
  rw [cw, show ((0 : ℝ) - 2) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg this.le, Real.rpow_natCast]; rfl

/-- The single primitive. -/
theorem tprim_le {h : ℝ × ℝ → ℝ} {S T C γ : ℝ} (hC : 0 ≤ C) (hγ : 0 < γ) (hb : ∀ p ∈ box S T, |h p| ≤ C * cw p * (p.1 * p.2) ^ γ) {s t : ℝ}
    (hp : ((s, t) : ℝ × ℝ) ∈ box S T) : |tprimC h (s, t)| ≤ C * (s * t) ^ γ / s := by
  have hs : 0 < s := hp.1.1
  have ht : 0 < t := hp.2.1
  obtain ⟨i, e⟩ := line_int (β := 0) zero_lt_one hs ht.le
  have h0 : 0 ≤ (s * t) ^ γ := Real.rpow_nonneg (by positivity) _
  rw [tprimC_eq]
  have k := norm_integral_le_of_norm_le (f := fun b => h (s, b)) (i.const_mul (C * (s * t) ^ γ)) ((ae_restrict_mem measurableSet_Ioc).mono fun b hb' => by
    have hb0 : 0 < b := hb'.1
    rw [Real.norm_eq_abs]
    refine (hb (s, b) ⟨hp.1, hb0, hb'.2.trans hp.2.2⟩).trans ?_
    rw [cw_eq_rpow hs]
    have k1 : (s * b) ^ γ ≤ (s * t) ^ γ := Real.rpow_le_rpow (by positivity) (by gcongr; exact hb'.2) hγ.le
    have k2 : 0 ≤ s * b * (s ^ 2 + b ^ 2) ^ ((0 : ℝ) - 2) := by positivity
    calc _ ≤ C * (s * b * (s ^ 2 + b ^ 2) ^ ((0 : ℝ) - 2)) * (s * t) ^ γ := by simp only; gcongr
      _ = _ := by ring)
  rw [Real.norm_eq_abs, integral_const_mul] at k
  refine k.trans ((mul_le_mul_of_nonneg_left e (by positivity)).trans ?_)
  rw [show (2 * (0 : ℝ) - 1) = -1 by norm_num, Real.rpow_neg_one, div_eq_mul_inv (C * (s * t) ^ γ)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := inv_pos.2 hs
  linarith

/-- The double primitive, bounded by a power of `s`. -/
theorem dprim_le_s {h : ℝ × ℝ → ℝ} {S T C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β < 1) (hi : IntegrableOn h (box S T))
    (hb : ∀ p ∈ box S T, |h p| ≤ C * (p.1 * p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ (β - 2))) {s t : ℝ} (hp : ((s, t) : ℝ × ℝ) ∈ box S T) :
    |dprim h (s, t)| ≤ C / (2 * (1 - β) * (2 * β)) * s ^ (2 * β) := by
  have hs : 0 < s := hp.1.1
  have ht : 0 < t := hp.2.1
  have hi' := hi.mono_set (box_subset hp)
  rw [IntegrableOn, restrict_box_eq] at hi'
  have e : dprim h (s, t) = ∫ a in Ioc 0 s, tprimC h (a, t) := by
    rw [dprim]; simp only
    rw [restrict_box_eq, integral_prod _ hi']; rfl
  have h1 : IntegrableOn (fun a : ℝ => a ^ (2 * β - 1)) (Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1 (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have h2 : ∫ a in Ioc 0 s, a ^ (2 * β - 1) = s ^ (2 * β) / (2 * β) := by
    rw [← intervalIntegral.integral_of_le hs.le, integral_rpow (.inl (by linarith)), sub_add_cancel, Real.zero_rpow (by linarith), sub_zero]
  have k := norm_integral_le_of_norm_le (f := fun a => tprimC h (a, t)) (h1.const_mul (C / (2 * (1 - β)))) ((ae_restrict_mem measurableSet_Ioc).mono fun a ha => by
    obtain ⟨i, e⟩ := line_int hβ1 ha.1 ht.le
    have k := norm_integral_le_of_norm_le (f := fun b => h (a, b)) (i.const_mul C) ((ae_restrict_mem measurableSet_Ioc).mono fun b hb' =>
      hb (a, b) ⟨⟨ha.1, ha.2.trans hp.1.2⟩, hb'.1, hb'.2.trans hp.2.2⟩)
    rw [integral_const_mul] at k
    rw [tprimC_eq]
    refine k.trans ((mul_le_mul_of_nonneg_left e hC).trans (le_of_eq (by ring))))
  rw [e]
  rw [Real.norm_eq_abs, integral_const_mul, h2] at k
  refine k.trans (le_of_eq ?_)
  have : 1 - β ≠ 0 := by linarith
  field_simp

theorem dprim_le_t {h : ℝ × ℝ → ℝ} {S T C β : ℝ} (hC : 0 ≤ C) (hβ : 0 < β) (hβ1 : β < 1) (hi : IntegrableOn h (box S T))
    (hb : ∀ p ∈ box S T, |h p| ≤ C * (p.1 * p.2 * (p.1 ^ 2 + p.2 ^ 2) ^ (β - 2))) {s t : ℝ} (hp : ((s, t) : ℝ × ℝ) ∈ box S T) :
    |dprim h (s, t)| ≤ C / (2 * (1 - β) * (2 * β)) * t ^ (2 * β) := by
  rw [← dprim_swap]
  refine dprim_le_s (S := T) (T := S) hC hβ hβ1 (integrableOn_swap hi) (fun p hp => ?_) ⟨hp.2, hp.1⟩
  have := hb p.swap ⟨hp.2, hp.1⟩
  simpa [mul_comm, add_comm] using this

/-- The potential near the sides, away from `t = π`. -/
theorem cc_cw (m n : ℝ) (S T : ℝ) (hT : T < Real.pi) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |cc m n p| ≤ C * cw p := by
  rcases le_or_gt T 0 with h0 | h0
  · exact ⟨0, le_rfl, fun p hp => absurd (hp.2.1.trans_le hp.2.2) (not_lt.2 h0)⟩
  have hsT := Real.sin_pos_of_mem_Ioo ⟨h0, hT⟩
  set c := Real.sin T / T with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one h0]; exact Real.sin_le h0.le
  set K := (|m ^ 2 - 1 / 4| + |n ^ 2 - 1 / 4|) * (Real.cosh S + 1) ^ 2 with hK
  refine ⟨K * Real.cosh S / c ^ 4, by have := Real.cosh_pos S; positivity, fun p hp => ?_⟩
  obtain ⟨s, t⟩ := p
  have hs : 0 < s := hp.1.1
  have ht : 0 < t := hp.2.1
  have htT : t ≤ T := hp.2.2
  have hO : ((s, t) : ℝ × ℝ) ∈ Om := ⟨hs, ht, htT.trans_lt hT⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts hO
  have k6 : Real.cosh s ≤ Real.cosh S := Real.cosh_le_cosh.2 (by rw [abs_of_pos hs, abs_of_pos (hs.trans_le hp.1.2)]; exact hp.1.2)
  have k1 : c * t ≤ Real.sin t := by
    have := strictConcaveOn_sin_Icc.concaveOn.2 (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩) (show T ∈ Icc 0 Real.pi from ⟨h0.le, hT.le⟩)
      (show 0 ≤ 1 - t / T from sub_nonneg.2 ((div_le_one h0).2 htT)) (show 0 ≤ t / T by positivity) (by ring)
    simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at this
    rw [div_mul_cancel₀ _ h0.ne'] at this
    refine le_trans (le_of_eq ?_) this
    rw [hc]; ring
  have k2 : c * s ≤ Real.sinh s := (mul_le_of_le_one_left hs.le hc1).trans (Real.self_le_sinh_iff.2 hs.le)
  have k3 : c ^ 4 * (s ^ 2 + t ^ 2) ^ 2 ≤ (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2 := by
    have : c ^ 2 * (s ^ 2 + t ^ 2) ≤ Real.sinh s ^ 2 + Real.sin t ^ 2 := by
      have a1 := pow_le_pow_left₀ (by positivity) k1 2
      have a2 := pow_le_pow_left₀ (by positivity) k2 2
      linarith
    have := pow_le_pow_left₀ (by positivity) this 2
    calc _ = (c ^ 2 * (s ^ 2 + t ^ 2)) ^ 2 := by ring
      _ ≤ _ := this
  have k4 : Real.sinh s * Real.sin t ≤ Real.cosh S * s * t := mul_le_mul (sinh_bounds hs.le hp.1.2).2.1 (Real.sin_le ht.le) h2.le (by have := Real.cosh_pos S; positivity)
  have hSp := Real.cosh_pos S
  have hsp := Real.cosh_pos s
  calc _ ≤ K * (Real.sinh s * Real.sin t / (Real.sinh s ^ 2 + Real.sin t ^ 2) ^ 2) := (cc_bound m n hO).trans (by rw [hK]; gcongr)
    _ ≤ K * (Real.cosh S * s * t / (c ^ 4 * (s ^ 2 + t ^ 2) ^ 2)) := by gcongr
    _ = _ := by rw [cw]; field_simp

theorem cw_le {p : ℝ × ℝ} (h1 : 0 < p.1) (h2 : 0 < p.2) : cw p ≤ (p.1 * p.2)⁻¹ := by
  have h : 0 < p.1 ^ 2 + p.2 ^ 2 := by positivity
  rw [cw, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [sq_nonneg (p.1 - p.2), mul_pos h1 h2, sq_nonneg (p.1 ^ 2), sq_nonneg (p.2 ^ 2), sq_nonneg (p.1 * p.2)]

theorem box_om {S T : ℝ} (hT : T < Real.pi) : box S T ⊆ Om := fun _ hp => ⟨hp.1.1, hp.2.1, hp.2.2.trans_lt hT⟩

theorem isOpen_Om : IsOpen Om := isOpen_Ioi.prod isOpen_Ioo

/-- The solutions on `t < π`. -/
structure Sl (m n : ℝ) (P : ℝ × ℝ → ℝ) : Prop where
  cont : ContinuousOn P Om
  eq : ∀ s t, ((s, t) : ℝ × ℝ) ∈ Om → P (s, t) = dprim (fun p => cc m n p * P p) (s, t)
  bd : ∃ γ : ℝ, 0 < γ ∧ ∀ S T, T < Real.pi → ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |P p| ≤ C * (p.1 * p.2) ^ γ

theorem cc_cont' (m n : ℝ) : ContinuousOn (cc m n) Om := (cc_cont m n).mono (prod_mono le_rfl Ioo_subset_Icc_self)

/-- `c P` with a bound at the sides has the regularity of `Gd`. -/
theorem gd_of (m n : ℝ) {P : ℝ × ℝ → ℝ} (hP : ContinuousOn P Om) {γ : ℝ} (hγ : 0 < γ)
    (hb : ∀ S T, T < Real.pi → ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |P p| ≤ C * (p.1 * p.2) ^ γ) (A : ℝ) : Gd A Real.pi fun p => cc m n p * P p := by
  have key : ∀ S T, T < Real.pi → ∃ C, 0 ≤ C ∧ ∀ p ∈ box S T, |cc m n p * P p| ≤ C * cw p * (p.1 * p.2) ^ γ := fun S T hT => by
    obtain ⟨C₁, h1, H1⟩ := cc_cw m n S T hT
    obtain ⟨C₂, h2, H2⟩ := hb S T hT
    refine ⟨C₁ * C₂, by positivity, fun p hp => ?_⟩
    have := cw_nonneg (p := p) hp.1.1.le hp.2.1.le
    rw [abs_mul]
    calc _ ≤ (C₁ * cw p) * (C₂ * (p.1 * p.2) ^ γ) := mul_le_mul (H1 p hp) (H2 p hp) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hc : ContinuousOn (fun p => cc m n p * P p) Om := (cc_cont' m n).mul hP
  refine ⟨hc.mono fun p hp => ⟨hp.1.1, hp.2⟩, fun a b d ha _ hd => ?_, fun b c d hc' _ hd => ?_, fun s _ t ht => ?_⟩
  · obtain ⟨C, h0, H⟩ := key b d hd
    refine ⟨C * (b * d / (a ^ 2) ^ 2) * (b * d) ^ γ, fun s hs t ht => ?_⟩
    have hs0 : 0 < s := ha.trans_le hs.1
    have ht0 : 0 < t := ht.1
    refine (H (s, t) ⟨⟨hs0, hs.2⟩, ht⟩).trans ?_
    have hbd : s * t ≤ b * d := mul_le_mul hs.2 ht.2 ht0.le (hs0.le.trans hs.2)
    have k1 : cw (s, t) ≤ b * d / (a ^ 2) ^ 2 := by
      rw [cw]; simp only
      refine div_le_div₀ ((by positivity : 0 ≤ s * t).trans hbd) hbd (by positivity) ?_
      gcongr; nlinarith [hs.1]
    have k2 : (s * t) ^ γ ≤ (b * d) ^ γ := Real.rpow_le_rpow (by positivity) hbd hγ.le
    have k3 : 0 ≤ cw (s, t) := cw_nonneg hs0.le ht0.le
    have k4 : 0 ≤ (s * t) ^ γ := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left k1 h0) k2 k4 (mul_nonneg h0 (k3.trans k1))
  · obtain ⟨C, h0, H⟩ := key b d hd
    refine ⟨C * (b * d / (c ^ 2) ^ 2) * (b * d) ^ γ, fun s hs t ht => ?_⟩
    have hs0 : 0 < s := hs.1
    have ht0 : 0 < t := hc'.trans_le ht.1
    refine (H (s, t) ⟨hs, ht0, ht.2⟩).trans ?_
    have hbd : s * t ≤ b * d := mul_le_mul hs.2 ht.2 ht0.le (hs0.le.trans hs.2)
    have k1 : cw (s, t) ≤ b * d / (c ^ 2) ^ 2 := by
      rw [cw]; simp only
      refine div_le_div₀ ((by positivity : 0 ≤ s * t).trans hbd) hbd (by positivity) ?_
      gcongr; nlinarith [ht.1]
    have k2 : (s * t) ^ γ ≤ (b * d) ^ γ := Real.rpow_le_rpow (by positivity) hbd hγ.le
    have k3 : 0 ≤ cw (s, t) := cw_nonneg hs0.le ht0.le
    have k4 : 0 ≤ (s * t) ^ γ := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_left k1 h0) k2 k4 (mul_nonneg h0 (k3.trans k1))
  · obtain ⟨C, h0, H⟩ := key s t ht
    refine ((integrableOn_rpow_mul (a := γ - 1) (by linarith) s t).const_mul C).mono' ((hc.mono (box_om ht)).aestronglyMeasurable (measurableSet_box _ _))
      ((ae_restrict_mem (measurableSet_box _ _)).mono fun p hp => (H p hp).trans ?_)
    have h12 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.2.1
    rw [Real.rpow_sub_one h12.ne', mul_assoc, div_eq_mul_inv, mul_comm (cw p)]
    have := cw_le hp.1.1 hp.2.1
    gcongr

end FreeEnd.LeftEnd
