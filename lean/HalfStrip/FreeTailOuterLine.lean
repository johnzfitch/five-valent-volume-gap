/-
The outer part of a tail, 25: functions of one variable: primitives of test functions, integration by parts, and the weak equation `E' = H`.
-/
import HalfStrip.FreeTailOuterGel

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem locInt_ii {H : ℝ → ℝ} (h : LocallyIntegrable H) (a b : ℝ) : IntervalIntegrable H volume a b :=
  intervalIntegrable_iff.mpr ((h.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc)

theorem integral_supp {G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (h : ∀ U ∉ Icc a b, G U = 0) : ∫ U, G U = ∫ U in a..b, G U := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero h).symm

/-- The primitive of a test function with integral zero. -/
theorem exists_prim {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) {a b : ℝ} (h : ∀ U ∉ Icc a b, φ U = 0) (h0 : ∫ U, φ U = 0) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ U ∉ Icc a b, χ U = 0) ∧ ∀ U, HasDerivAt χ (φ U) U := by
  have ii : ∀ x y, IntervalIntegrable φ volume x y := fun x y => hφ.continuous.intervalIntegrable x y
  have hd : ∀ U, HasDerivAt (fun U => ∫ t in a..U, φ t) (φ U) U := fun U =>
    intervalIntegral.integral_hasDerivAt_right (ii _ _) (hφ.continuous.stronglyMeasurableAtFilter _ _) hφ.continuous.continuousAt
  refine ⟨fun U => ∫ t in a..U, φ t, ?_, fun U hU => ?_, hd⟩
  · rw [contDiff_infty_iff_deriv]
    exact ⟨fun U => (hd U).differentiableAt, by rw [show deriv (fun U => ∫ t in a..U, φ t) = φ from funext fun U => (hd U).deriv]; exact hφ⟩
  · by_cases h1 : U < a
    · refine intervalIntegral.integral_zero_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton a)] with t ht hm
      rw [uIoc_of_ge h1.le] at hm
      exact h t fun hh => ht (le_antisymm hm.2 hh.1)
    · have h2 : b < U := not_le.mp fun h2 => hU ⟨not_lt.mp h1, h2⟩
      simp only
      rw [← integral_supp (not_lt.mp h1) fun t ht => h t fun hh => ht ⟨hh.1, hh.2.trans h2.le⟩, h0]

/-- Integration by parts against a primitive. -/
theorem parts_prim {H : ℝ → ℝ} (hH : LocallyIntegrable H) {χ φ : ℝ → ℝ} (hφ : Continuous φ) (hd : ∀ U, HasDerivAt χ (φ U) U) {a b : ℝ} (hab : a ≤ b) (h : ∀ U ∉ Icc a b, χ U = 0)
    (h' : ∀ U ∉ Icc a b, φ U = 0) : ∫ U, H U * χ U = -∫ U, (∫ t in (0 : ℝ)..U, H t) * φ U := by
  have out : ∀ {U}, U ∉ Icc (a - 1) (b + 1) → U ∉ Icc a b := fun hU hh => hU ⟨by linarith [hh.1], by linarith [hh.2]⟩
  have ab : a - 1 ≤ b + 1 := by linarith
  have c1 : ContDiff ℝ 1 χ := by
    rw [contDiff_one_iff_deriv]
    exact ⟨fun U => (hd U).differentiableAt, by rw [show deriv χ = φ from funext fun U => (hd U).deriv]; exact hφ⟩
  have ac1 : AbsolutelyContinuousOnInterval χ (a - 1) (b + 1) := by
    have e : χ = fun U => χ (a - 1) + ∫ t in (a - 1)..U, φ t := by
      ext U
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x) (hφ.intervalIntegrable _ _)]; ring
    have h2 := (hφ.intervalIntegrable (μ := volume) (a - 1) (b + 1)).absolutelyContinuousOnInterval_intervalIntegral (c := a - 1) (by simp)
    have z : χ (a - 1) = 0 := h _ fun hh => by linarith [hh.1]
    rw [e, z]; simpa using h2
  have ac2 : AbsolutelyContinuousOnInterval (fun U => ∫ t in (0 : ℝ)..U, H t) (min (a - 1) 0) (max (b + 1) 0) :=
    (locInt_ii hH _ _).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by
      rw [uIcc_of_le ((min_le_right _ _).trans (le_max_right _ _))]; exact ⟨min_le_right _ _, le_max_right _ _⟩)
  have ac3 := ac2.mono (c := a - 1) (d := b + 1) (by
    rw [uIcc_of_le ab, uIcc_of_le ((min_le_right _ _).trans (le_max_right _ _))]; exact Icc_subset_Icc (min_le_left _ _) (le_max_left _ _))
  have key := ac3.integral_mul_deriv_eq_deriv_mul ac1
  rw [h (b + 1) fun hh => by linarith [hh.2], h (a - 1) fun hh => by linarith [hh.1]] at key
  rw [integral_supp ab fun U hU => by rw [h U (out hU), mul_zero], integral_supp ab fun U hU => by rw [h' U (out hU), mul_zero]]
  have e1 : ∫ U in (a - 1)..(b + 1), (∫ t in (0 : ℝ)..U, H t) * deriv χ U = ∫ U in (a - 1)..(b + 1), (∫ t in (0 : ℝ)..U, H t) * φ U := by
    congr 1; ext U; rw [(hd U).deriv]
  have e2 : ∫ U in (a - 1)..(b + 1), deriv (fun U => ∫ t in (0 : ℝ)..U, H t) U * χ U = ∫ U in (a - 1)..(b + 1), H U * χ U := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [_root_.LocallyIntegrable.ae_hasDerivAt_integral hH] with U hU _
    rw [(hU 0).deriv]
  rw [e1, e2] at key
  linarith

/-- A normalized bump and the primitives of the family. -/
theorem exists_ch : ∃ (ρ : ℝ → ℝ) (X : ℚ × ℚ × ℕ → ℝ → ℝ), ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ (∫ U, ρ U = 1) ∧ ∀ q, ContDiff ℝ ∞ (X q) ∧
    ∃ a b, a ≤ b ∧ (∀ U ∉ Icc a b, X q U = 0) ∧ (∀ U ∉ Icc a b, fam q U - (∫ t, fam q t) * ρ U = 0) ∧ ∀ U, HasDerivAt (X q) (fam q U - (∫ t, fam q t) * ρ U) U := by
  set q₀ : ℚ × ℚ × ℕ := (0, 1, 1) with hq
  have pos : 0 < ∫ t, fam q₀ t := by
    rw [integral_pos_iff_support_of_nonneg (fun U => (fam_mem q₀ U).1) ((fam_smooth q₀).continuous.integrable_of_hasCompactSupport (fam_supp q₀))]
    refine lt_of_lt_of_le ?_ (measure_mono (s := Ioo (0 : ℝ) 1) fun U hU => ?_)
    · simp
    · refine (mul_pos (Real.smoothTransition.pos_of_pos ?_) (Real.smoothTransition.pos_of_pos ?_)).ne'
      · simp [hq, hU.1]
      · simp [hq, hU.2]
  have cρ : ContDiff ℝ ∞ fun U => (∫ t, fam q₀ t)⁻¹ * fam q₀ U := contDiff_const.mul (fam_smooth q₀)
  have sρ : HasCompactSupport fun U => (∫ t, fam q₀ t)⁻¹ * fam q₀ U := (fam_supp q₀).mul_left
  have iρ : ∫ U, (∫ t, fam q₀ t)⁻¹ * fam q₀ U = 1 := by rw [integral_const_mul, inv_mul_cancel₀ pos.ne']
  have ex : ∀ q, ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∃ a b, a ≤ b ∧ (∀ U ∉ Icc a b, χ U = 0) ∧ (∀ U ∉ Icc a b, fam q U - (∫ t, fam q t) * ((∫ t, fam q₀ t)⁻¹ * fam q₀ U) = 0) ∧
      ∀ U, HasDerivAt χ (fam q U - (∫ t, fam q t) * ((∫ t, fam q₀ t)⁻¹ * fam q₀ U)) U := by
    intro q
    have ab : min (q.1 : ℝ) 0 ≤ max (q.2.1 : ℝ) 1 := (min_le_right _ _).trans (zero_le_one.trans (le_max_right _ _))
    have z : ∀ U ∉ Icc (min (q.1 : ℝ) 0) (max (q.2.1 : ℝ) 1), fam q U - (∫ t, fam q t) * ((∫ t, fam q₀ t)⁻¹ * fam q₀ U) = 0 := by
      intro U hU
      rw [fam_out q fun hh => hU ⟨(min_le_left _ _).trans hh.1.le, hh.2.le.trans (le_max_left _ _)⟩,
        fam_out q₀ fun hh => hU ⟨(min_le_right _ _).trans (by simpa [hq] using hh.1.le), le_trans (by simpa [hq] using hh.2.le) (le_max_right _ _)⟩]
      simp
    have i0 : ∫ U, (fam q U - (∫ t, fam q t) * ((∫ t, fam q₀ t)⁻¹ * fam q₀ U)) = 0 := by
      rw [integral_sub ((fam_smooth q).continuous.integrable_of_hasCompactSupport (fam_supp q)) ((cρ.continuous.integrable_of_hasCompactSupport sρ).const_mul _), integral_const_mul, iρ]
      ring
    obtain ⟨χ, h1, h2, h3⟩ := exists_prim ((fam_smooth q).sub (contDiff_const.mul cρ)) z i0
    exact ⟨χ, h1, _, _, ab, h2, z, h3⟩
  choose X hX using ex
  exact ⟨_, X, cρ, sρ, iρ, hX⟩

/-- The weak equation `E' = H` on the line. -/
theorem weak_line {ρ : ℝ → ℝ} {X : ℚ × ℚ × ℕ → ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ) (sρ : HasCompactSupport ρ)
    (hX : ∀ q, ContDiff ℝ ∞ (X q) ∧ ∃ a b, a ≤ b ∧ (∀ U ∉ Icc a b, X q U = 0) ∧ (∀ U ∉ Icc a b, fam q U - (∫ t, fam q t) * ρ U = 0) ∧
      ∀ U, HasDerivAt (X q) (fam q U - (∫ t, fam q t) * ρ U) U) {E H : ℝ → ℝ} (hE : LocallyIntegrable E) (hH : LocallyIntegrable H)
    (h : ∀ q, ∫ U, (E U * (fam q U - (∫ t, fam q t) * ρ U) + H U * X q U) = 0) :
    E =ᵐ[volume] fun U => (∫ t in (0 : ℝ)..U, H t) + ∫ U, (E U - ∫ t in (0 : ℝ)..U, H t) * ρ U := by
  set J : ℝ → ℝ := fun U => ∫ t in (0 : ℝ)..U, H t with hJ
  have cJ : Continuous J := intervalIntegral.continuous_primitive (locInt_ii hH) 0
  have hEJ : LocallyIntegrable fun U => E U - J U := hE.sub cJ.locallyIntegrable
  set C := ∫ U, (E U - J U) * ρ U with hC
  have im : ∀ {G φ : ℝ → ℝ}, LocallyIntegrable G → Continuous φ → HasCompactSupport φ → Integrable fun U => G U * φ U := by
    intro G φ hG hφ hs
    have := hG.integrable_smul_left_of_hasCompactSupport hφ hs
    simpa only [smul_eq_mul, mul_comm] using this
  have hz : (fun U => E U - J U - C) =ᵐ[volume] 0 := by
    refine fam_zero (hEJ.sub (locallyIntegrable_const C)) fun q => ?_
    obtain ⟨cX, a, b, hab, z1, z2, hd⟩ := hX q
    have cφ : Continuous fun U => fam q U - (∫ t, fam q t) * ρ U := (fam_smooth q).continuous.sub (continuous_const.mul hρ.continuous)
    have sφ : HasCompactSupport fun U => fam q U - (∫ t, fam q t) * ρ U := HasCompactSupport.intro isCompact_Icc z2
    have sX : HasCompactSupport (X q) := HasCompactSupport.intro isCompact_Icc z1
    have h1 := h q
    rw [integral_add (im hE cφ sφ) (im hH cX.continuous sX), parts_prim hH cφ hd hab z1 z2, ← sub_eq_add_neg, ← integral_sub (im hE cφ sφ) (im cJ.locallyIntegrable cφ sφ)] at h1
    have e1 : ∫ U, (E U * (fam q U - (∫ t, fam q t) * ρ U) - J U * (fam q U - (∫ t, fam q t) * ρ U)) =
        (∫ U, (E U - J U) * fam q U) - (∫ t, fam q t) * C := by
      rw [hC, ← integral_const_mul, ← integral_sub (im hEJ (fam_smooth q).continuous (fam_supp q)) ((im hEJ hρ.continuous sρ).const_mul _)]
      congr 1; ext U; ring
    rw [e1] at h1
    have e2 : ∫ U, fam q U * (E U - J U - C) = (∫ U, (E U - J U) * fam q U) - (∫ t, fam q t) * C := by
      rw [← integral_mul_const, ← integral_sub (im hEJ (fam_smooth q).continuous (fam_supp q)) (((fam_smooth q).continuous.integrable_of_hasCompactSupport (fam_supp q)).mul_const _)]
      congr 1; ext U; ring
    rw [e2, h1]
  filter_upwards [hz] with U hU
  simp only [Pi.zero_apply] at hU
  linarith

end HalfStrip.FreeTail.Outer
