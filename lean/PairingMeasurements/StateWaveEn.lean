/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy of an exact wave in one band, `‖(1 + l_B) χ_k(l_A) w‖ ≤ K n e^{-k}` (`wave_energy`).
-/
import PairingMeasurements.StateWave

namespace PairingMeasurements.State

open Finset VolumeGap ConservedQuantity Radial Wave SectorRow

set_option maxHeartbeats 800000 in
/-- The form of the second Casimir on a wave that is cut off to one band. -/
theorem wave_form (al be Δ : ℝ) (hbe : |be| ≤ al) (hΔ : 0 ≤ Δ) {Y : ℝ} (hY : 0 ≤ Y) (G : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ D : Dat, Par al be Δ D → ∀ y, |y| ≤ Y → ∀ k : ℕ, Real.exp k ≤ G * D.n →
    ∑ i ∈ range D.n, ‖(hat k (D.ell i) : ℂ) * ew D y i‖ ^ 2 +
      2 * (∑ i ∈ range D.n, star ((hat k (D.ell i) : ℂ) * ew D y i) * ∑ j ∈ range D.n, (tri D i j : ℂ) * ((hat k (D.ell j) : ℂ) * ew D y j)).re ≤ (K * D.n * Real.exp (-k)) ^ 2 := by
  obtain ⟨K₀, hK₀, hK⟩ := tri_ew al be Δ hY
  obtain ⟨_, C, _, hC, hm⟩ := md_bounds al be Δ Y hbe
  have hal : 0 ≤ al := (abs_nonneg _).trans hbe
  set q : ℝ := (1 + al) * Real.exp 2 with hq
  have hq0 : 0 < q := by positivity
  set R : ℝ := G ^ 2 + 2 * K₀ * (G ^ 2 + q ^ 2) + 32 * ((1 + al) * (1 + al + Δ)) * q ^ 2 with hR
  have hR0 : 0 ≤ R := by positivity
  refine ⟨√(R * (C * (2 * (1 + al) * Real.exp 4))), Real.sqrt_nonneg _, fun D hD y hy k hk => ?_⟩
  have hn1 : (1 : ℝ) ≤ D.n := by exact_mod_cast D.hn
  set E : ℝ := Real.exp k with hE
  have hE0 : 0 < E := Real.exp_pos _
  have hDal := hD.al
  have hA : D.A = al + D.n := by unfold Dat.A; rw [hDal]
  have hCe : D.C = al + D.n + Δ := by rw [← hA]; linarith [hD.CA]
  have hAC : D.A * D.C ≤ (1 + al) * (1 + al + Δ) * (D.n : ℝ) ^ 2 := by
    have h1 : D.A ≤ (1 + al) * D.n := by rw [hA]; nlinarith
    have h2 : D.C ≤ (1 + al + Δ) * D.n := by rw [hCe]; nlinarith
    have := mul_le_mul h1 h2 (by rw [hCe]; positivity) (by positivity)
    linarith
  have h1 := ims (n := D.n) (tri_symm D) (fun i => hat k (D.ell i)) (ew D y)
  set S : ℕ → ℝ := fun i => if |Real.log (1 + D.ell i) - k| < 2 then 1 else 0 with hS
  have hS0 : ∀ i, 0 ≤ S i := fun i => by rw [hS]; dsimp only; split_ifs <;> norm_num
  have hh : ∀ i, hat k (D.ell i) ^ 2 ≤ S i := fun i => by
    rw [hS]; dsimp only
    split_ifs with h
    · have := hat_le_one k (D.ell i); have := hat_nonneg k (D.ell i); nlinarith
    · have : hat k (D.ell i) = 0 := by by_contra h2; exact h ((hat_supp h2).trans (by norm_num))
      rw [this]; norm_num
  have hSE : ∀ i, S i ≠ 0 → E / q ≤ 1 + i ∧ E / Real.exp 2 ≤ 1 + D.ell i := fun i h => by
    have h2 : |Real.log (1 + D.ell i) - k| < 2 := by by_contra h3; exact h (ite_eq_right h3)
    have hl : 0 < 1 + D.ell i := by linarith [D.ell_nonneg i]
    have h3 : Real.exp (k - 2) ≤ 1 + D.ell i := (Real.le_log_iff_exp_le hl).1 (by linarith [(abs_lt.1 h2).1])
    rw [Real.exp_sub] at h3
    refine ⟨?_, h3⟩
    have h5 : D.ell i = al + i := by unfold Dat.ell; rw [hDal]
    have hi0 : (0 : ℝ) ≤ i := i.cast_nonneg
    rw [hq, mul_comm, ← div_div, div_le_iff₀ (by linarith)]
    refine h3.trans ?_
    rw [h5]; nlinarith
  set N2 : ℝ := (D.n : ℝ) ^ 2 / E ^ 2 with hN2
  have hN20 : 0 ≤ N2 := by positivity
  have hG : 1 ≤ G ^ 2 * N2 := by
    rw [hN2, ← mul_div_assoc, le_div_iff₀ (by positivity), one_mul, ← mul_pow]
    exact pow_le_pow_left₀ hE0.le hk 2
  have sqb : ∀ {t c : ℝ}, 0 < c → E / c ≤ t → 1 / t ^ 2 ≤ c ^ 2 / E ^ 2 := fun {t c} hc h => by
    have h3 : 0 < E / c := by positivity
    have h4 := pow_le_pow_left₀ h3.le h 2
    refine (one_div_le_one_div_of_le (by positivity) h4).trans (le_of_eq ?_)
    rw [div_pow, one_div_div]
  -- the three parts
  have p1 : ∀ i ∈ range D.n, ‖(hat k (D.ell i) : ℂ) * ew D y i‖ ^ 2 ≤ G ^ 2 * N2 * (S i * ‖ew D y i‖ ^ 2) := fun i _ => by
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine (mul_le_mul_of_nonneg_right (hh i) (sq_nonneg _)).trans ?_
    exact le_mul_of_one_le_left (mul_nonneg (hS0 i) (sq_nonneg _)) hG
  have p2 : ∀ i ∈ range D.n, hat k (D.ell i) ^ 2 * (‖ew D y i‖ * ‖∑ j ∈ range D.n, (tri D i j : ℂ) * ew D y j‖) ≤ K₀ * (G ^ 2 + q ^ 2) * N2 * (S i * ‖ew D y i‖ ^ 2) := fun i hi => by
    have h2 := hK D hD y hy i (mem_range.1 hi)
    have h3 := mul_le_mul_of_nonneg_left h2 (norm_nonneg (ew D y i))
    by_cases h : S i = 0
    · have h4 := hh i
      rw [h] at h4 ⊢
      have h5 : hat k (D.ell i) ^ 2 = 0 := le_antisymm h4 (sq_nonneg _)
      rw [h5]; simp
    · have h4 := sqb hq0 (hSE i h).1
      have h5 : 1 + (D.n : ℝ) ^ 2 / (1 + i) ^ 2 ≤ (G ^ 2 + q ^ 2) * N2 := by
        have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (D.n : ℝ))
        have h7 : (D.n : ℝ) ^ 2 * (q ^ 2 / E ^ 2) = q ^ 2 * N2 := by rw [hN2]; ring
        rw [h7, mul_one_div] at h6; linarith
      have h6 := mul_le_mul (hh i) h3 (by positivity) (hS0 i)
      refine h6.trans ?_
      have h7 := mul_le_mul_of_nonneg_left h5 (by have := hS0 i; positivity : 0 ≤ K₀ * (S i * ‖ew D y i‖ ^ 2))
      linarith
  have p3 : ∀ i ∈ range D.n, ∑ j ∈ range D.n, |tri D i j| * (hat k (D.ell i) - hat k (D.ell j)) ^ 2 * ‖ew D y i‖ ^ 2 ≤
      32 * ((1 + al) * (1 + al + Δ)) * q ^ 2 * N2 * (S i * ‖ew D y i‖ ^ 2) := fun i hi => by
    have hi' := mem_range.1 hi
    set B : ℝ := 4 * (D.A * D.C) * (S i * (4 * (q ^ 2 / E ^ 2))) * ‖ew D y i‖ ^ 2 with hB
    have hAC0 : 0 ≤ D.A * D.C := by rw [hA, hCe]; positivity
    have hB0 : 0 ≤ B := by have := hS0 i; positivity
    have t : ∀ j ∈ range D.n, |tri D i j| * (hat k (D.ell i) - hat k (D.ell j)) ^ 2 * ‖ew D y i‖ ^ 2 ≤ (if j = i + 1 then B else 0) + (if j = i - 1 then B else 0) := fun j hj => by
      have rhs : 0 ≤ (if j = i + 1 then B else 0) + (if j = i - 1 then B else 0) := by split_ifs <;> linarith
      by_cases hij : i = j
      · subst hij; rw [sub_self, zero_pow two_ne_zero, mul_zero, zero_mul]; exact rhs
      obtain ⟨t1, t2⟩ := tri_off D hij hi' (mem_range.1 hj)
      have main : (D.ell j = D.ell i + 1 ∨ D.ell i = D.ell j + 1) → |tri D i j| * (hat k (D.ell i) - hat k (D.ell j)) ^ 2 * ‖ew D y i‖ ^ 2 ≤ B := fun hl => by
        have s1 := hat_step k (D.ell_nonneg i) (D.ell_nonneg j) hl
        have s2 : (hat k (D.ell i) - hat k (D.ell j)) ^ 2 ≤ S i * (4 * (q ^ 2 / E ^ 2)) := by
          refine s1.trans ?_
          by_cases h : S i = 0
          · have h2 : ¬|Real.log (1 + D.ell i) - k| < 2 := fun h3 => by
              have : S i = 1 := ite_eq_left h3
              rw [h] at this; exact zero_ne_one this
            rw [ite_eq_right h2, h, zero_mul]
          · have h2 : |Real.log (1 + D.ell i) - k| < 2 := by by_contra h3; exact h (ite_eq_right h3)
            have h3 : S i = 1 := ite_eq_left h2
            rw [ite_eq_left h2, h3, one_mul, div_eq_mul_one_div]
            have h4 : E / q ≤ 1 + D.ell i := (div_le_div_of_nonneg_left hE0.le (Real.exp_pos 2) (by rw [hq]; nlinarith [Real.exp_pos 2])).trans (hSE i h).2
            exact mul_le_mul_of_nonneg_left (sqb hq0 h4) (by norm_num)
        exact mul_le_mul_of_nonneg_right (mul_le_mul t1 s2 (sq_nonneg _) (by linarith)) (sq_nonneg _)
      by_cases h3 : j = i + 1
      · have h4 := main (Or.inl (by rw [h3]; unfold Dat.ell; push_cast; ring))
        refine h4.trans ?_
        rw [ite_eq_left h3]; split_ifs <;> linarith
      by_cases h4 : j + 1 = i
      · have h5 := main (Or.inr (by rw [← h4]; unfold Dat.ell; push_cast; ring))
        refine h5.trans ?_
        rw [ite_eq_left (show j = i - 1 by omega)]; split_ifs <;> linarith
      · rw [t2 (Ne.symm h3) h4, abs_zero, zero_mul, zero_mul]; exact rhs
    refine (sum_le_sum t).trans ?_
    rw [sum_add_distrib, sum_ite_eq', sum_ite_eq']
    have t3 : (if i + 1 ∈ range D.n then B else 0) + (if i - 1 ∈ range D.n then B else 0) ≤ 2 * B := by split_ifs <;> linarith
    refine t3.trans ?_
    have t4 : 2 * B = (D.A * D.C) * (32 * (q ^ 2 / E ^ 2) * (S i * ‖ew D y i‖ ^ 2)) := by rw [hB]; ring
    rw [t4]
    refine (mul_le_mul_of_nonneg_right hAC (by have := hS0 i; positivity)).trans (le_of_eq ?_)
    rw [hN2]; ring
  -- the mass of the band
  have mass : ∑ i ∈ range D.n, S i * ‖ew D y i‖ ^ 2 ≤ C * (2 * (1 + al) * Real.exp 4) := by
    have h2 := band_mass D k
    rw [hDal] at h2
    refine le_trans (sum_le_sum fun i hi => ?_) ((mul_sum _ _ C).symm.le.trans (mul_le_mul_of_nonneg_left h2 hC.le))
    rw [norm_ew]
    have h3 := (hm D hD y hy i (mem_range.1 hi)).1
    rw [hS]; dsimp only
    split_ifs
    · rw [one_mul, mul_one_div]; exact h3
    · simp
  have q1 := sum_le_sum p1
  have q2 := sum_le_sum p2
  have q3 := sum_le_sum p3
  rw [← mul_sum] at q1 q2 q3
  have tot : ∑ i ∈ range D.n, ‖(hat k (D.ell i) : ℂ) * ew D y i‖ ^ 2 +
      2 * (∑ i ∈ range D.n, star ((hat k (D.ell i) : ℂ) * ew D y i) * ∑ j ∈ range D.n, (tri D i j : ℂ) * ((hat k (D.ell j) : ℂ) * ew D y j)).re ≤
      R * N2 * ∑ i ∈ range D.n, S i * ‖ew D y i‖ ^ 2 := by
    rw [hR]; linarith
  refine tot.trans ((mul_le_mul_of_nonneg_left mass (by positivity)).trans (le_of_eq ?_))
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), hN2, Real.exp_neg, inv_pow]
  ring

end PairingMeasurements.State
