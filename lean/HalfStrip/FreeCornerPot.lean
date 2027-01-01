/-
Half of the potential for `n = h + 1/2` minus its model `κ W₀` at the free corner `(0, π)` is bounded on bounded strips away from the side
`t = 0` (`patterns.tex`, "The free corner").
-/
import HalfStrip.FreeCornerKernel
import HalfStrip.LocalPot

namespace HalfStrip.FreeCorner

open MeasureTheory Set HalfStrip.Corner

theorem exists_rest_bound (h : ℕ) (m lam c S : ℝ) {T : ℝ} (hT : 0 < T) : ∃ C, 0 ≤ C ∧ ∀ p ∈ box S Real.pi, T ≤ p.2 →
    |potential m (h + 1 / 2) lam c p / 2 - fw h p| ≤ C := by
  obtain ⟨C, hC0, hC⟩ := potential_half_bound 0 0 S
  have hcos : ∀ t, T ≤ t → t ≤ Real.pi → Real.cos t < 1 := fun t h1 h2 => by
    rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl h2 (hT.trans_le h1)
  obtain ⟨D, hD⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 S ×ˢ Icc T Real.pi : Set (ℝ × ℝ))).exists_bound_of_continuousOn
    (f := fun p => Real.sinh p.1 * Real.sin p.2 / 4 * (lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2) +
      (1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2)) (by
    refine ContinuousOn.mul (by fun_prop) (ContinuousOn.add (by fun_prop) (ContinuousOn.div (by fun_prop) (by fun_prop) fun p hp => ?_))
    have h1 := hcos p.2 hp.2.1 hp.2.2
    have h2 := Real.one_le_cosh p.1
    exact pow_ne_zero 2 (by linarith))
  have hκ : (0 : ℝ) ≤ 4 * (h * (h + 1)) := by positivity
  refine ⟨4 * (h * (h + 1)) * C + |D|, by positivity, fun p hp hp2 => ?_⟩
  rcases eq_or_lt_of_le hp.2.2 with h1 | h1
  · have : potential m (h + 1 / 2) lam c p / 2 - fw h p = 0 := by
      simp only [potential, fw, cw, h1, Real.sin_pi, sub_self]; ring
    rw [this, abs_zero]; positivity
  · have h2 := hC (p.1, Real.pi - p.2) ⟨hp.1, sub_pos.2 h1, sub_le_self _ hp.2.1.le⟩
    have h3 := hD p ⟨Ioc_subset_Icc_self hp.1, hp2, hp.2.2⟩
    have e : potential m (h + 1 / 2) lam c p / 2 - fw h p =
        4 * (h * (h + 1)) * (potential 0 (1 / 2) 0 0 (p.1, Real.pi - p.2) / 2 - cw (p.1, Real.pi - p.2)) +
        Real.sinh p.1 * Real.sin p.2 / 4 * (lam * c ^ 2 + c ^ 4 * (Real.cosh p.1 * Real.cos p.2) +
          (1 - 4 * m ^ 2) / (Real.cosh p.1 - Real.cos p.2) ^ 2) := by
      simp only [potential, fw, Real.sin_pi_sub, Real.cos_pi_sub, sub_neg_eq_add, ← sub_eq_add_neg]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ (h3.trans (le_abs_self _)))
    rw [abs_mul, abs_of_nonneg hκ]
    gcongr

end HalfStrip.FreeCorner
