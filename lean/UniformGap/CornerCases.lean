/-
"A Uniform Volume Gap at Equal Weights", Section 6.2: the three cases in the proof of Lemma 6.2.
-/
import UniformGap.CornerTest

namespace UniformGap

open VolumeGap Finset

variable {c : Spins}

/-! ### The three cases of Lemma 6.2 -/

/-- The case `D₀' = min(A, Q) > 2B`. -/
lemma corner_large (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {α β : ℝ → ℝ} {b : ℤ × ℤ → ℝ} (hyp : c.CornerHyp α β b) (hD : 2 * c.B < min c.A c.Q) :
    c.LowerTest (5 * 10 ^ 22) := by
  obtain ⟨hs, hyp⟩ := hyp
  have hB := (pairing_basic hc).1
  have hm := (pairing_basic hc).2.1
  obtain ⟨hA, -, -, -, -, hK0, hP⟩ := scale_facts hc
  obtain ⟨-, -, -, -, -, -, hPB, hQB, -⟩ := scales hc
  have hBK : 0 < c.B * c.K := mul_pos (by linarith) hK0
  have hχ : c.chi ≤ 3 := by
    refine (min_le_right _ _).trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith [min_le_left c.A c.Q]
  have hEd : cE c = 1 + c.chi + min c.A c.Q / c.B := rfl
  have hE : cE c ≤ min c.A c.Q := by
    have h1 : min c.A c.Q / c.B ≤ min c.A c.Q / 4 :=
      div_le_div_of_nonneg_left (by linarith) (by norm_num) hB
    unfold cE
    linarith
  have hDA := min_le_left c.A c.Q
  have hDQ := min_le_right c.A c.Q
  generalize min c.A c.Q = D at *
  obtain ⟨y, hy1, hy⟩ : ∃ y : ℝ, 1 ≤ y ∧ y ^ 2 = D :=
    ⟨√D, Real.one_le_sqrt.2 (by linarith), Real.sq_sqrt (by linarith)⟩
  have hsq : √((y / 10) ^ 2) = y / 10 := Real.sqrt_sq (by linarith)
  have hyD : (y / 10) ^ 2 = D / 100 := by rw [← hy]; ring
  have hBP := BP_ge hc (t := (y / 10) ^ 2) (by linarith) (by linarith)
    ((by linarith : (y / 10) ^ 2 ≤ c.n + 1 / 2).trans ((le_max_left _ _).trans (le_max_right _ _)))
  rw [hsq] at hBP
  refine lowerTest_of hc (b := b) (G := 1 / 10 ^ 9 * y) hs (by linarith) ?_ fun i hi => ?_
  · calc 5 / 10 ^ 13 * cE c * (c.B * c.K) ≤ 5 / 10 ^ 13 * y ^ 2 * (c.B * c.K) := by
          rw [hy]; gcongr
      _ ≤ 1 / 10 ^ 9 * y * (c.B * c.K / 192 * (y / 10)) := by
          have : 0 ≤ y ^ 2 * (c.B * c.K) := by positivity
          linarith
      _ ≤ _ := by gcongr
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hyp i hi
    obtain ⟨-, -, -, -, hxm, hwn, -⟩ := low_facts hc hi
    have hE0 := (cE_ge hc).2
    refine ⟨h1, h2, by linarith, h4.trans ?_, ?_⟩
    · rw [← hEd]
      linarith
    · have h7 := gain_sqrt hc hh hQ hi h2 h5 (t := (y / 10) ^ 2) (by linarith) (by linarith)
        (by linarith)
      rw [hsq] at h7
      linarith

lemma cE_le (hc : c.Pairing) (hD : min c.A c.Q ≤ 2 * c.B) : cE c ≤ 2 * (1 + c.chi) := by
  have h1 := one_le_chi hc
  have h2 : min c.A c.Q / c.B ≤ 2 := by
    rw [div_le_iff₀ (by linarith [(pairing_basic hc).1])]; exact hD
  unfold cE
  linarith

/-- The case `D₀' ≤ 2B`, `h < A - R₀/4`: the source side has the gain. -/
lemma corner_small_h (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {α β : ℝ → ℝ} {b : ℤ × ℤ → ℝ} (hyp : c.CornerHyp α β b) (hD : min c.A c.Q ≤ 2 * c.B)
    (h1 : c.h < c.A - √c.B / 128) : c.LowerTest (5 * 10 ^ 22) := by
  obtain ⟨hs, hyp⟩ := hyp
  have hB := (pairing_basic hc).1
  have hm := (pairing_basic hc).2.1
  have hh1 := one_le_h hc
  obtain ⟨hA, hBA, -, -, -, hK0, -⟩ := scale_facts hc
  have hBK : 0 < c.B * c.K := mul_pos (by linarith) hK0
  have hE := cE_le hc hD
  obtain ⟨t, ht, ht4, ht2, ht'⟩ := exists_fourth hc
  have hχ := (chi_bounds_aux hc).2
  rw [ht'] at hχ
  rw [ht2] at h1
  have htA : t ^ 2 ≤ 6 / 5 * c.A := by
    refine le_of_sq_le_sq ?_ (by linarith)
    nlinarith
  have e1 : (t / 12) ^ 2 = t ^ 2 / 144 := by ring
  have e2 : 0 ≤ t ^ 2 := sq_nonneg t
  have hBP := BP_ge hc (t := (t / 12) ^ 2) (by linarith) (by linarith)
    ((by linarith : (t / 12) ^ 2 ≤ c.A - c.h).trans ((le_max_right _ _).trans (le_max_right _ _)))
  rw [Real.sqrt_sq (by linarith)] at hBP
  refine lowerTest_of hc (b := b) (G := 1 / 10 ^ 8) hs (by norm_num) ?_ fun i hi => ?_
  · calc 5 / 10 ^ 13 * cE c * (c.B * c.K) ≤ 1 / 10 ^ 8 * (c.B * c.K / 192 * (t / 12)) := by
          have : cE c * (c.B * c.K) ≤ 6 * t * (c.B * c.K) :=
            mul_le_mul_of_nonneg_right (by linarith) hBK.le
          have h0 : 0 ≤ t * (c.B * c.K) := by positivity
          linarith
      _ ≤ _ := by gcongr
  · obtain ⟨h2, h3, h4, h5, h6, h7⟩ := hyp i hi
    obtain ⟨-, -, -, -, hxm, -, hw1, -⟩ := low_facts hc hi
    have hE0 := (cE_ge hc).2
    refine ⟨h2, h3, by linarith, h5.trans ?_, ?_⟩
    · change 10 ^ 10 * cE c ≤ _
      linarith
    · have h8 := gain_sqrt hc hh hQ hi h3 h6 (t := 1) (by linarith) hw1 hh1
      rw [Real.sqrt_one, mul_one] at h8
      exact h8

/-- The case `D₀' ≤ 2B`, `h ≥ A - R₀/4`: the lower side has the gain, after the correction if
`h ≤ A + R₀/4` and `R₀ > 4`. -/
lemma corner_near (hc : c.Pairing) (hh : c.A / 100 ≤ c.h) (hQ : c.Q ≤ 12 * (c.A + c.h))
    {α β : ℝ → ℝ} {b : ℤ × ℤ → ℝ} (hyp : c.CornerHyp α β b) (hD : min c.A c.Q ≤ 2 * c.B)
    (h1 : c.A - √c.B / 128 ≤ c.h) : c.LowerTest (5 * 10 ^ 22) := by
  obtain ⟨hs, hyp⟩ := hyp
  have hB := (pairing_basic hc).1
  have hm := (pairing_basic hc).2.1
  have hh1 := one_le_h hc
  obtain ⟨hA, hBA, -, -, -, hK0, -⟩ := scale_facts hc
  have hBK : 0 < c.B * c.K := mul_pos (by linarith) hK0
  have hE := cE_le hc hD
  have hE0 := (cE_ge hc).2
  have hχ1 := one_le_chi hc
  have hBP := BP_ge hc (t := 1) (by linarith) hh1 (le_max_left _ _)
  rw [Real.sqrt_one, mul_one] at hBP
  have hG : 1 / 10 ^ 12 ≤ 2 / 10 ^ 10 * (1 + c.chi) := by linarith
  have hGB : 5 / 10 ^ 13 * cE c * (c.B * c.K) ≤ 2 / 10 ^ 10 * (1 + c.chi) * c.BP := by
    calc 5 / 10 ^ 13 * cE c * (c.B * c.K) ≤
        2 / 10 ^ 10 * (1 + c.chi) * (c.B * c.K / 192) := by
          have : cE c * (c.B * c.K) ≤ 2 * (1 + c.chi) * (c.B * c.K) :=
            mul_le_mul_of_nonneg_right hE hBK.le
          have h0 : 0 ≤ (1 + c.chi) * (c.B * c.K) := by positivity
          linarith
      _ ≤ _ := by gcongr
  by_cases hcut : c.h ≤ c.A + √c.B / 128 ∧ 4 < √c.B / 32
  · -- the corrected multiplier
    obtain ⟨h2, h3⟩ := hcut
    have hsq : √(√c.B / 32) ^ 2 = √c.B / 32 := Real.sq_sqrt (by linarith)
    have hq : CutScale c (√(√c.B / 32)) := by
      refine ⟨Real.lt_sqrt_of_sq_lt (by linarith), hsq, ?_⟩
      rw [hsq, abs_le]
      constructor <;> linarith
    have hq0 : 0 ≤ √(√c.B / 32) := Real.sqrt_nonneg _
    generalize √(√c.B / 32) = q at *
    refine lowerTest_of hc (b := fun i => b i + cutF q (c.J - ed i - 1)) (cut_signs hc hq hs) hG
      hGB fun i hi => ?_
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hyp i hi
    refine ⟨cut_coeff hq0 k1, k2.trans (W_le_cut hc hq hi α β), ?_, cut_ratio hc hq hi k2 k4,
      cut_gain hc hh hQ hq hi k2 k5 k6⟩
    obtain ⟨-, -, -, -, hxm, -⟩ := low_facts hc hi
    rcases lt_or_ge (c.J - ed i) (q ^ 2 + 1) with hact | hact
    · have k7 := (active_facts hc hq hi hact).2.2
      have k8 := cutF_le hq0 (c.J - ed i - 1)
      have k9 := (hq.facts hc).2.2.1
      linarith
    · rw [cutF_eq_zero (by linarith)]
      linarith
  · refine lowerTest_of hc (b := b) hs hG hGB fun i hi => ?_
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := hyp i hi
    obtain ⟨-, hxA, -, -, hxm, -, hw1, htri, -⟩ := low_facts hc hi
    refine ⟨k1, k2, by linarith, k4.trans ?_, gain_chi hc hh hQ hi k2 k5 k6 ?_⟩
    · change 10 ^ 10 * cE c ≤ _
      linarith
    · rcases not_and_or.1 hcut with h | h
      · linarith
      · linarith

end UniformGap
