/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Section 6: the slopes `φ_r'(0)` for the first frequency of
half-odd and of integral common spin, and the remark on `(B - 1/2, B, B, B + 1)`.
-/
import PhaseRule.SlopeCore

namespace PhaseRule.Slope

open Complex Filter Topology

/-- The real part of `ψ` on the real line. -/
noncomputable def dg (x : ℝ) : ℝ := (digamma (x : ℂ)).re

lemma dg_add_one {x : ℝ} (hx : 0 < x) : dg (x + 1) = dg x + 1 / x := by
  have h := digamma_apply_add_one (x : ℂ) (PhaseAux.ne_neg_of_re_pos (by simpa using hx))
  rw [dg, dg, ofReal_add, ofReal_one, h, add_re, ← ofReal_inv, ofReal_re, one_div]

lemma dg_nat (n : ℕ) : dg (n + 1) = harmonic n - Real.eulerMascheroniConstant := by
  have h := digamma_nat_add_one n
  rw [dg, show (((n : ℝ) + 1 : ℝ) : ℂ) = n + 1 by push_cast; rfl, h,
    show ((harmonic n : ℂ) - Real.eulerMascheroniConstant : ℂ) = (((harmonic n : ℝ) - Real.eulerMascheroniConstant : ℝ) : ℂ) by push_cast; rfl,
    ofReal_re]

lemma dg_one : dg 1 = -Real.eulerMascheroniConstant := by
  simpa using dg_nat 0

lemma log_two : (log 2 : ℂ) = (Real.log 2 : ℝ) := by
  rw [ofReal_log (by norm_num), ofReal_ofNat]

lemma dg_half : dg (1 / 2) = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  rw [dg, show ((1 / 2 : ℝ) : ℂ) = 1 / 2 by push_cast; rfl, digamma_one_half,
    show (-2 * log 2 - Real.eulerMascheroniConstant : ℂ) = ((-2 * Real.log 2 - Real.eulerMascheroniConstant : ℝ) : ℂ) by
      rw [log_two]; push_cast; rfl, ofReal_re]

lemma dg_two_mul {x : ℝ} (hx : 0 < x) : dg x + dg (x + 1 / 2) = 2 * dg (2 * x) - 2 * Real.log 2 := by
  have h := congrArg re (digamma_two_mul (s := (x : ℂ)) (PhaseAux.ne_neg_of_re_pos (by simpa using hx)))
  rw [add_re, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul, add_re, log_two, ofReal_re] at h
  rw [dg, dg, dg, ofReal_mul, ofReal_add, ofReal_ofNat, h]
  ring

/-- The half sum at one difference `t / 2`. -/
noncomputable def pairSum (t R : ℕ) : ℝ := dg ((1 + ((t : ℝ) + R) / 2) / 2) + dg ((1 + |(t : ℝ) - R| / 2) / 2)

lemma holo_zero (t : Fin 3 → ℕ) (R : ℕ) :
    (holo t R 0).re = 2 * (dg (R / 2) + dg (R / 2 + 1)) - 1 / 2 * ∑ i, pairSum (t i) R := by
  have h5 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have h6 : ∀ z : ℂ, (1 / 2 * z).re = 1 / 2 * z.re := fun z => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  simp only [holo, zero_mul, add_zero, sub_re, h5, h6, re_sum, add_re, pairSum, dg]

theorem slope_eq_dg {m dn : ℕ} {lam : ℤ} {R : ℕ} (hpar : (lam - dn) % 2 = 0) (hR0 : 0 < R) (hR : R % 2 = dn % 2) :
    slope m dn lam R = 2 * (dg (R / 2) + dg (R / 2 + 1)) -
      1 / 2 * (pairSum (2 * m + dn) R + pairSum (2 * m - dn : ℤ).natAbs R + pairSum lam.natAbs R) := by
  rw [slope_eq hpar hR0 hR, holo_zero, Fin.sum_univ_three]
  rfl

lemma pairSum_one {t : ℕ} (ht : t % 2 = 1) :
    pairSum t 1 = 2 * harmonic ((t - 1) / 2) - 2 * Real.eulerMascheroniConstant - 2 * Real.log 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
  have h := dg_two_mul (x := ((k : ℝ) + 1) / 2) (by positivity)
  rw [show 2 * (((k : ℝ) + 1) / 2) = k + 1 by ring, dg_nat] at h
  have hk : (0 : ℝ) ≤ k := k.cast_nonneg
  rw [pairSum, show (2 * k + 1 - 1) / 2 = k by omega]
  push_cast
  rw [add_sub_cancel_right, abs_of_nonneg (by positivity), show (1 + (2 * (k : ℝ) + 1 + 1) / 2) / 2 = ((k : ℝ) + 1) / 2 + 1 / 2 by ring,
    show (1 + (2 * (k : ℝ)) / 2) / 2 = ((k : ℝ) + 1) / 2 by ring]
  linarith

/-- Half-odd common spin: `φ'_{1/2}(0) = 4 - 5 log 2 - γ - ∑ H_{D_i - 1/2}`. -/
theorem slope_half {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hdn : Odd dn) : slope m dn lam 1 =
    4 - 5 * Real.log 2 - Real.eulerMascheroniConstant - ((harmonic ((2 * m + dn - 1) / 2) : ℝ) + harmonic (((2 * m - dn : ℤ).natAbs - 1) / 2) +
      harmonic ((lam.natAbs - 1) / 2)) := by
  have hd := Nat.odd_iff.1 hdn
  rw [slope_eq_dg hpar one_pos (by omega), pairSum_one (by omega), pairSum_one (by omega), pairSum_one (by omega), Nat.cast_one,
    dg_add_one (by norm_num), dg_half]
  ring

set_option quotPrecheck false in
/-- The function `f` of display (24), written out: `f(0) = 0` and `f(x) = ψ(x / 2) + γ + 1 / x`. -/
local notation "diffCost " x:max =>
  (if x = 0 then (0 : ℝ) else (Complex.digamma (((x : ℕ) : ℂ) / 2)).re + Real.eulerMascheroniConstant + 1 / ((x : ℕ) : ℝ))

lemma pairSum_two {t : ℕ} (ht : t % 2 = 0) : pairSum t 2 = 2 * diffCost (t / 2) - 2 * Real.eulerMascheroniConstant := by
  obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k := ⟨t / 2, by omega⟩
  rw [pairSum, Nat.mul_div_cancel_left k two_pos]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num [dg_one]
    ring
  · have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h := dg_add_one (x := (k : ℝ) / 2) (by positivity)
    have hd : dg ((k : ℝ) / 2) = (digamma ((k : ℂ) / 2)).re := by rw [dg]; push_cast; rfl
    rw [ite_eq_right hk.ne', ← hd]
    push_cast
    rw [abs_of_nonneg (by linarith), show (1 + (2 * (k : ℝ) + 2) / 2) / 2 = (k : ℝ) / 2 + 1 by ring,
      show (1 + (2 * (k : ℝ) - 2) / 2) / 2 = (k : ℝ) / 2 by ring, h]
    field_simp
    ring

/-- Integral common spin, display (23): `φ'_1(0) = 2 - γ - ∑ f(D_i)`. -/
theorem slope_one {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hdn : Even dn) : slope m dn lam 2 =
    2 - Real.eulerMascheroniConstant - (diffCost (m + dn / 2) + diffCost (m - dn / 2 : ℤ).natAbs + diffCost (lam.natAbs / 2)) := by
  have hd := Nat.even_iff.1 hdn
  rw [slope_eq_dg hpar two_pos (by omega), pairSum_two (by omega), pairSum_two (by omega), pairSum_two (by omega),
    show (2 * m + dn) / 2 = m + dn / 2 by omega, show (2 * m - dn : ℤ).natAbs / 2 = (m - dn / 2 : ℤ).natAbs by omega, Nat.cast_ofNat,
    div_self two_ne_zero, dg_add_one one_pos, dg_one]
  ring

/-- The first values of `f`. -/
theorem diffCost_values : diffCost 1 = 1 - 2 * Real.log 2 ∧ diffCost 2 = 1 / 2 ∧ diffCost 3 = 7 / 3 - 2 * Real.log 2 := by
  have h1 : (digamma ((1 : ℕ) / 2 : ℂ)).re = dg (1 / 2) := by rw [dg]; push_cast; rfl
  have h2 : (digamma ((2 : ℕ) / 2 : ℂ)).re = dg 1 := by rw [dg]; norm_num
  have h3 : (digamma ((3 : ℕ) / 2 : ℂ)).re = dg (1 / 2 + 1) := by rw [dg]; norm_num
  rw [ite_eq_right one_ne_zero, ite_eq_right two_ne_zero, ite_eq_right three_ne_zero, h1, h2, h3, dg_add_one (by norm_num), dg_half, dg_one]
  refine ⟨?_, ?_, ?_⟩ <;> push_cast <;> ring

/-- The remark on `(B - 1/2, B, B, B + 1)`: `φ'_{3/2}(0) - φ'_{1/2}(0) = 16 / 3`. -/
theorem slope_example : slope 0 3 (-1) 3 - slope 0 3 (-1) 1 = 16 / 3 := by
  have e1 := dg_add_one (x := 1 / 2) (by norm_num)
  have e2 := dg_add_one (x := 3 / 2) (by norm_num)
  have e3 := dg_add_one (x := 1) (by norm_num)
  rw [slope_eq_dg (by norm_num) (by norm_num) (by norm_num), slope_eq_dg (by norm_num) (by norm_num) (by norm_num)]
  norm_num [pairSum, abs_of_nonneg, abs_of_neg] at e1 e2 e3 ⊢
  linarith

end PhaseRule.Slope
