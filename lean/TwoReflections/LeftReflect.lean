/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the quotient of the two amplitudes is the frozen `reflLeft`.
-/
import TwoReflections.LeftDefs

namespace TwoReflections.Left

open Complex

lemma sin_int_sub (z : ℂ) (n : ℤ) : sin (n * Real.pi - z) = -((-1) ^ n * sin z) := by
  simpa only [Complex.sin_neg, mul_neg, Int.cast_negOnePow] using Complex.sin_antiperiodic.int_mul_sub_eq n

/-- `H_(-e) = (-1)^e H_e` for an integer `e`. -/
lemma gammaH_neg {p : ℝ} (hp : p ≠ 0) (e : ℤ) : gammaH (-e) p = (-1) ^ e * gammaH e p := by
  have ne : ∀ (a q : ℝ), q ≠ 0 → Gamma ((a + q * I) / 2) ≠ 0 := fun a q hq => half_Gamma_ne (y := q * I) (by simpa using hq) a
  have a1 := ne (1 + e) p hp
  have a2 := ne (1 + e) (-p) (neg_ne_zero.2 hp)
  have a3 := ne (1 - e) (-p) (neg_ne_zero.2 hp)
  have g1 := Gamma_mul_Gamma_one_sub ((1 + e + p * I) / 2)
  have g2 := Gamma_mul_Gamma_one_sub ((1 + e - p * I) / 2)
  have s1 : sin (Real.pi * ((1 + e + p * I) / 2)) = (-1) ^ e * sin (Real.pi * ((1 + e - p * I) / 2)) := by
    have := sin_int_sub (Real.pi * ((1 + e - p * I) / 2)) (1 + e)
    rw [show ((1 + e : ℤ) : ℂ) * Real.pi - Real.pi * ((1 + e - p * I) / 2) = Real.pi * ((1 + e + p * I) / 2) by push_cast; ring] at this
    rw [this, zpow_add₀ (by norm_num)]
    ring
  have q : ((-1 : ℂ) ^ e)⁻¹ = (-1) ^ e := by rcases Int.even_or_odd e with h | h <;> simp [h.neg_one_zpow]
  have r1 : (1 - (1 + e + p * I) / 2 : ℂ) = (1 - e - p * I) / 2 := by ring
  have r2 : (1 - (1 + e - p * I) / 2 : ℂ) = (1 - e + p * I) / 2 := by ring
  rw [r1, s1, div_mul_eq_div_div_swap, div_eq_mul_inv _ ((-1 : ℂ) ^ e), q, ← g2, r2] at g1
  push_cast at a1 a2 a3
  rw [show (1 + e + -p * I : ℂ) = 1 + e - p * I by ring] at a2
  rw [show (1 - e + -p * I : ℂ) = 1 - e - p * I by ring] at a3
  rw [gammaH, gammaH]
  push_cast
  rw [show (1 + -e + p * I : ℂ) = 1 - e + p * I by ring, show (1 + -e - p * I : ℂ) = 1 - e - p * I by ring]
  have q2 : ((-1 : ℂ) ^ e) * (-1) ^ e = 1 := by rcases Int.even_or_odd e with h | h <;> simp [h.neg_one_zpow]
  rw [div_eq_iff a3, mul_div_assoc', div_mul_eq_mul_div, eq_div_iff a2]
  linear_combination (-(-1 : ℂ) ^ e) * g1 - Gamma ((1 + e - p * I) / 2) * Gamma ((1 - e + p * I) / 2) * q2

/-- **The reflection coefficient for `J = r`.** -/
theorem refl_shape {S a dn : ℕ} (hS : 0 < S) (hpar : dn % 2 = S % 2) {p : ℝ} (hp : p ≠ 0) :
    -reflLeft S a dn S p = (-1) ^ S * (shape (S / 2) (S / 2 - a + dn / 2) (S / 2 - a - dn / 2) (S / 2 + p * I) /
      shape (S / 2) (S / 2 - a + dn / 2) (S / 2 - a - dn / 2) (S / 2 - p * I)) := by
  have hSr : (0 : ℝ) < S / 2 := by positivity
  have hq := shape_quotient (S / 2) a (dn / 2) (p * I)
  have c : ((S / 2 : ℝ) : ℂ) = S / 2 := by push_cast; rfl
  rw [c] at hq
  rw [hq]
  have hwv : gammaWV (S / 2) (S / 2) p = Gamma (S / 2 + p * I) / Gamma (S / 2 - p * I) := by
    have pos : ∀ (b q : ℝ), 0 < b → Gamma (b + q * I) ≠ 0 := fun b q hb => Gamma_ne_zero_of_re_pos (by simpa using hb)
    have h1 := pos (S / 2 + 1) p (by linarith)
    have h2 := pos (S / 2 + 1) (-p) (by linarith)
    have h3 := pos (S / 2) (-p) hSr
    push_cast at h1 h2 h3
    rw [show (S / 2 + 1 + -p * I : ℂ) = S / 2 + 1 - p * I by ring] at h2
    rw [show (S / 2 + -p * I : ℂ) = S / 2 - p * I by ring] at h3
    rw [gammaWV]
    push_cast
    rw [show (1 + S / 2 + p * I : ℂ) = S / 2 + 1 + p * I by ring, show (1 + S / 2 - p * I : ℂ) = S / 2 + 1 - p * I by ring]
    generalize Gamma (S / 2 + 1 + p * I : ℂ) = A at *
    generalize Gamma (S / 2 + 1 - p * I : ℂ) = B at *
    generalize Gamma (S / 2 - p * I : ℂ) = D at *
    field_simp
  obtain ⟨e1, he1⟩ : ∃ e : ℤ, 2 * e = 2 * a - dn - S := ⟨(2 * a - dn - S) / 2, by omega⟩
  have r1 : (dn / 2 - a + S / 2 : ℝ) = -(e1 : ℤ) := by
    have : ((2 * e1 : ℤ) : ℝ) = ((2 * a - dn - S : ℤ) : ℝ) := by rw [he1]
    push_cast at this; linarith
  have r2 : (dn / 2 - a - S / 2 : ℝ) = -((e1 + S : ℤ) : ℝ) := by push_cast at r1 ⊢; linarith
  have H1 : ∀ l : ℝ, (gammaH l p)⁻¹ = Gamma ((1 + l - p * I) / 2) / Gamma ((1 + l + p * I) / 2) := fun l => by rw [gammaH, inv_div]
  rw [reflLeft, neg_div, neg_neg, hwv, r1, r2, gammaH_neg hp, gammaH_neg hp]
  have i1 := H1 (a - dn / 2 + S / 2)
  have i2 := H1 (a - dn / 2 - S / 2)
  have i3 := H1 (a + dn / 2 + S / 2)
  have i4 := H1 (a + dn / 2 - S / 2)
  have f1 : (((e1 + S : ℤ)) : ℝ) = a - dn / 2 + S / 2 := by linarith
  have f2 : ((e1 : ℤ) : ℝ) = a - dn / 2 - S / 2 := by linarith
  rw [f1, f2, show (dn / 2 + a - S / 2 : ℝ) = a + dn / 2 - S / 2 by ring, show (dn / 2 + a + S / 2 : ℝ) = a + dn / 2 + S / 2 by ring]
  push_cast at i1 i2 i3 i4 ⊢
  rw [← i1, ← i2, ← i3, ← i4]
  have q : ((-1 : ℂ) ^ (e1 + S) * (-1) ^ e1)⁻¹ = (-1) ^ S := by
    rw [zpow_add₀ (by norm_num), zpow_natCast]
    rcases Int.even_or_odd e1 with h | h <;> rcases Nat.even_or_odd S with h' | h' <;> simp [h.neg_one_zpow, h'.neg_one_pow]
  rw [← q]
  simp only [div_eq_mul_inv, mul_inv]
  ring

end TwoReflections.Left
