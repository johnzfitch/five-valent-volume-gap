/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Proposition 2.2: the phases for the parities of `R`, `2n` and `λ`.
All numbers `μ, μ⁻¹, αβ, κ⁻¹` are real multiples of one number `ω ∈ {1, i}`.
-/
import Mathlib

namespace PhaseRule.LinearTest

open Complex

theorem exp_pi_nat (a : ℕ) : exp (Real.pi * I * a) = (-1) ^ a := by
  rw [show (Real.pi * I * a : ℂ) = a * (Real.pi * I) by ring, exp_nat_mul, exp_pi_mul_I]

theorem exp_pi_int (a : ℤ) : exp (Real.pi * I * a) = (-1) ^ a := by
  rw [show (Real.pi * I * a : ℂ) = a * (Real.pi * I) by ring, exp_int_mul, exp_pi_mul_I]

theorem exp_half : exp (Real.pi * I * (1 / 2)) = I := by
  rw [show (Real.pi * I * (1 / 2) : ℂ) = Real.pi / 2 * I by ring, exp_pi_div_two_mul_I]

theorem sq_neg_one_pow (a : ℕ) : ((-1 : ℝ) ^ a) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem sq_neg_one_zpow (a : ℤ) : ((-1 : ℝ) ^ a) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul]; norm_num

theorem exists_param {m dn R : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hR : R % 2 = dn % 2) {p : ℝ} (hp : 0 < p) :
    ∃ (ω : ℂ) (s e t r : ℝ), ω ≠ 0 ∧ normSq ω = 1 ∧ (e : ℂ) * ω ^ 2 = 1 ∧ exp (Real.pi * I * (R / 2 + p * I)) = ω * s ∧ s ≠ 0 ∧ s ^ 2 ≠ 1 ∧
      e ^ 2 = 1 ∧ t ^ 2 = 1 ∧ r ^ 2 = 1 ∧
      exp (Real.pi * I * (1 / 2 + ((m : ℝ) : ℂ))) * exp (Real.pi * I * (1 / 2 + ((dn / 2 : ℝ) : ℂ))) = ω * t ∧
      exp (Real.pi * I * (((lam : ℝ) : ℂ) / 2 + 1)) * ω = r ∧ (Even dn → e = 1) ∧ (¬Even dn → e = -1) := by
  have hx : ∀ a : ℕ, ((-1 : ℝ) ^ a * Real.exp (-(Real.pi * p))) ≠ 0 := fun a => mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_pos _).ne'
  have hx1 : ∀ a : ℕ, ((-1 : ℝ) ^ a * Real.exp (-(Real.pi * p))) ^ 2 ≠ 1 := fun a h => by
    rw [mul_pow, sq_neg_one_pow, one_mul] at h
    have h1 : Real.exp (-(Real.pi * p)) < 1 := by
      rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by have := mul_pos Real.pi_pos hp; linarith)
    have h2 := Real.exp_pos (-(Real.pi * p))
    nlinarith
  have hI : ∀ x : ℂ, exp (Real.pi * I * (x + p * I)) = exp (Real.pi * I * x) * exp (-(Real.pi * p)) := fun x => by
    rw [← exp_add]; congr 1; linear_combination (Real.pi * p : ℂ) * I_sq
  have hI2 := I_sq
  rcases Nat.even_or_odd' dn with ⟨b, rfl | rfl⟩
  · obtain ⟨a, rfl⟩ : ∃ a, R = 2 * a := ⟨R / 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, lam = 2 * l := ⟨lam / 2, by push_cast at hpar; omega⟩
    refine ⟨1, (-1) ^ a * Real.exp (-(Real.pi * p)), 1, -(-1) ^ (m + b), (-1) ^ (l + 1), one_ne_zero, by simp, by simp, ?_, hx a, hx1 a, by norm_num,
      by rw [neg_sq, sq_neg_one_pow], sq_neg_one_zpow _, ?_, ?_, fun _ => rfl, fun h => absurd (even_two_mul b) h⟩
    · rw [hI, show (((2 * a : ℕ) : ℂ) / 2) = a by push_cast; ring, exp_pi_nat]; push_cast; ring
    · rw [mul_add, exp_add, mul_add, exp_add, exp_half, show (((((2 * b : ℕ) : ℝ) / 2 : ℝ)) : ℂ) = (b : ℂ) by push_cast; ring, ofReal_natCast,
        exp_pi_nat, exp_pi_nat]
      push_cast; rw [pow_add]; linear_combination ((-1 : ℂ) ^ m * (-1) ^ b) * hI2
    · rw [show ((((2 * l : ℤ) : ℝ) : ℂ) / 2 + 1) = ((l + 1 : ℤ) : ℂ) by push_cast; ring, exp_pi_int]; push_cast; ring
  · obtain ⟨a, rfl⟩ : ∃ a, R = 2 * a + 1 := ⟨R / 2, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, lam = 2 * l + 1 := ⟨lam / 2, by push_cast at hpar; omega⟩
    refine ⟨I, (-1) ^ a * Real.exp (-(Real.pi * p)), -1, -(-1) ^ (m + b), -(-1) ^ (l + 1), I_ne_zero, by simp, by simp, ?_, hx a, hx1 a, by norm_num,
      by rw [neg_sq, sq_neg_one_pow], by rw [neg_sq, sq_neg_one_zpow], ?_, ?_,
      fun h => absurd h (Nat.not_even_iff_odd.2 (odd_two_mul_add_one b)), fun _ => rfl⟩
    · rw [hI, show (((2 * a + 1 : ℕ) : ℂ) / 2) = a + 1 / 2 by push_cast; ring, mul_add, exp_add, exp_pi_nat, exp_half]; push_cast; ring
    · rw [mul_add, exp_add, exp_half, show (1 / 2 + (((((2 * b + 1 : ℕ) : ℝ) / 2 : ℝ)) : ℂ)) = ((b + 1 : ℕ) : ℂ) by push_cast; ring, ofReal_natCast,
        exp_pi_nat, exp_pi_nat]
      push_cast; rw [pow_add, pow_succ]; ring
    · rw [show ((((2 * l + 1 : ℤ) : ℝ) : ℂ) / 2 + 1) = ((l + 1 : ℤ) : ℂ) + 1 / 2 by push_cast; ring, mul_add, exp_add, exp_pi_int, exp_half]
      push_cast; linear_combination ((-1 : ℂ) ^ (l + 1)) * hI2

end PhaseRule.LinearTest
