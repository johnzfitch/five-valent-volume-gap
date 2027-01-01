/-
"Two Reflections at Fixed Common Spin", the left problem: three identities for the coefficients of `(1 + X)^((S + R) / 2) (1 - X)^((S - R) / 2)`.
-/
import TwoReflections.LeftDefs

namespace TwoReflections.Left

open Polynomial

/-- The polynomial of the profile. -/
noncomputable def pol (S R : ℕ) : ℤ[X] := (1 + X : ℤ[X]) ^ ((S + R) / 2) * (1 - X) ^ ((S - R) / 2)

/-- The coefficient, and the one before it. -/
noncomputable def pr (S R j : ℕ) : ℂ := (profile S R j : ℂ)
noncomputable def pm (S R j : ℕ) : ℂ := if j = 0 then 0 else pr S R (j - 1)

lemma pow_deriv (q : ℤ[X]) (n : ℕ) : q * derivative (q ^ n) = n * derivative q * q ^ n := by
  rcases n with _ | n
  · simp
  · rw [derivative_pow_succ, pow_succ]; push_cast; rw [map_add, map_natCast, map_one]; ring

variable {S R : ℕ}

lemma pol_deriv (hRS : R ≤ S) (hR : R % 2 = S % 2) : (1 - X ^ 2) * derivative (pol S R) = ((R : ℤ[X]) - (S : ℤ[X]) * X) * pol S R := by
  have h1 := pow_deriv (1 + X) ((S + R) / 2)
  have h2 := pow_deriv (1 - X) ((S - R) / 2)
  have d1 : derivative (1 + X : ℤ[X]) = 1 := by simp
  have d2 : derivative (1 - X : ℤ[X]) = -1 := by simp
  rw [d1] at h1
  rw [d2] at h2
  have a1 : ((((S + R) / 2 : ℕ) : ℤ[X])) + ((S - R) / 2 : ℕ) = S := by rw [← Nat.cast_add]; congr 1; omega
  have a2 : ((((S + R) / 2 : ℕ) : ℤ[X])) - ((S - R) / 2 : ℕ) = R := by
    have : (((S + R) / 2 : ℕ) : ℤ[X]) = ((S - R) / 2 : ℕ) + R := by rw [← Nat.cast_add]; congr 1; omega
    rw [this]; ring
  rw [pol, derivative_mul, ← a1, ← a2]
  linear_combination (1 - X) * (1 - X) ^ ((S - R) / 2) * h1 + (1 + X) * (1 + X) ^ ((S + R) / 2) * h2

lemma pol_step (hRS : R ≤ S) (hR : R % 2 = S % 2) : pol (S + 2) R = (1 - X ^ 2) * pol S R := by
  unfold pol
  rw [show (S + 2 + R) / 2 = (S + R) / 2 + 1 by omega, show (S + 2 - R) / 2 = (S - R) / 2 + 1 by omega]; ring

lemma coeff_X (q : ℤ[X]) (j : ℕ) : (X * q).coeff j = if j = 0 then 0 else q.coeff (j - 1) := by
  rcases j with _ | j
  · simp
  · rw [coeff_X_mul]; simp

/-- The three-term equation. -/
lemma pr_three (hRS : R ≤ S) (hR : R % 2 = S % 2) (j : ℕ) : ((j : ℂ) + 1) * pr S R (j + 1) + (S - j + 1) * pm S R j = R * pr S R j := by
  have h : derivative (pol S R) = X * (X * derivative (pol S R)) + ((R : ℤ[X]) * pol S R - (S : ℤ[X]) * (X * pol S R)) := by linear_combination pol_deriv hRS hR
  have h2 := congrArg (fun q => coeff q j) h
  simp only [coeff_add, coeff_sub, ← C_eq_natCast, coeff_C_mul, coeff_X, coeff_derivative] at h2
  have h3 : ((j : ℤ) + 1) * profile S R (j + 1) + (S - j + 1) * (if j = 0 then 0 else profile S R (j - 1)) = R * profile S R j := by
    unfold profile
    unfold pol at h2
    rcases j with _ | _ | j
    · simp at h2 ⊢; linarith
    · simp at h2 ⊢; linarith
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel] at h2 ⊢
      push_cast at h2 ⊢
      linear_combination h2
  unfold pm pr
  have h4 := congrArg (Int.cast (R := ℂ)) h3
  push_cast at h4
  rw [← h4]

/-- The next profile. -/
lemma pr_step (hRS : R ≤ S) (hR : R % 2 = S % 2) (j : ℕ) : pr (S + 2) R j = pr S R j - if j < 2 then 0 else pr S R (j - 2) := by
  have h := congrArg (fun q => coeff q j) (pol_step hRS hR)
  rw [show (1 - X ^ 2) * pol S R = pol S R - X * (X * pol S R) by ring] at h
  simp only [coeff_sub, coeff_X] at h
  unfold pr
  have h2 : profile (S + 2) R j = profile S R j - if j < 2 then 0 else profile S R (j - 2) := by
    unfold profile
    unfold pol at h
    rw [h]
    rcases j with _ | _ | j <;> simp
  rw [h2]; split_ifs <;> push_cast <;> ring

/-- The combination that belongs to the lowering operator. -/
noncomputable def zz (S R j : ℕ) : ℂ := S * (S - j + 1) * pm S R j - j * R * pr S R j

lemma zz_step (hRS : R ≤ S) (hR : R % 2 = S % 2) (j : ℕ) : zz (S + 2) R j = ((S + 2 : ℂ) ^ 2 - R ^ 2) * pm S R j := by
  have hd := pol_deriv hRS hR
  have hs := pol_step hRS hR
  have hp : derivative (pol (S + 2) R) = ((R : ℤ[X]) - ((S : ℤ[X]) + 2) * X) * pol S R := by
    rw [hs, derivative_mul, hd]; simp; ring
  have h : -((S : ℤ[X]) + 2) * derivative (pol (S + 2) R) + (R : ℤ[X]) * (((S : ℤ[X]) + 2) * pol (S + 2) R - X * derivative (pol (S + 2) R)) = (((S : ℤ[X]) + 2) ^ 2 - (R : ℤ[X]) ^ 2) * (X * pol S R) := by
    rw [hp, hs]; ring
  have e1 : ((S : ℤ[X]) + 2) = C ((S : ℤ) + 2) := by simp
  have e2 : ((S : ℤ[X]) + 2) ^ 2 - (R : ℤ[X]) ^ 2 = C (((S : ℤ) + 2) ^ 2 - (R : ℤ) ^ 2) := by simp
  rw [e2, e1, ← C_neg, ← C_eq_natCast] at h
  have h2 := congrArg (fun q => coeff q j) h
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X, coeff_derivative] at h2
  have h3 : -((S : ℤ) + 2) * (profile (S + 2) R (j + 1) * (j + 1)) + R * ((S + 2) * profile (S + 2) R j - j * profile (S + 2) R j) =
      ((S + 2) ^ 2 - R ^ 2) * (if j = 0 then 0 else profile S R (j - 1)) := by
    unfold profile
    unfold pol at h2
    rw [← h2]
    rcases j with _ | j
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false, Nat.add_sub_cancel]
      push_cast; ring
  have h4 := congrArg (Int.cast (R := ℂ)) h3
  have T := pr_three (S := S + 2) (R := R) (by omega) (by omega) j
  have e3 : ((if j = 0 then 0 else profile S R (j - 1) : ℤ) : ℂ) = pm S R j := by unfold pm pr; split_ifs <;> simp
  push_cast [e3] at h4 T
  rw [zz, ← h4]
  push_cast
  change ((S : ℂ) + 2) * (S + 2 - j + 1) * pm (S + 2) R j - j * R * pr (S + 2) R j = -(S + 2) * (pr (S + 2) R (j + 1) * (j + 1)) + R * ((S + 2) * pr (S + 2) R j - j * pr (S + 2) R j)
  linear_combination (S + 2 : ℂ) * T

/-- For `J = r` the profile is binomial. -/
lemma pr_self (S j : ℕ) : pr S S j = S.choose j := by
  unfold pr profile
  rw [show (S + S) / 2 = S by omega, show (S - S) / 2 = 0 by omega, pow_zero, mul_one, coeff_one_add_X_pow]; simp

lemma zz_self (S j : ℕ) : zz S S j = 0 := by
  unfold zz pm
  rcases j with _ | j
  · simp
  · rw [ite_eq_right (by omega), pr_self, pr_self, Nat.add_sub_cancel]
    have h := Nat.choose_succ_right_eq S j
    by_cases hj : j ≤ S
    · have e : ((S - j : ℕ) : ℂ) = S - j := by push_cast [Nat.cast_sub hj]; rfl
      have h2 : ((S.choose (j + 1) : ℕ) : ℂ) * (j + 1) = S.choose j * (S - j) := by rw [← e]; exact_mod_cast h
      push_cast
      linear_combination -(S : ℂ) * h2
    · rw [Nat.choose_eq_zero_of_lt (by omega : S < j + 1), Nat.choose_eq_zero_of_lt (by omega : S < j)]; simp

lemma pr_out (hRS : R ≤ S) (hR : R % 2 = S % 2) {j : ℕ} (hj : S < j) : pr S R j = 0 := by
  unfold pr profile
  rw [coeff_eq_zero_of_natDegree_lt, Int.cast_zero]
  refine lt_of_le_of_lt (natDegree_mul_le.trans (add_le_add (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (by compute_degree : natDegree (1 + X : ℤ[X]) ≤ 1)))
    (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (by compute_degree : natDegree (1 - X : ℤ[X]) ≤ 1))))) ?_
  omega

end TwoReflections.Left
