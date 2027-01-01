/-
"Two Reflections at Fixed Common Spin", the high end, `J = r`: the integrals `mono k p j i` of `a^j b^i` and their two first-order equations (`CAP.md`, Section 3).
-/
import TwoReflections.RightPsi

namespace TwoReflections.Right.Sph

open Complex MeasureTheory Set Filter Topology Polynomial Alg

noncomputable def ab (j i : ℕ) (t τ θ : ℝ) : ℂ := va 1 t τ θ ^ j * vb 1 t τ θ ^ i

/-- The integrands of the derivatives of `wt k z (ab j i)` in `t`, `τ`, and in `θ` (divided by `i`, without the term from `exp (-ikθ)`). -/
noncomputable def abT (j i : ℕ) (z : ℂ) (t τ θ : ℝ) : ℂ :=
  2 * (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * (((j : ℂ) - i) / 2 * ab j i t τ θ) -
    z * (2 * (va 1 t τ θ * va (-1) t τ θ - vb 1 t τ θ * vb (-1) t τ θ)) * ab j i t τ θ
noncomputable def dab (j i : ℕ) (t τ θ : ℝ) : ℂ :=
  (j * va 1 t τ θ ^ (j - 1) * (cexp t * vb 1 t τ θ) * vb 1 t τ θ ^ i + va 1 t τ θ ^ j * (i * vb 1 t τ θ ^ (i - 1) * (cexp (-t) * va 1 t τ θ))) / 2
noncomputable def abTau (j i : ℕ) (z : ℂ) (t τ θ : ℝ) : ℂ :=
  2 * (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * dab j i t τ θ -
    z * ((cexp t + cexp (-t)) * (va 1 t τ θ * vb (-1) t τ θ + va (-1) t τ θ * vb 1 t τ θ)) * ab j i t τ θ
noncomputable def abTh (j i : ℕ) (z : ℂ) (t τ θ : ℝ) : ℂ :=
  2 * (va 1 t τ θ * va (-1) t τ θ + vb 1 t τ θ * vb (-1) t τ θ) * dab j i t τ θ -
    z * ((cexp t - cexp (-t)) * (vb 1 t τ θ * va (-1) t τ θ - va 1 t τ θ * vb (-1) t τ θ)) * ab j i t τ θ

section Derivatives

variable (j i : ℕ) (k : ℝ) (z : ℂ) (t τ θ : ℝ) {p : ℝ}

theorem ab_t : HasDerivAt (fun t => wt k z (ab j i) t τ θ) (wt k (z + 1) (abT j i z) t τ θ) t := by
  have h := ((va_t 1 t τ θ).fun_pow j).mul ((vb_t 1 t τ θ).fun_pow i)
  refine ((h.mul (cpow_der (size_t t τ θ) (size_pos t τ θ) z)).const_mul (cexp (-(I * k * θ)))).congr_deriv ?_
  simp only [wt, Pi.mul_apply]
  rw [size_split t τ θ z, abT, ab]
  rcases j with _ | j <;> rcases i with _ | i <;> (try simp only [Nat.add_sub_cancel]) <;> push_cast <;> ring

theorem ab_tau : HasDerivAt (fun τ => wt k z (ab j i) t τ θ) (wt k (z + 1) (abTau j i z) t τ θ) τ := by
  have h := ((va_tau 1 t τ θ).fun_pow j).mul ((vb_tau 1 t τ θ).fun_pow i)
  refine ((h.mul (cpow_der (size_tau t τ θ) (size_pos t τ θ) z)).const_mul (cexp (-(I * k * θ)))).congr_deriv ?_
  simp only [wt, Pi.mul_apply]
  rw [size_split t τ θ z, abTau, ab, dab]
  ring

theorem ab_theta : HasDerivAt (fun θ => wt k z (ab j i) t τ θ) (I * (wt k (z + 1) (abTh j i z) t τ θ - k * wt k z (ab j i) t τ θ)) θ := by
  have h := ((va_theta 1 t τ θ).fun_pow j).mul ((vb_theta 1 t τ θ).fun_pow i)
  have h0 : HasDerivAt (fun θ : ℝ => cexp (-(I * k * θ))) (cexp (-(I * k * θ)) * (-(I * k))) θ :=
    (((hasDerivAt_id θ).ofReal_comp.const_mul (I * k)).neg.cexp).congr_deriv (by simp)
  refine (h0.mul (h.mul (cpow_der (size_theta t τ θ) (size_pos t τ θ) z))).congr_deriv ?_
  simp only [wt, Pi.mul_apply]
  rw [size_split t τ θ z, abTh, ab, dab]
  push_cast; ring

/-- The two pointwise identities. -/
theorem ab_first (hz : z = 1 + ((j + 1 + i : ℕ) : ℂ) / 2 - I * p) :
    2 * Real.sinh t * Real.cosh t * wt k (z + 1) (abT (j + 1) i z) t τ θ =
      (2 * Real.sinh t * Real.cosh t * (I * p) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (i + 1)) * wt k z (ab (j + 1) i) t τ θ -
        j * wt k z (ab (j - 1) (i + 2)) t τ θ + 2 * Real.cosh t * wt k (z + 1) (abTh j (i + 1) z) t τ θ -
        2 * Real.sinh t * wt k (z + 1) (abTau j (i + 1) z) t τ θ := by
  obtain ⟨q1, q2⟩ := half_cosh t
  have e0 : cexp t * cexp (-t) = 1 := by rw [← exp_add]; simp
  have q3 : (Real.cosh t : ℂ) = (cexp t + cexp (-t)) / 2 := by rw [q1]; ring
  have q4 : (Real.sinh t : ℂ) = (cexp t - cexp (-t)) / 2 := by rw [q2]; ring
  have e1 : I * p = 1 + ((j + 1 + i : ℕ) : ℂ) / 2 - z := by rw [hz]; ring
  rw [e1]
  simp only [wt]
  rw [size_split t τ θ z, q3, q4]
  simp only [abT, abTau, abTh, dab, ab]
  generalize cexp (t : ℂ) = E at *
  generalize cexp (-(t : ℂ)) = E' at *
  generalize va 1 t τ θ = a
  generalize vb 1 t τ θ = b
  generalize va (-1) t τ θ = a'
  generalize vb (-1) t τ θ = b'
  rcases j with _ | j
  · simp only [Nat.add_sub_cancel]; push_cast; ring
  · simp only [Nat.add_sub_cancel]; push_cast
    linear_combination (-2 * cexp (-(I * k * θ)) * (j + 1) * a ^ j * b ^ (i + 2) * (a * a' + b * b') * (size t τ θ : ℂ) ^ (-(z + 1))) * e0

theorem ab_second (hz : z = 1 + ((j + (i + 1) : ℕ) : ℂ) / 2 - I * p) :
    2 * Real.sinh t * Real.cosh t * wt k (z + 1) (abT j (i + 1) z) t τ θ =
      (-(2 * Real.sinh t * Real.cosh t * (I * p)) - (Real.sinh t ^ 2 + Real.cosh t ^ 2) * (j + 1)) * wt k z (ab j (i + 1)) t τ θ -
        i * wt k z (ab (j + 2) (i - 1)) t τ θ + 2 * Real.cosh t * wt k (z + 1) (abTh (j + 1) i z) t τ θ +
        2 * Real.sinh t * wt k (z + 1) (abTau (j + 1) i z) t τ θ := by
  obtain ⟨q1, q2⟩ := half_cosh t
  have e0 : cexp t * cexp (-t) = 1 := by rw [← exp_add]; simp
  have q3 : (Real.cosh t : ℂ) = (cexp t + cexp (-t)) / 2 := by rw [q1]; ring
  have q4 : (Real.sinh t : ℂ) = (cexp t - cexp (-t)) / 2 := by rw [q2]; ring
  have e1 : I * p = 1 + ((j + (i + 1) : ℕ) : ℂ) / 2 - z := by rw [hz]; ring
  rw [e1]
  simp only [wt]
  rw [size_split t τ θ z, q3, q4]
  simp only [abT, abTau, abTh, dab, ab]
  generalize cexp (t : ℂ) = E at *
  generalize cexp (-(t : ℂ)) = E' at *
  generalize va 1 t τ θ = a
  generalize vb 1 t τ θ = b
  generalize va (-1) t τ θ = a'
  generalize vb (-1) t τ θ = b'
  rcases i with _ | i
  · simp only [Nat.add_sub_cancel]; push_cast; ring
  · simp only [Nat.add_sub_cancel]; push_cast
    linear_combination (-2 * cexp (-(I * k * θ)) * (i + 1) * a ^ (j + 2) * b ^ i * (a * a' + b * b') * (size t τ θ : ℂ) ^ (-(z + 1))) * e0

end Derivatives

end TwoReflections.Right.Sph
