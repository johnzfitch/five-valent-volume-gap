/-
The quotients of Pochhammer symbols that occur in the Gauss series at `1`, and their limits.
-/
import PhaseRule.SeriesCoeff

namespace PhaseRule.Series

open Complex Filter Topology

/-- `C(n + k, k) n! = (k + 1)_n`. -/
lemma choose_mul_factorial (n k : ℕ) : ((n + k).choose k : ℂ) * n.factorial = (ascPochhammer ℂ n).eval ((k + 1 : ℕ) : ℂ) := by
  rw [← ascPochhammer_eval_cast, ascPochhammer_nat_eq_ascFactorial, Nat.ascFactorial_eq_factorial_mul_choose, add_comm n k,
    Nat.choose_symm_add]
  push_cast
  ring

lemma natCast_ne_neg {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : (m : ℂ) ≠ -n := fun h => by
  have : ((m + n : ℕ) : ℂ) = 0 := by push_cast; rw [h]; ring
  have : m + n = 0 := by exact_mod_cast this
  omega

/-- `(A)_n (B)_n / ((C)_n (m)_n) → Γ(C) Γ(m) / (Γ(A) Γ(B))` for `A + B = C + m`. -/
lemma tendsto_quotient {A B C : ℂ} {m : ℕ} (h : A + B = C + m) (hC : ∀ n : ℕ, C ≠ -n) (hm : 1 ≤ m) :
    Tendsto (fun n => (ascPochhammer ℂ n).eval A * (ascPochhammer ℂ n).eval B /
      ((ascPochhammer ℂ n).eval C * (ascPochhammer ℂ n).eval (m : ℂ))) atTop (𝓝 (Gamma C * Gamma m / (Gamma A * Gamma B))) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h1 := ((tendsto_scaled A).mul (tendsto_scaled B)).div ((tendsto_scaled C).mul (tendsto_scaled m))
    (mul_ne_zero (inv_ne_zero (Gamma_ne_zero hC)) (inv_ne_zero (Gamma_ne_zero (natCast_ne_neg hm))))
  have h2 : (Gamma A)⁻¹ * (Gamma B)⁻¹ / ((Gamma C)⁻¹ * (Gamma m)⁻¹) = Gamma C * Gamma m / (Gamma A * Gamma B) := by
    rw [← mul_inv, ← mul_inv, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : (n : ℂ) ^ A * (n : ℂ) ^ B = (n : ℂ) ^ C * (n : ℂ) ^ (m : ℂ) := by rw [← cpow_add _ _ hn', ← cpow_add _ _ hn', h]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have hc : (n : ℂ) ^ C * (n : ℂ) ^ (m : ℂ) * (n.factorial * n.factorial) ≠ 0 := by simp [cpow_eq_zero_iff, hn, n.factorial_ne_zero]
  simp only [Pi.div_apply, eval_eq_scaled _ hn]
  rw [show scaled A n * ((n : ℂ) ^ A * n.factorial) * (scaled B n * ((n : ℂ) ^ B * n.factorial)) =
      scaled A n * scaled B n * ((n : ℂ) ^ C * (n : ℂ) ^ (m : ℂ) * (n.factorial * n.factorial)) by rw [← e]; ring,
    show scaled C n * ((n : ℂ) ^ C * n.factorial) * (scaled m n * ((n : ℂ) ^ (m : ℂ) * n.factorial)) =
      scaled C n * scaled m n * ((n : ℂ) ^ C * (n : ℂ) ^ (m : ℂ) * (n.factorial * n.factorial)) by ring, mul_div_mul_right _ _ hc]

/-- `(n + 1) (A)_{n+1} (B)_{n+1} / ((C)_{n+1} (n + 1)!) → Γ(C) / (Γ(A) Γ(B))` for `A + B = C`. -/
lemma tendsto_quotient_log {A B C : ℂ} (h : A + B = C) (hC : ∀ n : ℕ, C ≠ -n) :
    Tendsto (fun n : ℕ => (n + 1) * ((ascPochhammer ℂ (n + 1)).eval A * (ascPochhammer ℂ (n + 1)).eval B /
      ((ascPochhammer ℂ (n + 1)).eval C * (n + 1).factorial))) atTop (𝓝 (Gamma C / (Gamma A * Gamma B))) := by
  have h1 := ((tendsto_scaled A).mul (tendsto_scaled B)).div (tendsto_scaled C) (inv_ne_zero (Gamma_ne_zero hC))
  have h2 : (Gamma A)⁻¹ * (Gamma B)⁻¹ / (Gamma C)⁻¹ = Gamma C / (Gamma A * Gamma B) := by
    rw [← mul_inv, div_inv_eq_mul, mul_comm, div_eq_mul_inv]
  rw [h2] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with n hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have e : (n : ℂ) ^ A * (n : ℂ) ^ B = (n : ℂ) ^ C := by rw [← cpow_add _ _ hn', h]
  have hf : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h3 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hc : (n : ℂ) ^ C * (n.factorial * n.factorial) * (n + 1) ≠ 0 := by
    refine mul_ne_zero ?_ h3
    simp [cpow_eq_zero_iff, hn, n.factorial_ne_zero]
  simp only [Pi.div_apply, eval_eq_scaled _ hn, Nat.factorial_succ]
  push_cast
  rw [← mul_div_assoc, show (n + 1 : ℂ) * (scaled A n * ((n : ℂ) ^ A * n.factorial) * (scaled B n * ((n : ℂ) ^ B * n.factorial))) =
      scaled A n * scaled B n * ((n : ℂ) ^ C * (n.factorial * n.factorial) * (n + 1)) by rw [← e]; ring,
    show scaled C n * ((n : ℂ) ^ C * n.factorial) * ((n + 1 : ℂ) * n.factorial) =
      scaled C n * ((n : ℂ) ^ C * (n.factorial * n.factorial) * (n + 1)) by ring, mul_div_mul_right _ _ hc]

end PhaseRule.Series
