/-
The bound states of `H_m = -d²/dx² - (m² - 1/4) / cosh² x` and the positivity of `H_m` on their complement: the one-dimensional input of the
corner estimate (Section 3 of "Four Outer Spins at Fixed Differences", `patterns.tex`). Notes on the proof are in `CORNER.md`.
-/
import Mathlib
import HalfStrip.BoundStatesForm

namespace HalfStrip.Corner

open MeasureTheory Set
open scoped ContDiff

/-! ### FROZEN statement -/

/-- There are `m` orthonormal bound states `u₀, …, u_{m-1}` with the energies `-(j + 1/2)²`, and with their negative energies removed the quadratic
form of `H_m` is nonnegative. -/
theorem exists_bound_states (m : ℕ) : ∃ u : Fin m → ℝ → ℝ,
    (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j x, deriv (deriv (u j)) x + ((m : ℝ) ^ 2 - 1 / 4) / Real.cosh x ^ 2 * u j x = ((j : ℝ) + 1 / 2) ^ 2 * u j x) ∧
      (∃ C, ∀ j x, |u j x| ≤ C / √(Real.cosh x) ∧ |deriv (u j) x| ≤ C / √(Real.cosh x)) ∧
      (∀ i j, ∫ x, u i x * u j x = if i = j then 1 else 0) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
        0 ≤ (∫ x, deriv f x ^ 2) - ((m : ℝ) ^ 2 - 1 / 4) * (∫ x, f x ^ 2 / Real.cosh x ^ 2) +
          ∑ j : Fin m, ((j : ℝ) + 1 / 2) ^ 2 * (∫ x, f x * u j x) ^ 2 := by
  obtain ⟨u, hu⟩ := BoundStates.exists_good m
  choose C₁ hC₁ using fun j => BoundStates.D.bound (u j)
  choose C₂ hC₂ using fun j => BoundStates.D.bound (BoundStates.dd (u j))
  have hC : ∀ j, |C₁ j| ≤ ∑ j, (|C₁ j| + |C₂ j|) ∧ |C₂ j| ≤ ∑ j, (|C₁ j| + |C₂ j|) := fun j => by
    have h := Finset.single_le_sum (f := fun j => |C₁ j| + |C₂ j|) (fun j _ => by positivity) (Finset.mem_univ j)
    constructor <;> linarith [abs_nonneg (C₁ j), abs_nonneg (C₂ j)]
  refine ⟨fun j => u j, fun j => BoundStates.D.contDiff (u j), fun j x => ?_, ⟨∑ j, (|C₁ j| + |C₂ j|), fun j x => ⟨?_, ?_⟩⟩, hu.orth,
    fun f hf hc => ?_⟩
  · have h : -deriv (deriv (u j : ℝ → ℝ)) x - ((m : ℝ) ^ 2 - 1 / 4) *
        ((u j : ℝ → ℝ) x - Real.tanh x * (Real.tanh x * (u j : ℝ → ℝ) x)) = -(((j : ℝ) + 1 / 2) ^ 2) * (u j : ℝ → ℝ) x :=
      congrFun (congrArg Subtype.val (hu.eig j)) x
    rw [div_eq_mul_one_div, ← BoundStates.one_sub_tanh_sq]
    linear_combination -h
  · exact (hC₁ j x).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC j).1) (BoundStates.w_pos x).le)
  · exact (hC₂ j x).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC j).2) (BoundStates.w_pos x).le)
  · have h := hu.pos ⟨f, BoundStates.mem_D_of_compact hf hc⟩
    rw [BoundStates.ip_opH] at h
    exact h

end HalfStrip.Corner
