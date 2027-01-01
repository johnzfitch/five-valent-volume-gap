/-
Uniqueness of the coefficients of an expansion in even powers at zero, for "Six Coefficients of One Level" (`waves/six.tex`) and "Hearing the
Four Outer Spins" (`phase/inverse.tex`).
-/
import Mathlib

namespace SixCoefficients

open Filter Topology Asymptotics

/-- An even polynomial of degree less than `2N` that is `O(y^(2N))` at zero has only zero coefficients. -/
theorem coeffs_eq_zero {N : ℕ} {a : ℕ → ℝ}
    (h : (fun y : ℝ => ∑ j ∈ Finset.range N, a j * y ^ (2 * j)) =O[𝓝[>] 0] fun y => y ^ (2 * N)) : ∀ j < N, a j = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have h1 : (fun y : ℝ => ∑ i ∈ Finset.range N, a i * y ^ (2 * i)) = fun y => y ^ (2 * j) *
        ∑ i ∈ Finset.range (N - j), a (j + i) * y ^ (2 * i) := by
      ext y
      rw [← Finset.sum_range_add_sum_Ico _ hj.le, Finset.sum_eq_zero (fun i hi => by
        rw [ih i (Finset.mem_range.1 hi) ((Finset.mem_range.1 hi).trans hj), zero_mul]), zero_add, Finset.sum_Ico_eq_sum_range, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h1] at h
    have h2 : Tendsto (fun y : ℝ => ∑ i ∈ Finset.range (N - j), a (j + i) * y ^ (2 * i)) (𝓝[>] 0) (𝓝 (a j)) := by
      have h3 : Continuous fun y : ℝ => ∑ i ∈ Finset.range (N - j), a (j + i) * y ^ (2 * i) := by fun_prop
      have h4 := (h3.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      refine h4.trans_eq ?_
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 (by omega)) (fun i _ hi => by rw [zero_pow (by omega), mul_zero])]
      simp
    have h5 : (fun y : ℝ => ∑ i ∈ Finset.range (N - j), a (j + i) * y ^ (2 * i)) =O[𝓝[>] 0] fun y => y ^ (2 * (N - j)) := by
      have h6 := (isBigO_refl (fun y : ℝ => (y ^ (2 * j))⁻¹) (𝓝[>] 0)).mul h
      refine (h6.congr' ?_ ?_) <;> filter_upwards [self_mem_nhdsWithin] with y hy
      · rw [inv_mul_cancel_left₀ (pow_ne_zero _ (ne_of_gt hy))]
      · rw [show 2 * N = 2 * j + 2 * (N - j) by omega, pow_add, inv_mul_cancel_left₀ (pow_ne_zero _ (ne_of_gt hy))]
    have h7 : Tendsto (fun y : ℝ => y ^ (2 * (N - j))) (𝓝[>] 0) (𝓝 0) := by
      have h8 := ((continuous_pow (M := ℝ) (2 * (N - j))).tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      rwa [zero_pow (by omega)] at h8
    exact tendsto_nhds_unique h2 (h5.trans_tendsto h7)

/-- Two expansions of the same function have the same coefficients. -/
theorem coeffs_unique {N : ℕ} {a b : ℕ → ℝ} {f : ℝ → ℝ}
    (ha : (fun y : ℝ => f y - ∑ j ∈ Finset.range N, a j * y ^ (2 * j)) =O[𝓝[>] 0] fun y => y ^ (2 * N))
    (hb : (fun y : ℝ => f y - ∑ j ∈ Finset.range N, b j * y ^ (2 * j)) =O[𝓝[>] 0] fun y => y ^ (2 * N)) : ∀ j < N, a j = b j := by
  intro j hj
  have h := (hb.sub ha).congr_left (f₂ := fun y => ∑ j ∈ Finset.range N, (a j - b j) * y ^ (2 * j)) fun y => by
    simp only [sub_mul, Finset.sum_sub_distrib]
    ring
  exact sub_eq_zero.1 (coeffs_eq_zero h j hj)

end SixCoefficients
