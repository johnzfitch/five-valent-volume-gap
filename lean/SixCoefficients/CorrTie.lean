/-
"Six Coefficients of One Level" (`six.tex`), Section 3: rational bounds for `ζ(3)` and the numbers of the tie between `r = 6` and `r = 8` for the
doubled differences `10, 10, 70`.
-/
import SixCoefficients.CorrZeta

namespace SixCoefficients.Corr

open ConservedQuantity PhaseRule Filter Topology

/-! ### Bounds for `ζ(3)` -/

/-- The partial sums. -/
noncomputable def cubeSum (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, 1 / ((k : ℝ) + 1) ^ 3

lemma tendsto_cubeSum : Tendsto cubeSum atTop (𝓝 zeta3) := hasSum_zeta3.tendsto_sum_nat

lemma tendsto_inv_quad {f : ℕ → ℝ} (hf : ∀ n : ℕ, (n : ℝ) ≤ f n) : Tendsto (fun n => 1 / f n) atTop (𝓝 0) := by
  simp only [one_div]
  exact (tendsto_atTop_mono hf tendsto_natCast_atTop_atTop).inv_tendsto_atTop

lemma zeta3_le (n : ℕ) (hn : 0 < n) : zeta3 ≤ cubeSum n + 1 / (2 * n * (n + 1)) := by
  have h1 : ∀ m : ℕ, cubeSum (n + m) + 1 / (2 * ((n + m : ℕ) : ℝ) * ((n + m : ℕ) + 1)) ≤ cubeSum n + 1 / (2 * n * (n + 1)) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      refine le_trans ?_ ih
      have hx : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n + m)
      rw [← add_assoc, cubeSum, Finset.sum_range_succ, ← cubeSum]
      push_cast at hx ⊢
      generalize (n : ℝ) + m = x at hx ⊢
      have : 1 / (2 * x * (x + 1)) - 1 / (2 * (x + 1) * (x + 1 + 1)) - 1 / (x + 1) ^ 3 = 1 / (x * (x + 1) ^ 3 * (x + 2)) := by
        field_simp
        ring
      have h2 : 0 < 1 / (x * (x + 1) ^ 3 * (x + 2)) := by positivity
      linarith
  have h2 : Tendsto (fun m : ℕ => cubeSum (m + n) + 1 / (2 * ((m + n : ℕ) : ℝ) * ((m + n : ℕ) + 1))) atTop (𝓝 (zeta3 + 0)) :=
    ((tendsto_cubeSum.add (tendsto_inv_quad (f := fun n : ℕ => 2 * (n : ℝ) * (n + 1)) fun n => by
      nlinarith [n.cast_nonneg (α := ℝ)])).comp (tendsto_add_atTop_nat n))
  rw [add_zero] at h2
  exact le_of_tendsto' h2 fun m => by simpa only [add_comm m n] using h1 m

lemma le_zeta3 (n : ℕ) : cubeSum n + 1 / (2 * ((n : ℝ) ^ 2 + n + 1)) ≤ zeta3 := by
  have h1 : Monotone fun m : ℕ => cubeSum m + 1 / (2 * ((m : ℝ) ^ 2 + m + 1)) := monotone_nat_of_le_succ fun m => by
    have hx : (0 : ℝ) ≤ m := m.cast_nonneg
    rw [cubeSum, cubeSum, Finset.sum_range_succ, ← cubeSum]
    push_cast
    generalize (m : ℝ) = x at hx ⊢
    have : 1 / (x + 1) ^ 3 + 1 / (2 * ((x + 1) ^ 2 + (x + 1) + 1)) - 1 / (2 * (x ^ 2 + x + 1)) =
        ((x + 1) ^ 2 + 1) / ((x + 1) ^ 3 * ((x + 1) ^ 2 + (x + 1) + 1) * (x ^ 2 + x + 1)) := by
      field_simp
      ring
    have h2 : 0 < ((x + 1) ^ 2 + 1) / ((x + 1) ^ 3 * ((x + 1) ^ 2 + (x + 1) + 1) * (x ^ 2 + x + 1)) := by positivity
    linarith
  have h2 : Tendsto (fun m : ℕ => cubeSum m + 1 / (2 * ((m : ℝ) ^ 2 + m + 1))) atTop (𝓝 (zeta3 + 0)) :=
    tendsto_cubeSum.add (tendsto_inv_quad (f := fun n : ℕ => 2 * ((n : ℝ) ^ 2 + n + 1)) fun n => by nlinarith [n.cast_nonneg (α := ℝ)])
  rw [add_zero] at h2
  exact h1.ge_of_tendsto h2 n

lemma zeta3_bounds : (1.20205 : ℝ) < zeta3 ∧ zeta3 < 1.20206 := by
  constructor
  · refine lt_of_lt_of_le ?_ (le_zeta3 20)
    norm_num [cubeSum, Finset.sum_range_succ]
  · refine lt_of_le_of_lt (zeta3_le 20 (by norm_num)) ?_
    norm_num [cubeSum, Finset.sum_range_succ]

/-! ### The tie -/

lemma psi_nat (n : ℕ) : psi (1 + n) = -Real.eulerMascheroniConstant + ∑ k ∈ Finset.range n, 1 / (1 + (k : ℝ)) := by
  have h : (psi 1 : ℂ) = -(Real.eulerMascheroniConstant : ℂ) := by
    rw [psi, ← PhaseAux.digamma_ofReal one_pos, Complex.ofReal_one, Complex.digamma_one]
  rw [psi_add_nat one_pos, show psi 1 = -Real.eulerMascheroniConstant by exact_mod_cast h]

lemma psi2_nat (n : ℕ) : psi2 (1 + n) = -2 * zeta3 + ∑ k ∈ Finset.range n, 2 / (1 + (k : ℝ)) ^ 3 := by
  rw [psi2_add_nat one_pos, psi2_one]

lemma coeffOf_zero (t : Fin 3 → ℕ) (R : ℕ) : coeffOf t R 0 = 2 * (psi (R / 2) + psi (R / 2 + 1)) -
    1 / 2 * ∑ i, (psi ((1 + ((t i : ℝ) + R) / 2) / 2) + psi ((1 + |(t i : ℝ) - R| / 2) / 2)) := by
  rw [coeffOf, sum_argsOf]
  simp

theorem tie_first : coeffOf ![10, 10, 70] 12 0 = -(Real.eulerMascheroniConstant - 1749986569 / 465585120) ∧
    coeffOf ![10, 10, 70] 16 0 = -(Real.eulerMascheroniConstant - 1749986569 / 465585120) := by
  have h0 := psi_nat 0
  have h1 := psi_nat 1
  have h5 := psi_nat 5
  have h6 := psi_nat 6
  have h7 := psi_nat 7
  have h8 := psi_nat 8
  have h13 := psi_nat 13
  have h14 := psi_nat 14
  have h20 := psi_nat 20
  have h21 := psi_nat 21
  norm_num [Finset.sum_range_succ] at h0 h1 h5 h6 h7 h8 h13 h14 h20 h21
  rw [coeffOf_zero, coeffOf_zero, Fin.sum_univ_three, Fin.sum_univ_three]
  constructor
  · norm_num [abs_of_nonneg, abs_of_neg, h0, h5, h6, h14, h20]
    ring
  · norm_num [abs_of_nonneg, abs_of_neg, h1, h6, h7, h8, h13, h21]
    ring

/-- The difference of the two second corrections. -/
lemma tie_second_bounds : 110592 * (coeffOf ![10, 10, 70] 16 1 - coeffOf ![10, 10, 70] 12 1) ∈ Set.Ioo (60.442 : ℝ) 60.47 := by
  have h0 := psi2_nat 0
  have h1 := psi2_nat 1
  have h5 := psi2_nat 5
  have h6 := psi2_nat 6
  have h7 := psi2_nat 7
  have h8 := psi2_nat 8
  have h13 := psi2_nat 13
  have h14 := psi2_nat 14
  have h20 := psi2_nat 20
  have h21 := psi2_nat 21
  norm_num [Finset.sum_range_succ] at h0 h1 h5 h6 h7 h8 h13 h14 h20 h21
  have e1 := coeffOf_one ![10, 10, 70] (R := 12) (by norm_num)
  have e2 := coeffOf_one ![10, 10, 70] (R := 16) (by norm_num)
  rw [Fin.sum_univ_three] at e1 e2
  norm_num [abs_of_nonneg, abs_of_neg, h0, h5, h6, h14, h20] at e1
  norm_num [abs_of_nonneg, abs_of_neg, h1, h6, h7, h8, h13, h21] at e2
  obtain ⟨z1, z2⟩ := zeta3_bounds
  constructor <;> linarith

theorem tie_second : (48 * Real.pi) ^ 3 * (coeffOf ![10, 10, 70] 16 1 - coeffOf ![10, 10, 70] 12 1) ∈ Set.Ioo (1874 : ℝ) 1875 := by
  obtain ⟨h1, h2⟩ := tie_second_bounds
  have p1 : (3.141592 : ℝ) ^ 3 < Real.pi ^ 3 := pow_lt_pow_left₀ (by linarith [Real.pi_gt_d6]) (by norm_num) (by norm_num)
  have p2 : Real.pi ^ 3 < (3.141593 : ℝ) ^ 3 := pow_lt_pow_left₀ (by linarith [Real.pi_lt_d6]) Real.pi_pos.le (by norm_num)
  rw [show (48 * Real.pi) ^ 3 * (coeffOf ![10, 10, 70] 16 1 - coeffOf ![10, 10, 70] 12 1) =
    Real.pi ^ 3 * (110592 * (coeffOf ![10, 10, 70] 16 1 - coeffOf ![10, 10, 70] 12 1)) by ring]
  generalize 110592 * (coeffOf ![10, 10, 70] 16 1 - coeffOf ![10, 10, 70] 12 1) = x at h1 h2 ⊢
  constructor <;> nlinarith

end SixCoefficients.Corr
