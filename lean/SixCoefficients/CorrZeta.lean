/-
"Six Coefficients of One Level" (`six.tex`), Section 2: the values of `ψ''` at the integers and half-odd numbers are rational numbers plus
`-2 ζ(3)` and `-14 ζ(3)`, and the form `q + κ ζ(3)` of the second correction.
-/
import SixCoefficients.CorrTaylor

namespace SixCoefficients.Corr

open ConservedQuantity Filter Topology

/-- The series of `ζ(3)`. -/
noncomputable def zeta3 : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 3

/-- The second derivative of `ψ`. -/
noncomputable def psi2 (x : ℝ) : ℝ := iteratedDeriv 2 psi x

lemma hasSum_psi2 {x : ℝ} (hx : 0 < x) : HasSum (fun k : ℕ => -2 * (1 / (x + k) ^ 3)) (psi2 x) := by
  refine (hasSum_iteratedDeriv_psi (n := 2) (by norm_num) hx).congr_fun fun k => ?_
  norm_num

lemma hasSum_cubes {x : ℝ} (hx : 0 < x) : HasSum (fun k : ℕ => 1 / (x + k) ^ 3) (-1 / 2 * psi2 x) := by
  refine ((hasSum_psi2 hx).mul_left (-1 / 2)).congr_fun fun k => ?_
  ring

lemma psi2_one : psi2 1 = -2 * zeta3 := by
  have h := (hasSum_cubes one_pos).tsum_eq
  rw [zeta3]
  simp only [add_comm _ (1 : ℝ), h]
  ring

lemma hasSum_zeta3 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) zeta3 := by
  have h := hasSum_cubes one_pos
  rw [psi2_one, show -1 / 2 * (-2 * zeta3) = zeta3 by ring] at h
  exact h.congr_fun fun n => by rw [add_comm]

lemma psi2_half : psi2 (1 / 2) = -14 * zeta3 := by
  have h1 := (hasSum_cubes (x := 1 / 2) (by norm_num)).mul_left (1 / 8)
  have h2 := hasSum_zeta3.mul_left (1 / 8)
  have h3 : HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) (1 / 8 * (-1 / 2 * psi2 (1 / 2)) + 1 / 8 * zeta3) := by
    refine HasSum.even_add_odd (f := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 3) (h1.congr_fun fun k => ?_) (h2.congr_fun fun k => ?_)
    · have : (0 : ℝ) < 1 / 2 + k := by positivity
      push_cast
      rw [show (2 * (k : ℝ) + 1) = 2 * (1 / 2 + k) by ring, mul_pow]
      field_simp
      norm_num
    · push_cast
      rw [show (2 * (k : ℝ) + 1 + 1) = 2 * (k + 1) by ring, mul_pow]
      field_simp
      norm_num
  have := h3.unique hasSum_zeta3
  linarith

lemma psi2_add_one {x : ℝ} (hx : 0 < x) : psi2 (x + 1) = psi2 x + 2 / x ^ 3 := by
  have h1 := (hasSum_nat_add_iff' (f := fun k : ℕ => -2 * (1 / (x + k) ^ 3)) 1).2 (hasSum_psi2 hx)
  have h2 := (hasSum_psi2 (by linarith : 0 < x + 1)).unique (h1.congr_fun fun k => by push_cast; ring_nf)
  rw [h2]
  simp
  ring

lemma psi2_add_nat {x : ℝ} (hx : 0 < x) (n : ℕ) : psi2 (x + n) = psi2 x + ∑ k ∈ Finset.range n, 2 / (x + k) ^ 3 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih, Nat.cast_succ, ← add_assoc, psi2_add_one (by positivity)]

/-- `ψ''(n / 2)` is a rational number plus `-2 ζ(3)` or `-14 ζ(3)`. -/
theorem psi2_form {n : ℕ} (hn : 0 < n) : ∃ q : ℚ, psi2 ((n : ℝ) / 2) = q + (if Even n then -2 else -14 : ℝ) * zeta3 := by
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine ⟨∑ i ∈ Finset.range j, 2 / (1 + i) ^ 3, ?_⟩
    rw [ite_eq_left (even_two_mul _), show ((2 * (j + 1) : ℕ) : ℝ) / 2 = 1 + j by push_cast; ring, psi2_add_nat one_pos, psi2_one]
    push_cast
    ring
  · refine ⟨∑ i ∈ Finset.range k, 2 / (1 / 2 + i) ^ 3, ?_⟩
    rw [ite_eq_right (by simp), show ((2 * k + 1 : ℕ) : ℝ) / 2 = 1 / 2 + k by push_cast; ring, psi2_add_nat (by norm_num), psi2_half]
    push_cast
    ring

/-- The two arguments of one difference. -/
lemma pair_form {t R : ℕ} (h : t % 2 = R % 2) : ∃ q : ℚ, psi2 ((1 + ((t : ℝ) + R) / 2) / 2) + psi2 ((1 + |(t : ℝ) - R| / 2) / 2) =
    q + (if Even R then (if t % 4 = R % 4 then -28 else -4) else -16 : ℝ) * zeta3 := by
  have hR : Even R ↔ R % 2 = 0 := Nat.even_iff
  have e1 : (1 + ((t : ℝ) + R) / 2) / 2 = ((1 + (t + R) / 2 : ℕ) : ℝ) / 2 := by
    have : ((((t + R) / 2 : ℕ) : ℝ)) * 2 = t + R := by exact_mod_cast (by omega : (t + R) / 2 * 2 = t + R)
    push_cast at this ⊢
    linarith
  have e2 : (1 + |(t : ℝ) - R| / 2) / 2 = ((1 + ((t : ℤ) - R).natAbs / 2 : ℕ) : ℝ) / 2 := by
    have h1 : |(t : ℝ) - R| = ((((t : ℤ) - R).natAbs : ℕ) : ℝ) := by rw [Nat.cast_natAbs]; push_cast; rfl
    have : (((((t : ℤ) - R).natAbs / 2 : ℕ) : ℝ)) * 2 = (((t : ℤ) - R).natAbs : ℕ) := by
      exact_mod_cast (by omega : ((t : ℤ) - R).natAbs / 2 * 2 = ((t : ℤ) - R).natAbs)
    rw [h1, Nat.cast_add, Nat.cast_one]
    linarith
  obtain ⟨q1, h1⟩ := psi2_form (n := 1 + (t + R) / 2) (by omega)
  obtain ⟨q2, h2⟩ := psi2_form (n := 1 + ((t : ℤ) - R).natAbs / 2) (by omega)
  refine ⟨q1 + q2, ?_⟩
  rw [e1, e2, h1, h2]
  simp only [Nat.even_iff]
  push_cast
  split_ifs <;> first | (exfalso; omega) | ring

lemma coeffOf_one (t : Fin 3 → ℕ) {R : ℕ} (hR0 : 0 < R) : 6 * (R : ℝ) ^ 2 * coeffOf t R 1 = -2 * (psi2 (R / 2) + psi2 (R / 2 + 1)) +
    1 / 8 * ∑ i, (psi2 ((1 + ((t i : ℝ) + R) / 2) / 2) + psi2 ((1 + |(t i : ℝ) - R| / 2) / 2)) := by
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  rw [coeffOf, sum_argsOf]
  simp only [psi2, mul_one, pow_one]
  rw [show ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 by norm_num [Nat.factorial]]
  field_simp
  ring

/-- `24 r² b_r = q + κ ζ(3)` with the real coefficients `κ = 13/2 - 3h` and `κ = 50`. -/
theorem coeffOf_one_form (t : Fin 3 → ℕ) {R : ℕ} (hR0 : 0 < R) (ht : ∀ i, t i % 2 = R % 2) : ∃ q : ℚ, 6 * (R : ℝ) ^ 2 * coeffOf t R 1 = q +
    (if Even R then 13 / 2 - 3 * (Finset.univ.filter fun i => t i % 4 = R % 4).card else 50 : ℝ) * zeta3 := by
  obtain ⟨q1, h1⟩ := psi2_form hR0
  obtain ⟨q2, h2⟩ := psi2_form (n := R + 2) (by omega)
  rw [show ((R + 2 : ℕ) : ℝ) / 2 = R / 2 + 1 by push_cast; ring] at h2
  choose q hq using fun i => pair_form (ht i)
  refine ⟨-2 * (q1 + q2) + 1 / 8 * ∑ i, q i, ?_⟩
  have hev : Even (R + 2) ↔ Even R := by simp [Nat.even_add]
  rw [coeffOf_one t hR0, h1, h2, Finset.sum_congr rfl fun i _ => hq i, Finset.card_filter]
  simp only [hev, Fin.sum_univ_three]
  push_cast
  split_ifs <;> ring

end SixCoefficients.Corr
