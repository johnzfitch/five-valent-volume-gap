/-
Tools for `connection`: the mean of a holomorphic function over a circle, bounds for the two series that are uniform in `z`.
-/
import PhaseRule.ConnectionGauss
import PhaseRule.ConnectionAssemble

namespace PhaseRule.Connection

open Complex Filter Topology Set

/-- The mean over a circle in the positive direction. -/
theorem circ {H : ℂ → ℂ} {R r : ℝ} (hH : DifferentiableOn ℂ H (Metric.ball 0 R)) (h0 : 0 ≤ r) (hr : r < R) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, H (r * exp (t * I)) = H 0 := by
  have h1 : DiffContOnCl ℂ H (Metric.ball 0 |r|) := by
    refine DifferentiableOn.diffContOnCl (hH.mono ?_)
    refine Metric.closure_ball_subset_closedBall.trans ?_
    rw [abs_of_nonneg h0]; exact Metric.closedBall_subset_ball hr
  have h2 := h1.circleAverage
  rw [Real.circleAverage_def] at h2
  simp only [circleMap, zero_add] at h2
  rw [← h2, real_smul]; push_cast; rfl

/-- The mean over a circle in the negative direction. -/
theorem circ' {H : ℂ → ℂ} {R r : ℝ} (hH : DifferentiableOn ℂ H (Metric.ball 0 R)) (h0 : 0 ≤ r) (hr : r < R) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, H (r * exp (-(t * I))) = H 0 := by
  rw [← circ hH h0 hr]
  congr 1
  have h1 := intervalIntegral.integral_comp_neg (a := 0) (b := 2 * Real.pi) fun t : ℝ => H (r * exp (t * I))
  have h2 : ∫ t in (0 : ℝ)..2 * Real.pi, H (r * exp (-(t * I))) = ∫ t in (0 : ℝ)..2 * Real.pi, H (r * exp (((-t : ℝ) : ℂ) * I)) := by
    refine intervalIntegral.integral_congr fun t _ => ?_
    push_cast; rw [neg_mul]
  rw [h2, h1, neg_zero]
  have hp : Function.Periodic (fun t : ℝ => H (r * exp (t * I))) (2 * Real.pi) := fun t => by
    simp only
    rw [show ((t + 2 * Real.pi : ℝ) : ℂ) * I = t * I + 2 * Real.pi * I by push_cast; ring, exp_periodic]
  have h3 := hp.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  simpa using h3

theorem natCast_add_one_norm (j : ℕ) : ‖(1 + j : ℂ)‖ = (j : ℝ) + 1 := by
  rw [show (1 + j : ℂ) = (((j : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_of_nonneg (by positivity)]

theorem lin_bound {A : ℂ} {α : ℝ} (hA : ‖A‖ ≤ α) (j : ℕ) : ‖A + j‖ / ((j : ℝ) + 1) ≤ α + 1 := by
  have hj : (0 : ℝ) ≤ j := j.cast_nonneg
  have h0 := (norm_nonneg A).trans hA
  rw [div_le_iff₀ (by positivity)]
  have := norm_add_le A j
  rw [norm_natCast] at this
  nlinarith

/-- The coefficients of the hypergeometric series, uniformly in `z`. -/
theorem gco_bound (m : ℕ) (n : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) : ∃ (K : ℝ) (J : ℕ), 1 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ Z → z.im ≠ 0 → |z.im| ≤ 1 →
    ∀ j, ‖gco m n z j‖ ≤ K ^ j * |z.im|⁻¹ ^ J := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 * Z)
  set α := (1 + Z + m + |n|) / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  set K := (α + 1) * (α + 1) * (2 * ((J : ℝ) + 1)) with hK
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  have hK1 : 1 ≤ K := by
    have : 1 ≤ (α + 1) * (α + 1) := by nlinarith
    rw [hK]; nlinarith
  refine ⟨K, J, hK1, fun z hz him h1 => ?_⟩
  have hA : ‖(1 + z + m + n) / 2‖ ≤ α := by
    rw [norm_div, Complex.norm_two]
    have := norm_add_le (1 + z + m : ℂ) n
    have := norm_add_le (1 + z : ℂ) m
    have := norm_add_le (1 : ℂ) z
    rw [norm_one] at this
    simp only [norm_real, Real.norm_eq_abs, norm_natCast] at *
    rw [hα]; gcongr; linarith
  have hB : ‖(1 + z + m - n) / 2‖ ≤ α := by
    rw [norm_div, Complex.norm_two]
    have := norm_sub_le (1 + z + m : ℂ) n
    have := norm_add_le (1 + z : ℂ) m
    have := norm_add_le (1 : ℂ) z
    rw [norm_one] at this
    simp only [norm_real, Real.norm_eq_abs, norm_natCast] at *
    rw [hα]; gcongr; linarith
  have hy : 0 < |z.im| := abs_pos.2 him
  refine coeff_bound (k := fun _ => K) (w := fun j => K ^ j) ((one_le_inv₀ hy).2 h1) (by simp [gco, gaussCoeff]) (fun j => by positivity) (fun j => pow_succ' _ _)
    (gaussCoeff_succ _ _ _) fun j => ?_
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hq := quot_bound hz him h1 hJ j
  have hn : 0 < ‖1 + z + j‖ := norm_pos_iff.2 (ne_neg him j)
  rw [norm_mul, norm_div, norm_div, natCast_add_one_norm]
  set δ : ℝ := if j < J then |z.im|⁻¹ else 1
  have hδ : 0 ≤ δ := by simp only [δ]; split_ifs <;> positivity
  calc _ = (‖(1 + z + m + n) / 2 + j‖ / ((j : ℝ) + 1)) * (‖(1 + z + m - n) / 2 + j‖ / ((j : ℝ) + 1)) * (((j : ℝ) + 1) / ‖1 + z + j‖) := by field_simp
    _ ≤ (α + 1) * (α + 1) * (2 * ((J : ℝ) + 1) * δ) := by
        gcongr
        · exact lin_bound hA j
        · exact lin_bound hB j
    _ = K * δ := by rw [hK]; ring

/-- The coefficients of the confluent series. -/
noncomputable def kco (k : ℝ) (z : ℂ) : ℕ → ℂ := kummerCoeff ((1 + z + k) / 2) (1 + z)

theorem kummerCoeff_succ (A C : ℂ) (n : ℕ) : kummerCoeff A C (n + 1) = (A + n) / (C + n) * (1 / (1 + n)) * kummerCoeff A C n := by
  unfold kummerCoeff
  rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, div_mul_div_comm, div_mul_div_comm]
  push_cast
  congr 1 <;> ring

theorem kco_bound (k : ℝ) {Z : ℝ} (hZ : 0 ≤ Z) : ∃ (K : ℝ) (J : ℕ), 1 ≤ K ∧ ∀ z : ℂ, ‖z‖ ≤ Z → z.im ≠ 0 → |z.im| ≤ 1 →
    ∀ j, ‖kco k z j‖ ≤ K ^ j / j.factorial * |z.im|⁻¹ ^ J := by
  obtain ⟨J, hJ⟩ := exists_nat_ge (2 * Z)
  set α := (1 + Z + |k|) / 2 with hα
  have hα0 : 0 ≤ α := by positivity
  set K := (α + 1) * (2 * ((J : ℝ) + 1)) with hK
  have hJ0 : (0 : ℝ) ≤ J := J.cast_nonneg
  refine ⟨K, J, by rw [hK]; nlinarith, fun z hz him h1 => ?_⟩
  have hK0 : 0 ≤ K := by positivity
  have hA : ‖(1 + z + k) / 2‖ ≤ α := by
    rw [norm_div, Complex.norm_two]
    have := norm_add_le (1 + z : ℂ) k
    have := norm_add_le (1 : ℂ) z
    rw [norm_one] at this
    simp only [norm_real, Real.norm_eq_abs] at *
    rw [hα]; gcongr; linarith
  have hy : 0 < |z.im| := abs_pos.2 him
  refine coeff_bound (k := fun j => K / ((j : ℝ) + 1)) (w := fun j => K ^ j / j.factorial) ((one_le_inv₀ hy).2 h1) (by simp [kco, kummerCoeff]) (fun j => by positivity)
    (fun j => by rw [Nat.factorial_succ]; push_cast; field_simp; ring) (kummerCoeff_succ _ _) fun j => ?_
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hq := quot_bound hz him h1 hJ j
  have hn : 0 < ‖1 + z + j‖ := norm_pos_iff.2 (ne_neg him j)
  rw [norm_mul, norm_div, norm_div, norm_one, natCast_add_one_norm]
  set δ : ℝ := if j < J then |z.im|⁻¹ else 1
  have hδ : 0 ≤ δ := by simp only [δ]; split_ifs <;> positivity
  calc _ = (‖(1 + z + k) / 2 + j‖ / ((j : ℝ) + 1)) * (((j : ℝ) + 1) / ‖1 + z + j‖) / ((j : ℝ) + 1) := by field_simp
    _ ≤ (α + 1) * (2 * ((J : ℝ) + 1) * δ) / ((j : ℝ) + 1) := by
        gcongr
        exact lin_bound hA j
    _ = K / ((j : ℝ) + 1) * δ := by rw [hK]; ring

/-- Bounds for a sum and its derivative from a summable majorant of the coefficients. -/
theorem psum_bound {a : ℕ → ℂ} {w : ℕ → ℝ} {Y t : ℝ} (h : ∀ j, ‖a j‖ ≤ w j * Y) (ht : 0 ≤ t) (hs : Summable fun j => w j * t ^ j)
    (hs' : Summable fun j : ℕ => ((j : ℝ) + 1) * w (j + 1) * t ^ j) {u : ℂ} (hu : ‖u‖ = t) :
    ‖psum a u‖ ≤ (∑' j, w j * t ^ j) * Y ∧ ‖psum (dco a) u‖ ≤ (∑' j : ℕ, ((j : ℝ) + 1) * w (j + 1) * t ^ j) * Y := by
  constructor
  · refine tsum_of_norm_bounded (hs.hasSum.mul_right Y) fun j => ?_
    rw [norm_mul, norm_pow, hu]
    calc _ ≤ w j * Y * t ^ j := by gcongr; exact h j
      _ = _ := by ring
  · refine tsum_of_norm_bounded (hs'.hasSum.mul_right Y) fun j => ?_
    rw [norm_mul, norm_pow, hu, dco, norm_mul, add_comm (j : ℂ) 1, natCast_add_one_norm]
    calc _ ≤ ((j : ℝ) + 1) * (w (j + 1) * Y) * t ^ j := by gcongr; exact h (j + 1)
      _ = _ := by ring

end PhaseRule.Connection
