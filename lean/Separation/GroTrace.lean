/-
The trace of the propagator: the value for `ρ = 0` and the uniform bounds of the change with `ρ`.
-/
import Separation.GroTr
import PhaseRule.ConnectionGaussSing
import PhaseRule.ConnectionAssemble

namespace Separation.Volt

open Set Complex PhaseRule PhaseRule.Connection

variable {n lam s : ℝ}

/-- The change of the trace with `ρ`. -/
noncomputable def DD (m n lam : ℝ) (hs : 0 < s) (ρ : ℝ) (z : ℂ) : ℂ := TR m n lam hs ρ (z ^ 2) - TR m n lam hs 0 (z ^ 2)

/-- The trace for `ρ = 0`. -/
theorem TR_zero (m : ℕ) (n lam : ℝ) (hs : 0 < s) {z : ℂ} (hz : z.im ≠ 0) : TR m n lam hs 0 (z ^ 2) = 2 * cos (2 * Real.pi * z) := by
  have h := TR_model (left_family m n lam) hs (z := 2 * z) (by simpa using hz)
  rw [show (2 * z) ^ 2 / 4 = z ^ 2 by ring] at h
  rw [h, Complex.cos]
  unfold mu
  rw [show Real.pi * I * (2 * z) = 2 * Real.pi * z * I by ring, show Real.pi * I * -(2 * z) = -(2 * Real.pi * z) * I by ring]
  ring

/-- **The uniform bounds.** -/
theorem tr_bounds (m n lam : ℝ) (hs : 0 < s) : ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 → ∀ z : ℂ, 0 ≤ z.im →
    ‖DD m n lam hs ρ z‖ ≤ C * ρ / (1 + ‖z‖) * Real.exp (2 * Real.pi * z.im) ∧
    ∀ z' : ℂ, 0 ≤ z'.im → z.im ≤ z'.im + 1 → ‖z‖ ≤ 2 * ‖z'‖ → ‖z'‖ ≤ 2 * ‖z‖ → ‖DD m n lam hs ρ z - DD m n lam hs ρ z'‖ ≤ C * ρ * ‖z ^ 2 - z' ^ 2‖ / (1 + ‖z'‖) ^ 2 * Real.exp (2 * Real.pi * z'.im) := by
  obtain ⟨Z, C₁, hZ, hC₁, h1⟩ := one_sol m n lam hs
  obtain ⟨C₂, hC₂, h2⟩ := TR_bounds m n lam ((2 * Z) ^ 2) hs
  have hπ := Real.pi_pos
  refine ⟨72 * C₁ + C₂ * (1 + 2 * Z) ^ 2 + C₂ * (1 + 2 * Z), by positivity, fun ρ r0 r1 z hy => ?_⟩
  have m2 : (2 * Real.pi) ∈ Icc 0 (2 * Real.pi) := ⟨by positivity, le_rfl⟩
  have sq : ∀ {w : ℂ}, ‖w‖ ≤ 2 * Z → ‖w ^ 2‖ ≤ (2 * Z) ^ 2 := fun h => by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have rep : ∀ w : ℂ, DD m n lam hs ρ w = (G m n lam hs ρ (w ^ 2) 1 0 (2 * Real.pi) - G m n lam hs 0 (w ^ 2) 1 0 (2 * Real.pi)) -
      I * (G' m n lam hs ρ (w ^ 2) 0 1 (2 * Real.pi) - G' m n lam hs 0 (w ^ 2) 0 1 (2 * Real.pi)) := fun w => by
    unfold DD; rw [TR_G, TR_G]; ring
  constructor
  · rcases le_or_gt Z ‖z‖ with hz | hz
    · have z0 : 0 < ‖z‖ := by linarith
      have a1 := ((h1 ρ r0 r1 1 0 ‖z‖ z (norm_nonneg _) hz hy (by simp) (by simp)).1 _ m2).1
      have a2 := ((h1 ρ r0 r1 0 1 1 z zero_le_one hz hy (by simp) (by simp)).1 _ m2).2
      rw [rep]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      refine (add_le_add a1 a2).trans ?_
      rw [mul_comm z.im, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [show C₁ * ρ * ‖z‖ / ‖z‖ ^ 2 + C₁ * ρ * 1 / ‖z‖ = 2 * C₁ * ρ / ‖z‖ by field_simp; ring, div_le_div_iff₀ z0 (by positivity)]
      have : 0 ≤ (C₂ * (1 + 2 * Z) ^ 2 + C₂ * (1 + 2 * Z)) * ρ * ‖z‖ := by positivity
      have : 0 ≤ C₁ * ρ * (‖z‖ - 1) := mul_nonneg (by positivity) (by linarith)
      have : 0 ≤ C₁ * ρ * ‖z‖ := by positivity
      nlinarith
    · have a1 := (h2 ρ (z ^ 2) (z ^ 2) r0 r1 (sq (by linarith)) (sq (by linarith))).1
      refine a1.trans ?_
      have e1 : 1 ≤ Real.exp (2 * Real.pi * z.im) := Real.one_le_exp (by positivity)
      have e2 : C₂ * ρ ≤ (72 * C₁ + C₂ * (1 + 2 * Z) ^ 2 + C₂ * (1 + 2 * Z)) * ρ / (1 + ‖z‖) := by
        rw [le_div_iff₀ (by positivity)]
        have t1 : 0 ≤ (72 * C₁ + C₂ * (1 + 2 * Z) ^ 2) * ρ := by positivity
        have t2 : C₂ * ρ * (1 + ‖z‖) ≤ C₂ * ρ * (1 + 2 * Z) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        nlinarith
      exact e2.trans (le_mul_of_one_le_right (by positivity) e1)
  · intro z' hy' hyy c1 c2
    set e := ‖z ^ 2 - z' ^ 2‖ with he
    have e0 : 0 ≤ e := norm_nonneg _
    by_cases hz : Z ≤ ‖z‖ ∧ Z ≤ ‖z'‖
    · obtain ⟨hz, hz'⟩ := hz
      have z0 : 0 < ‖z‖ := by linarith
      have z0' : 0 < ‖z'‖ := by linarith
      have a1 := ((h1 ρ r0 r1 1 0 ‖z‖ z (norm_nonneg _) hz hy (by simp) (by simp)).2 z' hz' hy' hyy _ m2).1
      have a2 := ((h1 ρ r0 r1 0 1 1 z zero_le_one hz hy (by simp) (by simp)).2 z' hz' hy' hyy _ m2).2
      rw [← he] at a1 a2
      have nb : 1 / ‖z‖ ^ 2 + 1 / (‖z‖ * ‖z'‖) ≤ 24 / (1 + ‖z'‖) ^ 2 := by
        have t1 : 1 / ‖z‖ ^ 2 ≤ 4 / ‖z'‖ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := pow_le_pow_left₀ z0'.le c2 2
          nlinarith
        have t2 : 1 / (‖z‖ * ‖z'‖) ≤ 2 / ‖z'‖ ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
        have t3 : 6 / ‖z'‖ ^ 2 ≤ 24 / (1 + ‖z'‖) ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have := pow_le_pow_left₀ (by positivity) (show 1 + ‖z'‖ ≤ 2 * ‖z'‖ by linarith) 2
          nlinarith
        calc _ ≤ 4 / ‖z'‖ ^ 2 + 2 / ‖z'‖ ^ 2 := add_le_add t1 t2
          _ = 6 / ‖z'‖ ^ 2 := by ring
          _ ≤ _ := t3
      set N := 1 / ‖z‖ ^ 2 + 1 / (‖z‖ * ‖z'‖) with hN
      have N0 : 0 ≤ N := by positivity
      have e3 : DD m n lam hs ρ z - DD m n lam hs ρ z' = ((G m n lam hs ρ (z ^ 2) 1 0 (2 * Real.pi) - G m n lam hs 0 (z ^ 2) 1 0 (2 * Real.pi)) -
          (G m n lam hs ρ (z' ^ 2) 1 0 (2 * Real.pi) - G m n lam hs 0 (z' ^ 2) 1 0 (2 * Real.pi))) - I * ((G' m n lam hs ρ (z ^ 2) 0 1 (2 * Real.pi) - G' m n lam hs 0 (z ^ 2) 0 1 (2 * Real.pi)) -
          (G' m n lam hs ρ (z' ^ 2) 0 1 (2 * Real.pi) - G' m n lam hs 0 (z' ^ 2) 0 1 (2 * Real.pi))) := by rw [rep, rep]; ring
      rw [e3]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_I, one_mul]
      refine (add_le_add a1 a2).trans ?_
      rw [mul_comm z'.im, ← add_mul]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      have q1 : C₁ * ρ * ‖z‖ * e * N / ‖z'‖ ≤ 2 * (C₁ * ρ * e * N) := by
        rw [div_le_iff₀ z0']
        have : 0 ≤ C₁ * ρ * e * N := by positivity
        nlinarith
      calc _ ≤ 2 * (C₁ * ρ * e * N) + C₁ * ρ * 1 * e * N := add_le_add q1 le_rfl
        _ = 3 * C₁ * ρ * e * N := by ring
        _ ≤ 3 * C₁ * ρ * e * (24 / (1 + ‖z'‖) ^ 2) := mul_le_mul_of_nonneg_left nb (by positivity)
        _ = 72 * C₁ * ρ * e / (1 + ‖z'‖) ^ 2 := by ring
        _ ≤ _ := by
          have : 0 ≤ C₂ * (1 + 2 * Z) ^ 2 + C₂ * (1 + 2 * Z) := by positivity
          gcongr; linarith
    · have hb : ‖z‖ ≤ 2 * Z ∧ ‖z'‖ ≤ 2 * Z := by
        rw [not_and_or, not_le, not_le] at hz
        rcases hz with h | h <;> constructor <;> linarith
      have a1 := (h2 ρ (z ^ 2) (z' ^ 2) r0 r1 (sq hb.1) (sq hb.2)).2.2
      have e3 : DD m n lam hs ρ z - DD m n lam hs ρ z' = TR m n lam hs ρ (z ^ 2) - TR m n lam hs ρ (z' ^ 2) - (TR m n lam hs 0 (z ^ 2) - TR m n lam hs 0 (z' ^ 2)) := by unfold DD; ring
      rw [e3]
      refine a1.trans ?_
      have e1 : 1 ≤ Real.exp (2 * Real.pi * z'.im) := Real.one_le_exp (by positivity)
      have e2 : C₂ * (ρ * e) ≤ (72 * C₁ + C₂ * (1 + 2 * Z) ^ 2 + C₂ * (1 + 2 * Z)) * ρ * e / (1 + ‖z'‖) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have t1 : 0 ≤ (72 * C₁ + C₂ * (1 + 2 * Z)) * ρ * e := by positivity
        have t2 : C₂ * (ρ * e) * (1 + ‖z'‖) ^ 2 ≤ C₂ * (ρ * e) * (1 + 2 * Z) ^ 2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith [hb.2]) 2) (by positivity)
        nlinarith
      exact e2.trans (le_mul_of_one_le_right (by positivity) e1)

end Separation.Volt
