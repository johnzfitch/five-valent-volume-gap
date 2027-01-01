/-
"Two Reflections at Fixed Common Spin", the left problem: the proof of the expansion theorem `two_waves` of `LeftWaves.lean`.
-/
import TwoReflections.LeftWaves

namespace TwoReflections.Waves

open Filter Topology Complex

section

variable {C P ν p : ℝ} {z w : ℕ → ℂ} {d : ℕ → ℝ}

/-- The size of the data. -/
noncomputable def size (z w : ℕ → ℂ) (d : ℕ → ℝ) (t : ℕ) : ℝ := ‖z t‖ + ‖w t‖ + d t

variable (hν : 1 ≤ ν) (hC : 0 ≤ C) (hp : |p| ≤ P) (hd : ∀ t, 0 ≤ d t)
  (hz : ∀ t : ℕ, ‖z (t + 1) - (1 - p * I / ((ν + t : ℝ) : ℂ)) * z t‖ ≤ C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t)
  (hw : ∀ t : ℕ, ‖w (t + 1) - (1 + p * I / ((ν + t : ℝ) : ℂ)) * w t‖ ≤ C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t)
  (hdd : ∀ t : ℕ, d (t + 1) ≤ (1 - 1 / (ν + t)) * d t + C / (ν + t) ^ 2 * size z w d t)
include hν

lemma nu_ge (t : ℕ) : 1 ≤ ν + t := by have : (0 : ℝ) ≤ t := Nat.cast_nonneg t; linarith

include hp in
lemma norm_step {ε : ℝ} (hε : ε = 1 ∨ ε = -1) (t : ℕ) : ‖(1 : ℂ) + ε * (p * I / ((ν + t : ℝ) : ℂ))‖ ≤ 1 + P ^ 2 / (ν + t) ^ 2 := by
  have h1 := nu_ge hν t
  have h0 : 0 < ν + t := by linarith
  have e : (1 : ℂ) + ε * (p * I / ((ν + t : ℝ) : ℂ)) = (1 : ℝ) + (ε * (p / (ν + t)) : ℝ) * I := by push_cast; ring
  have q : p ^ 2 ≤ P ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  rw [e, Complex.norm_add_mul_I]
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have e2 : (ε * (p / (ν + t))) ^ 2 = p ^ 2 / (ν + t) ^ 2 := by rw [mul_pow, div_pow]; rcases hε with rfl | rfl <;> norm_num
  have q2 : p ^ 2 / (ν + t) ^ 2 ≤ P ^ 2 / (ν + t) ^ 2 := by gcongr
  rw [e2]
  nlinarith [sq_nonneg (P ^ 2 / (ν + t) ^ 2), (by positivity : 0 ≤ P ^ 2 / (ν + t) ^ 2)]

include hC hp hd hz hw hdd in
/-- The size stays bounded. -/
lemma size_bound (t : ℕ) : size z w d t ≤ (2 * C + 1) * Real.exp (2 * (P ^ 2 + 2 * C + (2 * C + 1) * C)) * size z w d 0 := by
  set c := 2 * C + 1 with hc
  set E := P ^ 2 + 2 * C + c * C with hE
  have hE0 : 0 ≤ E := by positivity
  have hP := (abs_nonneg p).trans hp
  let Ψ : ℕ → ℝ := fun t => ‖z t‖ + ‖w t‖ + c * d t
  have s0 : ∀ t, 0 ≤ size z w d t := fun t => add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hd t)
  have s1 : ∀ t, size z w d t ≤ Ψ t := fun t => by simp only [size, Ψ]; nlinarith [hd t]
  have step : ∀ t : ℕ, Ψ (t + 1) ≤ (1 + E / (ν + t) ^ 2) * Ψ t := fun t => by
    have h1 := nu_ge hν t
    have h0 : 0 < ν + t := by linarith
    have a1 : ‖z (t + 1)‖ ≤ (1 + P ^ 2 / (ν + t) ^ 2) * ‖z t‖ + (C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t) := by
      have := norm_add_le (z (t + 1) - (1 - p * I / ((ν + t : ℝ) : ℂ)) * z t) ((1 - p * I / ((ν + t : ℝ) : ℂ)) * z t)
      rw [sub_add_cancel, norm_mul] at this
      have n := norm_step hν hp (.inr rfl) t
      rw [show (1 : ℂ) + ((-1 : ℝ) : ℂ) * (p * I / ((ν + t : ℝ) : ℂ)) = 1 - p * I / ((ν + t : ℝ) : ℂ) by push_cast; ring] at n
      nlinarith [hz t, mul_le_mul_of_nonneg_right n (norm_nonneg (z t))]
    have a2 : ‖w (t + 1)‖ ≤ (1 + P ^ 2 / (ν + t) ^ 2) * ‖w t‖ + (C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t) := by
      have := norm_add_le (w (t + 1) - (1 + p * I / ((ν + t : ℝ) : ℂ)) * w t) ((1 + p * I / ((ν + t : ℝ) : ℂ)) * w t)
      rw [sub_add_cancel, norm_mul] at this
      have n := norm_step hν hp (.inl rfl) t
      rw [show (1 : ℂ) + ((1 : ℝ) : ℂ) * (p * I / ((ν + t : ℝ) : ℂ)) = 1 + p * I / ((ν + t : ℝ) : ℂ) by push_cast; ring] at n
      nlinarith [hw t, mul_le_mul_of_nonneg_right n (norm_nonneg (w t))]
    have a3 := mul_le_mul_of_nonneg_left (hdd t) (by positivity : 0 ≤ c)
    have b1 : (2 * C + c * C) / (ν + t) ^ 2 * size z w d t ≤ (2 * C + c * C) / (ν + t) ^ 2 * Ψ t := mul_le_mul_of_nonneg_left (s1 t) (by positivity)
    have b2 : 0 ≤ P ^ 2 / (ν + t) ^ 2 * (c * d t) := mul_nonneg (by positivity) (mul_nonneg (by positivity) (hd t))
    have b3 : 0 ≤ 1 / (ν + t) * d t := mul_nonneg (by positivity) (hd t)
    have e : (1 + E / (ν + t) ^ 2) * Ψ t = Ψ t + P ^ 2 / (ν + t) ^ 2 * (‖z t‖ + ‖w t‖) + P ^ 2 / (ν + t) ^ 2 * (c * d t) + (2 * C + c * C) / (ν + t) ^ 2 * Ψ t := by
      simp only [Ψ, hE]; ring
    rw [e]
    simp only [Ψ] at b1 ⊢
    have e2 : c * ((1 - 1 / (ν + t)) * d t + C / (ν + t) ^ 2 * size z w d t) + 2 * (C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t) =
        c * d t + (2 * C + c * C) / (ν + t) ^ 2 * size z w d t - 1 / (ν + t) * d t := by rw [hc]; ring
    linarith
  have main : ∀ t : ℕ, Ψ t ≤ Real.exp (2 * E * (1 / ν - 1 / (ν + t))) * Ψ 0 := fun t => by
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 := nu_ge hν t
      have h0 : 0 < ν + t := by linarith
      have g : E / (ν + t) ^ 2 ≤ 2 * E * (1 / (ν + t) - 1 / (ν + t + 1)) := by
        have : 1 / (ν + t) ^ 2 ≤ 2 * (1 / (ν + t) - 1 / (ν + t + 1)) := by
          have e : 2 * (1 / (ν + t) - 1 / (ν + t + 1)) - 1 / (ν + t) ^ 2 = (ν + t - 1) / ((ν + t) ^ 2 * (ν + t + 1)) := by field_simp; ring
          have : 0 ≤ (ν + t - 1) / ((ν + t) ^ 2 * (ν + t + 1)) := div_nonneg (by linarith) (by positivity)
          linarith
        have := mul_le_mul_of_nonneg_left this hE0
        rw [div_eq_mul_one_div]; linarith
      have p0 : 0 ≤ Ψ t := (s0 t).trans (s1 t)
      calc Ψ (t + 1) ≤ (1 + E / (ν + t) ^ 2) * Ψ t := step t
        _ ≤ Real.exp (2 * E * (1 / (ν + t) - 1 / (ν + t + 1))) * Ψ t := by
          refine mul_le_mul_of_nonneg_right ?_ p0
          have := Real.add_one_le_exp (2 * E * (1 / (ν + t) - 1 / (ν + t + 1)))
          linarith
        _ ≤ Real.exp (2 * E * (1 / (ν + t) - 1 / (ν + t + 1))) * (Real.exp (2 * E * (1 / ν - 1 / (ν + t))) * Ψ 0) :=
          mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le
        _ = _ := by rw [← mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring
  have q0 : Ψ 0 ≤ c * size z w d 0 := by simp only [size, Ψ]; nlinarith [norm_nonneg (z 0), norm_nonneg (w 0), hd 0]
  have q1 : Real.exp (2 * E * (1 / ν - 1 / (ν + t))) ≤ Real.exp (2 * E) := by
    refine Real.exp_le_exp.2 ?_
    have h1 := nu_ge hν t
    have : 1 / ν ≤ 1 := by rw [div_le_one (by linarith)]; exact hν
    have : 0 ≤ 1 / (ν + t) := by positivity
    nlinarith
  calc size z w d t ≤ Ψ t := s1 t
    _ ≤ _ := main t
    _ ≤ Real.exp (2 * E) * (c * size z w d 0) := mul_le_mul q1 q0 ((s0 0).trans (s1 0)) (Real.exp_pos _).le
    _ = _ := by ring

omit hν in
/-- The decaying part. -/
lemma decay {B : ℝ} (hν : 1 ≤ ν) (hC : 0 ≤ C) (hB : ∀ t, size z w d t ≤ B) (hB0 : 0 ≤ B) (hz0 : 0 ≤ ‖z 0‖ + ‖w 0‖)
    (hdd : ∀ t : ℕ, d (t + 1) ≤ (1 - 1 / (ν + t)) * d t + C / (ν + t) ^ 2 * size z w d t) (t : ℕ) : d t ≤ ((ν ^ (3 / 4 : ℝ)) + 4 * C) * B / ((ν + t) ^ (3 / 4 : ℝ)) := by
  induction t with
  | zero =>
    have h := hB 0
    have hs := Real.rpow_pos_of_pos (by linarith : 0 < ν) (3 / 4)
    rw [Nat.cast_zero, add_zero, le_div_iff₀ hs]
    have : d 0 ≤ B := by unfold size at h; linarith
    nlinarith [mul_nonneg hC hB0]
  | succ t ih =>
    have h1 := nu_ge hν t
    have h0 : 0 < ν + t := by linarith
    have hs := Real.rpow_pos_of_pos h0 (3 / 4)
    set K := ((ν ^ (3 / 4 : ℝ)) + 4 * C) * B with hK
    have hK0 : 4 * C * B ≤ K := by rw [hK]; nlinarith [mul_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ ν) (3 / 4)) hB0]
    have a1 := root_low h1
    have a2 := sq_le_root h1
    have a3 : 0 ≤ 1 - 1 / (ν + t) := by rw [sub_nonneg, div_le_one h0]; exact h1
    have b1 : (1 - 1 / (ν + t)) * d t ≤ (1 - 1 / (ν + t)) * (K / ((ν + t) ^ (3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left ih a3
    have b2 : C / (ν + t) ^ 2 * size z w d t ≤ C * B * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) := by
      calc C / (ν + t) ^ 2 * size z w d t ≤ C / (ν + t) ^ 2 * B := mul_le_mul_of_nonneg_left (hB t) (by positivity)
        _ = C * B * (1 / (ν + t) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (mul_nonneg hC hB0)
    have b3 : C * B * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) ≤ K / 4 * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have b4 : K * ((1 - 3 / (4 * (ν + t))) / ((ν + t) ^ (3 / 4 : ℝ))) ≤ K * (1 / ((ν + t + 1) ^ (3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left a1 (by rw [hK]; positivity)
    have e : (1 - 1 / (ν + t)) * (K / ((ν + t) ^ (3 / 4 : ℝ))) + K / 4 * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) = K * ((1 - 3 / (4 * (ν + t))) / ((ν + t) ^ (3 / 4 : ℝ))) := by field_simp; ring
    have e2 : K / ((ν + ((t + 1 : ℕ) : ℝ)) ^ (3 / 4 : ℝ)) = K * (1 / ((ν + t + 1) ^ (3 / 4 : ℝ))) := by push_cast; rw [← add_assoc]; ring
    rw [e2]
    linarith [hdd t]

omit hν in
/-- One wave. -/
lemma one_wave {B D : ℝ} (hν : 1 ≤ ν) (hC : 0 ≤ C) (hp : |p| ≤ P) (hB : ∀ t, size z w d t ≤ B) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D) (hD : ∀ t : ℕ, d t ≤ D / ((ν + t) ^ (3 / 4 : ℝ))) (hd : ∀ t, 0 ≤ d t)
    (hz : ∀ t : ℕ, ‖z (t + 1) - (1 - p * I / ((ν + t : ℝ) : ℂ)) * z t‖ ≤ C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t) :
    ∃ L : ℂ, ∀ t : ℕ, ‖z t - L * ((ν + t : ℝ) : ℂ) ^ (-(p * I))‖ ≤ 4 * (C * D + C * B + (3 * P ^ 2 * (1 + P) + P + P ^ 2) * B) / ((ν + t) ^ (3 / 4 : ℝ)) := by
  set A := C * D + C * B + (3 * P ^ 2 * (1 + P) + P + P ^ 2) * B with hA
  have hP := (abs_nonneg p).trans hp
  have hA0 : 0 ≤ A := by positivity
  have hzB : ∀ t, ‖z t‖ ≤ B := fun t => by have := hB t; unfold size at this; linarith [norm_nonneg (w t), hd t]
  have pos : ∀ t : ℕ, 0 < ν + t := fun t => by have := nu_ge hν t; linarith
  obtain ⟨L, hL⟩ := limit_of_steps (f := fun t => ((ν + t : ℝ) : ℂ) ^ (p * I) * z t) (φ := fun t => 4 * A / ((ν + t) ^ (3 / 4 : ℝ))) (by
      have : Tendsto (fun t : ℕ => ((ν + t) ^ (3 / 4 : ℝ))) atTop atTop := root_tendsto.comp (tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop)
      exact this.const_div_atTop _) (fun t => by positivity) (fun t => by
    have h1 := nu_ge hν t
    have h0 := pos t
    have e : ((ν + ((t + 1 : ℕ) : ℝ) : ℝ) : ℂ) ^ (p * I) * z (t + 1) - ((ν + t : ℝ) : ℂ) ^ (p * I) * z t =
        ((ν + t + 1 : ℝ) : ℂ) ^ (p * I) * (z (t + 1) - (1 - p * I / ((ν + t : ℝ) : ℂ)) * z t) +
          (((ν + t + 1 : ℝ) : ℂ) ^ (p * I) * (1 - p * I / ((ν + t : ℝ) : ℂ)) - ((ν + t : ℝ) : ℂ) ^ (p * I)) * z t := by
      rw [show ν + ((t + 1 : ℕ) : ℝ) = ν + t + 1 by push_cast; ring]; ring
    rw [e]
    have a1 := wave_step h1 hp
    have a2 := sq_le_root h1
    have g := root_gap h1
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_wave (by linarith), one_mul, norm_mul]
    have b1 : ‖((ν + t + 1 : ℝ) : ℂ) ^ (p * I) * (1 - p * I / ((ν + t : ℝ) : ℂ)) - ((ν + t : ℝ) : ℂ) ^ (p * I)‖ * ‖z t‖ ≤
        (3 * P ^ 2 * (1 + P) + P + P ^ 2) * B * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) := by
      calc _ ≤ (3 * P ^ 2 * (1 + P) + P + P ^ 2) / (ν + t) ^ 2 * B := mul_le_mul a1 (hzB t) (norm_nonneg _) (by positivity)
        _ = (3 * P ^ 2 * (1 + P) + P + P ^ 2) * B * (1 / (ν + t) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
    have b2 : C / (ν + t) * d t ≤ C * D * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) := by
      calc _ ≤ C / (ν + t) * (D / ((ν + t) ^ (3 / 4 : ℝ))) := mul_le_mul_of_nonneg_left (hD t) (by positivity)
        _ = _ := by field_simp
    have b3 : C / (ν + t) ^ 2 * size z w d t ≤ C * B * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) := by
      calc _ ≤ C / (ν + t) ^ 2 * B := mul_le_mul_of_nonneg_left (hB t) (by positivity)
        _ = C * B * (1 / (ν + t) ^ 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left a2 (by positivity)
    have b4 : A * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) ≤ A * (4 * (1 / ((ν + t) ^ (3 / 4 : ℝ)) - 1 / ((ν + t + 1) ^ (3 / 4 : ℝ)))) := mul_le_mul_of_nonneg_left g hA0
    have e3 : 4 * A / ((ν + t) ^ (3 / 4 : ℝ)) - 4 * A / ((ν + ((t + 1 : ℕ) : ℝ)) ^ (3 / 4 : ℝ)) = A * (4 * (1 / ((ν + t) ^ (3 / 4 : ℝ)) - 1 / ((ν + t + 1) ^ (3 / 4 : ℝ)))) := by
      push_cast; rw [← add_assoc]; ring
    have e4 : A * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) = C * D * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) + C * B * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) +
        (3 * P ^ 2 * (1 + P) + P + P ^ 2) * B * (1 / ((ν + t) * ((ν + t) ^ (3 / 4 : ℝ)))) := by rw [hA]; ring
    rw [e3]
    linarith [hz t])
  refine ⟨L, fun t => ?_⟩
  have h0 := pos t
  have u := norm_wave h0 p
  have ne : ((ν + t : ℝ) : ℂ) ^ (p * I) ≠ 0 := fun h => by rw [h, norm_zero] at u; exact zero_ne_one u
  have e : z t - L * ((ν + t : ℝ) : ℂ) ^ (-(p * I)) = (((ν + t : ℝ) : ℂ) ^ (p * I))⁻¹ * (((ν + t : ℝ) : ℂ) ^ (p * I) * z t - L) := by
    rw [cpow_neg]; field_simp
  rw [e, norm_mul, norm_inv, u, inv_one, one_mul]
  exact hL t

end

/-- **Two waves.** -/
theorem two_waves (C P ν : ℝ) (hν : 1 ≤ ν) (hC : 0 ≤ C) : ∃ K, 0 ≤ K ∧ ∀ (p : ℝ) (z w : ℕ → ℂ) (d : ℕ → ℝ), |p| ≤ P → (∀ t, 0 ≤ d t) →
    (∀ t : ℕ, ‖z (t + 1) - (1 - p * I / ((ν + t : ℝ) : ℂ)) * z t‖ ≤ C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t) →
    (∀ t : ℕ, ‖w (t + 1) - (1 + p * I / ((ν + t : ℝ) : ℂ)) * w t‖ ≤ C / (ν + t) * d t + C / (ν + t) ^ 2 * size z w d t) →
    (∀ t : ℕ, d (t + 1) ≤ (1 - 1 / (ν + t)) * d t + C / (ν + t) ^ 2 * size z w d t) →
    ∃ L L' : ℂ, ∀ t : ℕ, ‖z t - L * ((ν + t : ℝ) : ℂ) ^ (-(p * I))‖ ≤ K * size z w d 0 / ((ν + t) ^ (3 / 4 : ℝ)) ∧
      ‖w t - L' * ((ν + t : ℝ) : ℂ) ^ (p * I)‖ ≤ K * size z w d 0 / ((ν + t) ^ (3 / 4 : ℝ)) ∧ d t ≤ K * size z w d 0 / ((ν + t) ^ (3 / 4 : ℝ)) ∧ size z w d t ≤ K * size z w d 0 := by
  by_cases hP : 0 ≤ P
  swap
  · exact ⟨0, le_rfl, fun p z w d hp => absurd ((abs_nonneg p).trans hp) hP⟩
  set K1 := (2 * C + 1) * Real.exp (2 * (P ^ 2 + 2 * C + (2 * C + 1) * C)) with hK1
  set K2 := ((ν ^ (3 / 4 : ℝ)) + 4 * C) * K1 with hK2
  set K3 := 4 * (C * K2 + C * K1 + (3 * P ^ 2 * (1 + P) + P + P ^ 2) * K1) with hK3
  have h1 : 0 ≤ K1 := by positivity
  have h2 : 0 ≤ K2 := by positivity
  have h3 : 0 ≤ K3 := by positivity
  refine ⟨K1 + K2 + K3, by positivity, fun p z w d hp hd hz hw hdd => ?_⟩
  have s0 : 0 ≤ size z w d 0 := add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) (hd 0)
  set s := size z w d 0 with hs
  have b1 : ∀ t, size z w d t ≤ K1 * s := size_bound hν hC hp hd hz hw hdd
  have b2 : ∀ t : ℕ, d t ≤ K2 * s / ((ν + t) ^ (3 / 4 : ℝ)) := fun t => (decay hν hC b1 (by positivity) (by positivity) hdd t).trans (le_of_eq (by rw [hK2]; ring))
  obtain ⟨L, hL⟩ := one_wave hν hC hp b1 (by positivity) (mul_nonneg h2 s0) b2 hd hz
  have sw : ∀ t, size w z d t = size z w d t := fun t => by unfold size; ring
  obtain ⟨L', hL'⟩ := one_wave (P := P) (p := -p) (z := w) (w := z) hν hC (by simpa using hp) (fun t => (sw t).le.trans (b1 t)) (by positivity) (mul_nonneg h2 s0) b2 hd
    (fun t => by rw [sw]; convert hw t using 4; push_cast; ring)
  have q : ∀ {k : ℝ} (t : ℕ), k ≤ K1 + K2 + K3 → k * s / ((ν + t) ^ (3 / 4 : ℝ)) ≤ (K1 + K2 + K3) * s / ((ν + t) ^ (3 / 4 : ℝ)) := fun t hk => by gcongr
  refine ⟨L, L', fun t => ⟨(hL t).trans (le_trans (le_of_eq ?_) (q (k := K3) t (by linarith))), ?_, (b2 t).trans (q t (by linarith)), (b1 t).trans (by gcongr; linarith)⟩⟩
  · rw [hK3]; ring
  · have := hL' t
    rw [show -(((-p : ℝ) : ℂ) * I) = p * I by push_cast; ring] at this
    refine this.trans (le_trans (le_of_eq ?_) (q (k := K3) t (by linarith)))
    rw [hK3]; ring

end TwoReflections.Waves
