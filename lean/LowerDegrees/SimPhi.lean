/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4.2: the signed profile whose moment cancels,
the kernel of the leading part, and the horizontal links. The profile is a polynomial on `l ≤ n`; the
condition `m² ∫ φ = γ = -φ(0)/2` replaces (4.8) of the paper.
-/
import LowerDegrees.SimCut
import SharpSlope.ExtLink

namespace LowerDegrees

open Finset Polynomial SharpSlope ThreeSpin

/-- `γ = m/√2`. -/
noncomputable def simGamma (m : ℕ) : ℝ := m / √2

noncomputable def simSlope (m : ℕ) : ℝ := 20 * (simGamma m / m ^ 2 + simGamma m / 2)

/-- `φ(y) = (1 - y)³ (-2γ + β y)`. -/
noncomputable def simPhi (m : ℕ) : ℝ[X] :=
  (1 - X) ^ 3 * (C (-2 * simGamma m) + C (simSlope m) * X)

/-- The antiderivative of the leading coefficient. -/
noncomputable def simAnti (m : ℕ) : ℝ[X] :=
  (X ^ 2 + X) * (simPhi m).derivative + (X + C (1 / 2)) * simPhi m +
    C ((m : ℝ) ^ 2) * (C (-2 * simGamma m / 4) * (1 - X) ^ 4 +
      C (simSlope m) * (C (1 / 4) * (1 - X) ^ 4 - C (1 / 5) * (1 - X) ^ 5))

/-- The leading coefficient `F`. -/
noncomputable def simF (m : ℕ) : ℝ[X] := simG (simPhi m) - C ((m : ℝ) ^ 2 - 1 / 4) * simPhi m

theorem simPhi_zero (m : ℕ) : (simPhi m).eval 0 = -2 * simGamma m := by simp [simPhi]

theorem simAnti_deriv (m : ℕ) : (simAnti m).derivative = simF m := by
  apply Polynomial.funext
  intro y
  simp only [simAnti, simF, simG, simPhi, derivative_add, derivative_mul, derivative_pow, derivative_sub,
    derivative_X, derivative_C, derivative_one, eval_add, eval_mul, eval_sub, eval_pow,
    eval_X, eval_C, eval_one, eval_zero, eval_ofNat]
  push_cast
  ring

theorem simAnti_one (m : ℕ) : (simAnti m).eval 1 = 0 := by
  simp [simAnti, simPhi, derivative_mul, derivative_pow]

theorem simAnti_zero {m : ℕ} (hm : 1 ≤ m) : (simAnti m).eval 0 = 0 := by
  have : (m : ℝ) ≠ 0 := by positivity
  simp only [simAnti, simPhi, eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_one, simSlope]
  field_simp
  ring

theorem simF_one (m : ℕ) : (simF m).eval 1 = 0 := by
  simp [simF, simG, simPhi, derivative_mul, derivative_pow]

/-- The kernel of the leading part. -/
noncomputable def simPsi (m n l : ℕ) : ℝ :=
  (simAnti m).eval ((l + 1 : ℕ) / n : ℝ) - (simAnti m).eval ((l : ℝ) / n)

theorem simPsi_kernel {m : ℕ} (hm : 1 ≤ m) : ∃ C, SimKernel C (simPsi m) ∧
    ∀ n l : ℕ, 1 ≤ n → l < n → |simPsi m n l - 1 / n * (simF m).eval ((l : ℝ) / n)| ≤ C * (1 / n) ^ 2 := by
  obtain ⟨T, hT, h1⟩ := simPoly_taylor (simAnti m)
  obtain ⟨L, hL, h2⟩ := simPoly_lip (simAnti m)
  obtain ⟨L', hL', h3⟩ := simPoly_lip (simF m)
  rw [simAnti_deriv] at h1
  have step : ∀ n l : ℕ, 1 ≤ n → ((l + 1 : ℕ) / n : ℝ) = (l : ℝ) / n + 1 / n := by
    intro n l _; push_cast; ring
  have y1 : ∀ n l : ℕ, 1 ≤ n → l < n → |(l : ℝ) / n| ≤ 1 := by
    intro n l hn hl
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast hl.le) (by positivity)
  have v1 : ∀ n : ℕ, 1 ≤ n → |1 / (n : ℝ)| ≤ 1 := by
    intro n hn
    rw [abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast hn) (by positivity)
  have main : ∀ n l : ℕ, 1 ≤ n → l < n →
      |simPsi m n l - 1 / n * (simF m).eval ((l : ℝ) / n)| ≤ T * (1 / n) ^ 2 := by
    intro n l hn hl
    rw [simPsi, step n l hn]
    exact h1 _ _ (y1 n l hn hl) (v1 n hn)
  refine ⟨2 * T + L + L' + 1, ⟨by positivity, fun n hn l hl => ?_, fun n hn l hl => ?_, fun n => ?_⟩,
    fun n l hn hl => (main n l hn hl).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
  · rw [simPsi, step n l hn]
    refine (h2 _ _ (y1 n l hn hl) (v1 n hn)).trans ?_
    rw [abs_of_nonneg (by positivity), mul_one_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have a1 := main n l hn (by omega)
    have a2 := main n (l + 1) hn hl
    have a3 := h3 _ _ (y1 n l hn (by omega)) (v1 n hn)
    rw [← step n l hn, abs_of_nonneg (by positivity : 0 ≤ 1 / (n : ℝ))] at a3
    have n0 : 0 ≤ 1 / (n : ℝ) := by positivity
    have a4 := mul_le_mul_of_nonneg_left a3 n0
    rw [← abs_of_nonneg n0, ← abs_mul, abs_of_nonneg n0] at a4
    have e : (2 * T + L + L' + 1) / (n : ℝ) ^ 2 = (2 * T + L + L' + 1) * (1 / n) ^ 2 := by
      rw [one_div, inv_pow]; rfl
    rw [e]
    have a5 : 0 ≤ (L + 1) * (1 / (n : ℝ)) ^ 2 := by positivity
    rw [abs_le] at *
    constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a4.1, a4.2]
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : ∑ l ∈ range n, simPsi m n l =
          ∑ l ∈ range n, ((fun k : ℕ => (simAnti m).eval ((k : ℝ) / n)) (l + 1) -
            (fun k : ℕ => (simAnti m).eval ((k : ℝ) / n)) l) := sum_congr rfl fun l _ => rfl
      rw [this, sum_range_sub (fun k : ℕ => (simAnti m).eval ((k : ℝ) / n)), div_self (by positivity),
        simAnti_one, Nat.cast_zero, zero_div, simAnti_zero hm, sub_zero]

/-- The horizontal link of multiplication by `2x/R`. -/
noncomputable def simP (b m i : ℕ) : ℝ :=
  √((normOP (nodes b) (rayW b m) i / normOP (nodes b) (rayW b m) (i - 1) : ℚ) : ℝ) / (((b : ℝ) + m + 1) / 2)

/-- `√(1 - θ)` to first order. -/
theorem sim_sqrt_one {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : |√(1 - θ) - (1 - θ / 2)| ≤ θ ^ 2 := by
  set s := √(1 - θ)
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ss : s ^ 2 = 1 - θ := Real.sq_sqrt (by linarith)
  have s1 : s ≤ 1 := by nlinarith
  have e : s - (1 - θ / 2) = -((1 - s) ^ 2 / 2) := by nlinarith
  have h2 : 1 - s ≤ θ := by nlinarith
  rw [e, abs_neg, abs_of_nonneg (by positivity)]
  nlinarith

theorem simP_sq {b m i : ℕ} (hb : 1 ≤ b) (hm : 1 ≤ m) (h1 : 1 ≤ i) (hi : i ≤ b) :
    simP b m i = √(1 - (((m : ℝ) ^ 2 - 1 / 4) / (((i : ℝ) + m) ^ 2 - 1 / 4) +
      (1 - ((m : ℝ) ^ 2 - 1 / 4) / (((i : ℝ) + m) ^ 2 - 1 / 4)) * (((i : ℝ) + m) / ((b : ℝ) + m + 1)) ^ 2)) := by
  obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
  have hl := linkAt hb m k (by omega)
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hR : (0 : ℝ) < ((b : ℝ) + m + 1) / 2 := by positivity
  rw [simP, Nat.add_sub_cancel, hl, div_eq_iff hR.ne', ← Real.sqrt_sq hR.le, ← Real.sqrt_mul']
  · congr 1
    unfold linkU
    have d1 : (0 : ℝ) < 2 * k + 2 * m + 1 := by positivity
    have d2 : (0 : ℝ) < 2 * k + 2 * m + 3 := by positivity
    have d3 : ((k + 1 : ℕ) + (m : ℝ)) ^ 2 - 1 / 4 = (2 * k + 2 * m + 1) * (2 * k + 2 * m + 3) / 4 := by
      push_cast; ring
    rw [d3]
    push_cast
    field_simp
    ring
  · positivity

theorem simP_aux {m i n b c t v A B : ℝ} (m1 : 1 ≤ m) (i1 : 1 ≤ i) (b1 : 1 ≤ b) (ib : i ≤ b)
    (hn' : n = i + 1 ∨ n = i) (hc : c = m ^ 2 - 1 / 4) (ht : t = i + m) (hv : v = 1 / n)
    (hA : A = c / (t ^ 2 - 1 / 4)) (hB : B = (t / (b + m + 1)) ^ 2) :
    |√(1 - (A + (1 - A) * B)) - (1 - c / 2 * v ^ 2)| ≤ 100 * m ^ 4 * (v ^ 3 + (n / b) ^ 2) := by
  have n1 : (1 : ℝ) ≤ n := by rcases hn' with h | h <;> rw [h] <;> linarith
  have nt : n ≤ t := by rcases hn' with h | h <;> rw [h, ht] <;> linarith
  have tn : t ≤ n + m := by rcases hn' with h | h <;> linarith
  have m0 : 0 < m := by linarith
  have n0 : 0 < n := by linarith
  have b0 : 0 < b := by linarith
  have tpos : 0 < t := by linarith
  have v0 : 0 < v := by rw [hv]; positivity
  have v1 : v ≤ 1 := by rw [hv, div_le_one (by linarith)]; exact n1
  have nv : n * v = 1 := by rw [hv]; field_simp
  have vt : 1 ≤ v * t := by linarith [mul_le_mul_of_nonneg_left nt v0.le, mul_comm n v]
  have c0 : 0 < c := by rw [hc]; nlinarith only [m1]
  have cm : c ≤ m ^ 2 := by rw [hc]; linarith
  have t0 : 0 < t ^ 2 - 1 / 4 := by nlinarith only [nt, n1]
  have A0 : 0 ≤ A := by rw [hA]; exact div_nonneg c0.le t0.le
  have A1 : A ≤ 1 := by rw [hA, div_le_one t0, hc]; nlinarith only [ht, m1, i1]
  have B0 : 0 ≤ B := by rw [hB]; positivity
  have hs : t / (b + m + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have B1 : B ≤ 1 := by rw [hB]; exact pow_le_one₀ (by positivity) hs
  -- `A` against `c v²`
  have hA2 : A ≤ 2 * m ^ 2 * v ^ 2 := by
    rw [hA, div_le_iff₀ t0]
    have h1 : 1 ≤ v ^ 2 * t ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ vt
    have h2 : v ^ 2 ≤ 1 := pow_le_one₀ v0.le v1
    have h3 := mul_nonneg (sq_nonneg m) (by linarith : 0 ≤ 2 * (v ^ 2 * t ^ 2 - v ^ 2 / 4) - 1)
    linarith
  have hA3 : |A - c * v ^ 2| ≤ 4 * m ^ 4 * v ^ 3 := by
    have e : A - c * v ^ 2 = A * v ^ 2 * (n ^ 2 - (t ^ 2 - 1 / 4)) := by
      have : n ^ 2 * v ^ 2 = 1 := by rw [← mul_pow, nv]; ring
      have h2 : A * (t ^ 2 - 1 / 4) = c := by rw [hA]; exact div_mul_cancel₀ _ t0.ne'
      linear_combination (-A) * this + v ^ 2 * h2
    have h3 : |n ^ 2 - (t ^ 2 - 1 / 4)| ≤ 2 * m * (t + 1) := by
      have a1 : (t - n) * (t + n) ≤ m * (2 * t) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      have a2 : 0 ≤ (t - n) * (t + n) := mul_nonneg (by linarith) (by linarith)
      have a3 : 1 ≤ m * (t + 1) := one_le_mul_of_one_le_of_one_le m1 (by linarith)
      rw [abs_le]; constructor <;> linarith
    have h4 : A * (t + 1) ≤ 2 * m ^ 2 * v := by
      rw [hA, div_mul_eq_mul_div, div_le_iff₀ t0]
      have t2 : 2 ≤ t := by rw [ht]; linarith
      have h5 : t + 1 ≤ 2 * v * (t ^ 2 - 1 / 4) := by
        have : t ^ 2 - 1 / 4 ≥ t * ((t + 1) / 2) := by nlinarith only [t2]
        have a1 := mul_le_mul_of_nonneg_left this v0.le
        have a2 := mul_le_mul_of_nonneg_right vt (by linarith : 0 ≤ t + 1)
        linarith
      calc c * (t + 1) ≤ m ^ 2 * (2 * v * (t ^ 2 - 1 / 4)) := mul_le_mul cm h5 (by linarith) (by positivity)
        _ = _ := by ring
    rw [e, abs_mul, abs_of_nonneg (by positivity)]
    calc A * v ^ 2 * _ ≤ A * v ^ 2 * (2 * m * (t + 1)) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 2 * m * v ^ 2 * (A * (t + 1)) := by ring
      _ ≤ 2 * m * v ^ 2 * (2 * m ^ 2 * v) := mul_le_mul_of_nonneg_left h4 (by positivity)
      _ = 4 * m ^ 3 * v ^ 3 := by ring
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have := mul_le_mul_of_nonneg_left m1 (pow_nonneg m0.le 3)
        linarith
  have hB2 : B ≤ 4 * m ^ 2 * (n / b) ^ 2 := by
    have : t / (b + m + 1) ≤ 2 * m * (n / b) := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
      have : t ≤ 2 * m * n := by
        have h1 := mul_nonneg (sub_nonneg.2 m1) (sub_nonneg.2 n1)
        have h2 := one_le_mul_of_one_le_of_one_le m1 n1
        linarith
      have h1 := mul_le_mul_of_nonneg_right this b0.le
      have h2 : 0 ≤ 2 * m * n * (m + 1) := by positivity
      linarith
    calc B ≤ (2 * m * (n / b)) ^ 2 := by
          rw [hB]; exact pow_le_pow_left₀ (by positivity) this 2
      _ = _ := by ring
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = A + (1 - A) * B := ⟨_, rfl⟩
  rw [← hθ]
  have θ0 : 0 ≤ θ := by rw [hθ]; exact add_nonneg A0 (mul_nonneg (by linarith) B0)
  have θ1 : θ ≤ 1 := by rw [hθ]; nlinarith only [A0, A1, B0, B1]
  have hs2 := sim_sqrt_one θ0 θ1
  have θ2 : θ ^ 2 ≤ 2 * A ^ 2 + 2 * B := by
    have h1 : θ ≤ A + B := by rw [hθ]; linarith [mul_nonneg A0 B0]
    have : θ ^ 2 ≤ (A + B) ^ 2 := pow_le_pow_left₀ θ0 h1 2
    have h2 : B ^ 2 ≤ B := by nlinarith only [B0, B1]
    nlinarith only [sq_nonneg (A - B), this, h2]
  have A4 : A ^ 2 ≤ 4 * m ^ 4 * v ^ 3 := by
    calc A ^ 2 ≤ (2 * m ^ 2 * v ^ 2) ^ 2 := pow_le_pow_left₀ A0 hA2 2
      _ = 4 * m ^ 4 * (v ^ 3 * v) := by ring
      _ ≤ 4 * m ^ 4 * (v ^ 3 * 1) := by gcongr
      _ = _ := by ring
  have hB3 : B ≤ 4 * m ^ 4 * (n / b) ^ 2 := by
    refine hB2.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    linarith [pow_le_pow_right₀ m1 (show 2 ≤ 4 by norm_num)]
  have e : √(1 - θ) - (1 - c / 2 * v ^ 2) =
      (√(1 - θ) - (1 - θ / 2)) - (A - c * v ^ 2) / 2 - (1 - A) * B / 2 := by rw [hθ]; ring
  have hAB : (1 - A) * B ≤ B := by linarith [mul_nonneg A0 B0]
  have hAB0 : 0 ≤ (1 - A) * B := mul_nonneg (by linarith) B0
  have q0 : 0 ≤ m ^ 4 * v ^ 3 := by positivity
  have q1 : 0 ≤ m ^ 4 * (n / b) ^ 2 := by positivity
  rw [e]
  rw [abs_le] at hs2 hA3 ⊢
  constructor <;> linarith [hs2.1, hs2.2, hA3.1, hA3.2]

/-- **(4.6)** for the horizontal links near the index `n`, `i = n - 1` or `i = n`. -/
theorem simP_near {m : ℕ} (hm : 1 ≤ m) : ∃ K : ℝ, 0 ≤ K ∧ ∀ b n i : ℕ, 1 ≤ b → 1 ≤ i → i ≤ b →
    (n = i + 1 ∨ n = i) → |simP b m i - (1 - ((m : ℝ) ^ 2 - 1 / 4) / 2 * (1 / (n : ℝ)) ^ 2)| ≤
      K * ((1 / (n : ℝ)) ^ 3 + ((n : ℝ) / b) ^ 2) := by
  refine ⟨100 * (m : ℝ) ^ 4, by positivity, fun b n i hb hi hib hn => ?_⟩
  rw [simP_sq hb hm hi hib]
  refine simP_aux (i := i) (by exact_mod_cast hm) (by exact_mod_cast hi) (by exact_mod_cast hb)
    (by exact_mod_cast hib) ?_ rfl rfl rfl rfl rfl
  rcases hn with rfl | rfl
  · left; push_cast; ring
  · right; rfl

end LowerDegrees
