/-
"A Uniform Volume Gap at Equal Weights", Section 5: the line after the bend (`eq:upper-final-line` of the TeX), the lower
bound of `ρ`, and the size of the coefficients, in real variables. Notation as in `UpperReal.lean`.
-/
import UniformGap.UpperReal

namespace UniformGap.UpperReal

/-! ### After the bend -/

/-- The three coefficients on the last segment. `R = ε sign Δ`, `C₁ = εΣ + (R - ε)s₀`. -/
theorem bend_coeff {R C₁ Sg s₀ s l z w x τ : ℝ} (hR : R = 1 / 16 ∨ R = 0 ∨ R = -(1 / 16))
    (hC : C₁ = Sg / 16 + (R - 1 / 16) * s₀) (h1 : 2 * Sg - 1 ≤ s₀) (h2 : s₀ ≤ 2 * Sg + 1)
    (hS : 2 ≤ Sg) (hSl : Sg ≤ 2 * l) (hs : 0 ≤ s) (hsl : s ≤ 4 * l) (hz : 0 ≤ z) (hzl : z ≤ 2 * l)
    (hw : 0 ≤ w) (hwl : w ≤ 2 * l) (hx : l ≤ x) (hτ0 : 0 ≤ τ) (hτ : τ ≤ 1) :
    |C₁ * τ - 2 * R * s| ≤ l / 2 ∧ -(l / 2) ≤ C₁ - R * z ∧ C₁ - R * z ≤ l ∧
      0 ≤ 2 * x - R * w + C₁ := by
  subst hC
  have a1 : 0 ≤ Sg * τ := mul_nonneg (by linarith) hτ0
  have a2 : Sg * τ ≤ Sg := mul_le_of_le_one_right (by linarith) hτ
  rcases hR with rfl | rfl | rfl
  · refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · have b1 : 0 ≤ (s₀ - Sg) * τ := mul_nonneg (by linarith) hτ0
    have b2 : (s₀ - Sg) * τ ≤ s₀ - Sg := mul_le_of_le_one_right (by linarith) hτ
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩
  · have b1 : 0 ≤ (2 * s₀ - Sg) * τ := mul_nonneg (by linarith) hτ0
    have b2 : (2 * s₀ - Sg) * τ ≤ 2 * s₀ - Sg := mul_le_of_le_one_right (by linarith) hτ
    refine ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith, by linarith, by linarith⟩

/-- `2W ≥ ε|Δ| + (11/8) l H` on the last segment. -/
theorem final_line {z w t v ez ew H R C₁ Δ M : ℝ} (hw : 0 < w)
    (ht0 : 0 ≤ t) (ht : t ≤ 1 / 2) (htv : t ≤ v) (hH : 1 ≤ H) (hd : |z - w| ≤ H - 1)
    (hez : 0 ≤ ez) (hew : ew ≤ 1 / 6) (hM : M = Δ - 2 * (t * z) ^ 2 + 2 * (v * w) ^ 2)
    (c1 : |C₁ * (1 - t ^ 4) - 2 * R * (z + w)| ≤ (z - t * z) / 2)
    (c2 : -((z - t * z) / 2) ≤ C₁ - R * z) (c2' : C₁ - R * z ≤ z - t * z)
    (c3 : 0 ≤ 2 * (w + H - t * z) - R * w + C₁)
    {Vz Vw : ℝ} (hVz : Vz = z * (1 - t ^ 4) + ez) (hVw : Vw = w * (1 - v ^ 4) + ew) :
    R * Δ + 11 / 8 * (z - t * z) * H ≤
      ((1 - R) * (z + w) + H - 2 * (t * z) + C₁ + (H - (z - w))) * Vz -
      ((1 - R) * (z + w) + H - 2 * (t * z) + C₁ - (H - (z - w))) * Vw +
      R * margin M z w (t * z) (v * w) Vz Vw := by
  obtain ⟨l, hl⟩ : ∃ l, l = z - t * z := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U, U = w * (v ^ 4 - t ^ 4) := ⟨_, rfl⟩
  have hl0 : 0 ≤ l := by rw [hl]; nlinarith
  have hU0 : 0 ≤ U := by
    rw [hU]; exact mul_nonneg hw.le (sub_nonneg.2 (pow_le_pow_left₀ ht0 htv 4))
  have expand : ((1 - R) * (z + w) + H - 2 * (t * z) + C₁ + (H - (z - w))) * Vz -
      ((1 - R) * (z + w) + H - 2 * (t * z) + C₁ - (H - (z - w))) * Vw +
      R * margin M z w (t * z) (v * w) Vz Vw =
      2 * l * ((H - t * (z - w)) * (1 + t + t ^ 2 + t ^ 3) + U) + R * Δ +
      (C₁ * (1 - t ^ 4) - 2 * R * (z + w)) * (z - w) + (C₁ - R * z) * U +
      (2 * (w + H - t * z) - R * w + C₁) * ez - (2 * l + (C₁ - R * z)) * ew := by
    rw [hVz, hVw, hM, hU, hl]; unfold margin; ring
  rw [expand, ← hl]
  rw [← hl] at c1 c2 c2'
  have h1 : H * (15 / 16) ≤ (H - t * (z - w)) * (1 + t + t ^ 2 + t ^ 3) := by
    have b1 : H * (1 - t) ≤ H - t * (z - w) := by nlinarith [(abs_le.1 hd).2]
    have b2 := mul_le_mul_of_nonneg_right b1 (show 0 ≤ 1 + t + t ^ 2 + t ^ 3 by positivity)
    have t4 : t ^ 4 ≤ (1 / 2) ^ 4 := pow_le_pow_left₀ ht0 ht 4
    have b3 : H * (15 / 16) ≤ H * (1 - t ^ 4) :=
      mul_le_mul_of_nonneg_left (by norm_num at t4; linarith) (by linarith)
    have b4 : H * (1 - t) * (1 + t + t ^ 2 + t ^ 3) = H * (1 - t ^ 4) := by ring
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 hl0
  have h3 : -(l / 2 * (H - 1)) ≤ (C₁ * (1 - t ^ 4) - 2 * R * (z + w)) * (z - w) := by
    have : |(C₁ * (1 - t ^ 4) - 2 * R * (z + w)) * (z - w)| ≤ l / 2 * (H - 1) := by
      rw [abs_mul]; exact mul_le_mul c1 hd (abs_nonneg _) (by linarith)
    exact (abs_le.1 this).1
  have h4 := mul_le_mul_of_nonneg_right c2 hU0
  have h5 := mul_nonneg c3 hez
  have h6 : (2 * l + (C₁ - R * z)) * ew ≤ (2 * l + (C₁ - R * z)) * (1 / 6) :=
    mul_le_mul_of_nonneg_left hew (by linarith)
  nlinarith [mul_nonneg hl0 hU0]

/-- The size of `|Δ|/16 + QH` when `a ≠ b`. -/
theorem delta_large {a b m n B H Q Δ : ℝ} (hΔ : Δ = a ^ 2 + m ^ 2 - b ^ 2 - n ^ 2)
    (hab : 1 / 2 ≤ |a - b|) (hB : B ≤ a) (hb : 0 ≤ b) (hB0 : 0 ≤ B) (hm0 : 0 ≤ m) (hn0 : 0 ≤ n)
    (hm : m ≤ 8 * H) (hn : n ≤ 8 * H) (hH : 0 ≤ H) (hQ : 2 * H ≤ Q) :
    B / 64 ≤ |Δ| / 16 + Q * H := by
  have h1 : B / 2 ≤ |a ^ 2 - b ^ 2| := by
    rw [show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring, abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
    nlinarith
  have h2 : |a ^ 2 - b ^ 2| ≤ |Δ| + 64 * H ^ 2 := by
    have e : a ^ 2 - b ^ 2 = Δ + (n ^ 2 - m ^ 2) := by rw [hΔ]; ring
    have h3 : |n ^ 2 - m ^ 2| ≤ 64 * H ^ 2 := abs_le.2 ⟨by nlinarith, by nlinarith⟩
    rw [e]; exact (abs_add_le _ _).trans (by linarith)
  have h4 : 2 * H * H ≤ Q * H := mul_le_mul_of_nonneg_right hQ hH
  have h5 := abs_nonneg Δ
  nlinarith

/-! ### The lower bound of `ρ` -/

/-- `ρ² = (S' - J)(S' + H)(H² - d²) ≥ S'² p` for `p ≤ h` and `2p ≤ S' + 1 - |d|`. -/
theorem rho_sq {s H d p : ℝ} (hs : H + 1 ≤ s) (hd : |d| ≤ H - 1) (hp0 : 0 ≤ p)
    (hp1 : p ≤ H - 1 / 2) (hp2 : 2 * p ≤ s + 1 - |d|) :
    s ^ 2 * p ≤ (s - H + 1) * (s + H) * ((H - d) * (H + d)) := by
  have e : (H - d) * (H + d) = (H - |d|) * (H + |d|) := by
    have := sq_abs d; linear_combination this
  rw [e]
  have hx := abs_nonneg d
  generalize |d| = x at *
  rcases le_total (2 * H) s with h | h
  · have h1 : 2 * p ≤ (H - x) * (H + x) := by nlinarith
    have h2 : s / 2 * s ≤ (s - H + 1) * (s + H) := by nlinarith
    have := mul_le_mul h2 h1 (by linarith) (by nlinarith)
    nlinarith
  · have h1 : 4 / 3 * p ≤ (s - H + 1) * (H - x) := by
      nlinarith [mul_nonneg (show 0 ≤ s - H + 1 - 2 by linarith) (show 0 ≤ H - x - 1 by linarith)]
    have h2 : 3 / 4 * s ^ 2 ≤ (s + H) * (H + x) := by
      nlinarith [mul_nonneg (show 0 ≤ H - s / 2 by linarith) (show 0 ≤ s by linarith)]
    have := mul_le_mul h1 h2 (by positivity) (mul_nonneg (by linarith) (by linarith))
    nlinarith

/-! ### The size of the coefficients -/

/-- `|L(S') - τ_∞ S'| ≤ 5K/2` on the last segment. -/
theorem coeff_last {R C₁ Sg s₀ P Q H : ℝ} (hR : R = 1 / 16 ∨ R = 0 ∨ R = -(1 / 16))
    (hSg : Sg = P + Q) (hC : C₁ = Sg / 16 + (R - 1 / 16) * s₀) (h1 : 2 * Sg - 1 ≤ s₀)
    (h2 : s₀ ≤ 2 * Sg + 1) (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hH : 1 ≤ H) :
    |H - 2 * P + C₁| ≤ 5 / 2 * (H + P + Q) := by
  subst hC hSg
  rcases hR with rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `|L(S') - τ_∞ S'| ≤ 5K/2` before the bend. -/
theorem coeff_first {R Sg s₀ s P Q H : ℝ} (hR : R = 1 / 16 ∨ R = 0 ∨ R = -(1 / 16))
    (hSg : Sg = P + Q) (h2 : s₀ ≤ 2 * Sg + 1) (hs : 0 ≤ s) (hs' : s ≤ s₀)
    (hP : 1 ≤ P) (hQ : 1 ≤ Q) (hH : 1 ≤ H) :
    |15 / 16 * s + H - 31 / 16 * P + 1 / 16 * Q - (1 - R) * s| ≤ 5 / 2 * (H + P + Q) := by
  subst hSg
  rcases hR with rfl | rfl | rfl <;> exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The sum of the bounds, `≤ 6K`. -/
theorem coeff_sum {L τ s f β sh P Q H J : ℝ} (hJ : H = J + 1) (hL : |L - τ * s| ≤ 5 / 2 * (H + P + Q))
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ 17 / 16) (hs : 0 ≤ s) (hf1 : s - 1 - J ≤ f) (hf2 : f ≤ s + 1)
    (hH : 1 ≤ H) (hβ0 : 0 ≤ β) (hβ : β ≤ 2 * H) (hsh0 : 0 ≤ sh) (hsh : sh ≤ 4 / 3 * Q)
    (hP : 0 ≤ P) :
    |max 0 L + sh - τ * f| + |β + sh| ≤ 6 * (H + P + Q) := by
  have h1 : |max 0 L - τ * s| ≤ 5 / 2 * (H + P + Q) := by
    have h0 : 0 ≤ τ * s := mul_nonneg hτ0 hs
    obtain ⟨a, b⟩ := abs_le.1 hL
    rcases le_total 0 L with h | h
    · rw [max_eq_right h]; exact hL
    · rw [max_eq_left h]; exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 : |τ * (s - f)| ≤ 17 / 16 * H := by
    rw [abs_mul, abs_of_nonneg hτ0]
    exact mul_le_mul hτ (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg _) (by norm_num)
  obtain ⟨a1, b1⟩ := abs_le.1 h1
  obtain ⟨a2, b2⟩ := abs_le.1 h2
  have h3 : |max 0 L + sh - τ * f| ≤ 5 / 2 * (H + P + Q) + 17 / 16 * H + sh :=
    abs_le.2 ⟨by linarith, by linarith⟩
  rw [abs_of_nonneg (by linarith : 0 ≤ β + sh)]
  linarith

end UniformGap.UpperReal
