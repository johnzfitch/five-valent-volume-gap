/-
"A Uniform Volume Gap at Equal Weights", Section 7.3: the linear part `t ≤ A/2 - 1` in the proof of Lemma 7.4.
-/
import UniformGap.MiddleAddTrans
import UniformGap.MiddleSmall

namespace UniformGap.MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

lemma t1 : 1 ≤ x + w - h := by
  have h1 := H.hr; have h2 := H.hs; have h3 := H.r1; have h4 := H.s1
  rcases H.hσ with h' | h' <;> rw [h'] at h1 h2 <;> linarith

lemma linear_x (hh : h ≤ A / 100) {t : ℝ} (ht : t = x + w - h) (ht' : t ≤ A / 2 - 1) : x ≤ 26 / 100 * A := by
  linarith [H.hxw]

/-- `w = 1` forces `h = x`, `t = 1`. -/
lemma w_one (hw : w = 1) : h = x := by
  have h1 := H.hr; have h2 := H.hs; have h3 := H.r1; have h4 := H.s1; have h5 := H.hxw
  rcases H.hσ with h' | h' <;> rw [h'] at h1 h2 <;> linarith

/-- The linear part for `x ≤ 10h`. -/
lemma linear_one (hh : h ≤ A / 100) {t : ℝ} (ht : t = x + w - h) (ht' : t ≤ A / 2 - 1) (hx : x ≤ 10 * h) :
    -(200 * (h * E)) ≤ D + t * (X - Y) := by
  obtain ⟨k1, k2, k3, k4⟩ := H.small_E (H.linear_x hh ht ht')
  obtain ⟨hA, hQ, hQP, hwx, hσ, hQP', hde⟩ := H.small_h hh
  have hwx := abs_le.1 hwx
  have hfc := H.first_coord; have hz := H.hz; have h1 := H.h1; have hM := H.M8; have hV := H.V0; have he := H.e0
  have hX : 0 ≤ X := by linarith
  have hd := H.del0; have hz32 := H.z32
  have hPz : 0 ≤ P ^ 2 - z ^ 2 := by
    have : z ≤ P := by linarith [H.hP, H.hdel]
    nlinarith only [this, hz32]
  have hhV : 0 ≤ h * V := by positivity
  have heA : 0 ≤ e * A := by positivity
  have hXE : h * X ≤ h * E := by gcongr; linarith
  have hE0 : 0 ≤ E := by linarith
  have hEh : E ≤ h * E := by have := mul_le_mul_of_nonneg_right h1 hE0; linarith
  have het : 0 ≤ et ^ 2 * (1 + q) ^ 2 := by positivity
  rcases H.hc₂ with ⟨hw, hc⟩ | ⟨hw, hQ1, hc0⟩
  · have hY := Y_bound hw H.hq H.q0 hc
    rw [← H.hY, ← H.hV] at hY
    have hm : max (Q - w) 0 ≤ 101 / 100 * A := max_le (by linarith) (by linarith)
    have hY' : Y ≤ 114 * A + 3 * V := by linarith
    have ht0 : 0 ≤ t := by linarith [H.t1]
    have ht20 : t ≤ 20 * h := by linarith
    have h2 : t * Y ≤ (20 * h) * (114 * A + 3 * V) := by
      have : 0 ≤ 114 * A + 3 * V := by linarith
      calc t * Y ≤ t * (114 * A + 3 * V) := by gcongr
        _ ≤ _ := by gcongr
    have h3 : (z - h) * X ≤ t * X := by gcongr; linarith
    have h4 : h * (50 * A) ≤ h * X := by gcongr
    have hc₂ := H.c₂_ge
    rw [H.hD]; linarith
  · have hhx := H.w_one hw
    have ht1 : t = 1 := by linarith
    have hYc : Y = c₂ := by rw [H.hY, hw, hQ1]; ring
    have h3 : z * X ≤ h * X := by gcongr; linarith
    rw [H.hD, ht1, hYc]; linarith

/-- The equation of the profile `X + z = (P⁴ - P²)/(z(z² - 1))`. -/
lemma GX_eq : (X + z) * (z * (z ^ 2 - 1)) = P ^ 4 - P ^ 2 := by
  have hz : 0 < z := by linarith [H.z32]
  have h1 : (X + z) * (z * (z ^ 2 - 1)) = (z * X + z ^ 2) * (z ^ 2 - 1) := by ring
  have h2 : z * X = del * z * ((1 + p) * (1 + p ^ 2)) + c₁ := by rw [H.hX]; field_simp
  rw [h1, h2, ← H.pz, ← H.hp]
  linear_combination H.hc₁

lemma GY_eq (hw : 2 ≤ w) : (Y + w) * (w * (w ^ 2 - 1)) = Q ^ 4 - Q ^ 2 := by
  have hc : c₂ * (w ^ 2 - 1) = q ^ 2 * (q ^ 2 - 1) * w ^ 2 := by
    rcases H.hc₂ with h | h
    · exact h.2
    · linarith [h.1]
  have hw0 : 0 < w := by linarith
  have h1 : (Y + w) * (w * (w ^ 2 - 1)) = (w * Y + w ^ 2) * (w ^ 2 - 1) := by ring
  have h2 : w * Y = (Q - w) * w * ((1 + q) * (1 + q ^ 2)) + c₂ := by rw [H.hY]; field_simp
  rw [h1, h2, ← H.hq]
  linear_combination hc

set_option maxHeartbeats 400000 in
/-- The difference of the profiles on `x > 10h`. The last term is the gain of Lemma 7.4. -/
lemma profile_diff (hh : h ≤ A / 100) (hxA : x ≤ 26 / 100 * A) (hx : 10 * h < x) :
    1 / 2 * (max (P - Q) 0 / A * X) - 16 * (h / x * (X + z)) - h ≤ X - Y ∧ |Y| ≤ 2 * (X + z) := by
  obtain ⟨k1, k2, k3, k4⟩ := H.small_E hxA
  obtain ⟨hA, hQ, hQP, hwx, hσ, hQP', hde⟩ := H.small_h hh
  have hwx := abs_le.1 hwx
  have h1 := H.h1; have hz := H.hz; have hP := H.hP; have hQ1 := H.Q1; have hxw := H.hxw
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hx10 : 10 ≤ x := by linarith
  have hw9 : 9 / 10 * x ≤ w := by linarith
  have hw11 : w ≤ 11 / 10 * x := by linarith
  have hz95 : 95 / 100 * x ≤ z := by linarith
  have hw2 : 2 ≤ w := by linarith
  have hGX := H.GX_eq; have hGY := H.GY_eq hw2
  obtain ⟨G, hG⟩ : ∃ G, X + z = G := ⟨_, rfl⟩
  obtain ⟨G', hG'⟩ : ∃ G', Y + w = G' := ⟨_, rfl⟩
  rw [hG] at hGX; rw [hG'] at hGY
  have hG0 : 0 < G := by linarith
  have hXG : X ≤ G := by linarith
  have hx2 : 100 ≤ x ^ 2 := by nlinarith only [hx10]
  -- the cubes
  set Kz := z * (z ^ 2 - 1) with hKz
  set Kw := w * (w ^ 2 - 1) with hKw
  have hKz1 : 84 / 100 * x ^ 3 ≤ Kz := by
    have h2 : (95 / 100 * x) ^ 2 ≤ z ^ 2 := by gcongr
    have h3 : (95 / 100 * x) * (89 / 100 * x ^ 2) ≤ z * (z ^ 2 - 1) := by gcongr <;> linarith
    have : 0 ≤ x ^ 3 := by positivity
    linarith
  have hKz2 : Kz ≤ x ^ 3 := by
    have h2 : z ^ 2 ≤ x ^ 2 := by gcongr <;> linarith
    have h3 : z * (z ^ 2 - 1) ≤ x * x ^ 2 := by
      apply mul_le_mul <;> first | linarith | (nlinarith only [hz95, hx10])
    linarith
  have hKw1 : 72 / 100 * x ^ 3 ≤ Kw := by
    have h2 : (9 / 10 * x) ^ 2 ≤ w ^ 2 := by gcongr
    have h3 : (9 / 10 * x) * (8 / 10 * x ^ 2) ≤ w * (w ^ 2 - 1) := by gcongr; linarith
    linarith
  have hKw2 : Kw ≤ 134 / 100 * x ^ 3 := by
    have h2 : w ^ 2 ≤ (11 / 10 * x) ^ 2 := by gcongr
    have h3 : w * (w ^ 2 - 1) ≤ (11 / 10 * x) * (11 / 10 * x) ^ 2 := by
      apply mul_le_mul <;> first | linarith | (nlinarith only [hw2])
    have : 0 ≤ x ^ 3 := by positivity
    linarith
  have hx3 : 0 < x ^ 3 := by positivity
  have hKz0 : 0 < Kz := by linarith
  have hKw0 : 0 < Kw := by linarith
  have hKd : -(h * (4 * x ^ 2)) ≤ Kw - Kz := by
    have h2 : Kw - Kz = (w - z) * (w ^ 2 + w * z + z ^ 2 - 1) := by rw [hKz, hKw]; ring
    have h3 : 0 ≤ w ^ 2 + w * z + z ^ 2 - 1 := by nlinarith only [hw2, H.z32]
    have h4 : w ^ 2 + w * z + z ^ 2 - 1 ≤ 4 * x ^ 2 := by
      have h5 : w ^ 2 ≤ (11 / 10 * x) ^ 2 := by gcongr
      have h6 : z ^ 2 ≤ x ^ 2 := by gcongr <;> linarith
      have h7 : w * z ≤ (11 / 10 * x) * x := by gcongr <;> linarith
      linarith
    rw [h2]
    have h5 : -h * (w ^ 2 + w * z + z ^ 2 - 1) ≤ (w - z) * (w ^ 2 + w * z + z ^ 2 - 1) := by gcongr; linarith
    have h6 : h * (w ^ 2 + w * z + z ^ 2 - 1) ≤ h * (4 * x ^ 2) := by gcongr
    linarith
  -- the numerators
  have hP99 : 99 / 100 * A ≤ P := by linarith
  have hP0 : 0 < P := by linarith
  have hGP : 0 < P ^ 4 - P ^ 2 := by rw [← hGX]; positivity
  have hdiff : (P ^ 4 - P ^ 2) - (Q ^ 4 - Q ^ 2) = (P - Q) * ((P + Q) * (P ^ 2 + Q ^ 2 - 1)) := by ring
  have hnum : max (P - Q) 0 / A * (P ^ 4 - P ^ 2) - 7 * (h / A) * (P ^ 4 - P ^ 2) ≤ (P ^ 4 - P ^ 2) - (Q ^ 4 - Q ^ 2) := by
    have h3 : 0 ≤ 7 * (h / A) * (P ^ 4 - P ^ 2) := by positivity
    rcases le_total Q P with h2 | h2
    · rw [max_eq_left (by linarith), hdiff]
      have h4 : (P - Q) / A * (P ^ 4 - P ^ 2) = (P - Q) * ((P ^ 4 - P ^ 2) / A) := by ring
      have h5 : (P ^ 4 - P ^ 2) / A ≤ (P + Q) * (P ^ 2 + Q ^ 2 - 1) := by
        rw [div_le_iff₀ hA0]
        have h6 : P ^ 4 - P ^ 2 = P * (P ^ 2 - 1) * P := by ring
        have h7 : 0 ≤ P ^ 2 - 1 := by nlinarith only [hP99, hA]
        rw [h6]
        have h8 : P * (P ^ 2 - 1) ≤ (P + Q) * (P ^ 2 + Q ^ 2 - 1) := by
          apply mul_le_mul <;> first | linarith | (nlinarith only [sq_nonneg Q])
        apply mul_le_mul h8 (by linarith) hP0.le
        have : 0 ≤ P ^ 2 + Q ^ 2 - 1 := by nlinarith only [sq_nonneg Q, h7]
        positivity
      rw [h4]
      have := mul_le_mul_of_nonneg_left h5 (by linarith : 0 ≤ P - Q)
      linarith
    · rw [max_eq_right (by linarith), hdiff, zero_div, zero_mul]
      have h4 : (Q - P) * ((P + Q) * (P ^ 2 + Q ^ 2 - 1)) ≤ (3 / 2 * h) * ((201 / 100 * A) * (203 / 100 * A ^ 2)) := by
        have h5 : P ^ 2 ≤ A ^ 2 := by gcongr; linarith
        have h6 : Q ^ 2 ≤ (101 / 100 * A) ^ 2 := by gcongr
        have h7 : 0 ≤ P ^ 2 + Q ^ 2 - 1 := by nlinarith only [sq_nonneg P, hQ1]
        have h8 : P ^ 2 + Q ^ 2 - 1 ≤ 203 / 100 * A ^ 2 := by linarith [sq_nonneg A]
        have h9 : P + Q ≤ 201 / 100 * A := by linarith
        have h10 : 0 ≤ Q - P := by linarith
        gcongr
      have h5 : 96 / 100 * A ^ 4 ≤ P ^ 4 - P ^ 2 := by
        have h6 : (995 / 1000 * A) ^ 4 ≤ P ^ 4 := by gcongr; linarith
        have h7 : P ^ 2 ≤ A ^ 2 := by gcongr; linarith
        have h8 : A ^ 2 * 10000 ≤ A ^ 2 * A ^ 2 := by gcongr; nlinarith only [hA]
        norm_num [mul_pow] at h6
        linarith [sq_nonneg (A ^ 2)]
      have h6 : 7 * (h / A) * (96 / 100 * A ^ 4) ≤ 7 * (h / A) * (P ^ 4 - P ^ 2) := by gcongr
      have h7 : 7 * (h / A) * (96 / 100 * A ^ 4) = 672 / 100 * (h * A ^ 3) := by field_simp; ring
      have : 0 ≤ h * A ^ 3 := by positivity
      linarith
  have hhA : h / A ≤ 1 / 100 := by rw [div_le_iff₀ hA0]; linarith
  have hhA' : h / A ≤ 26 / 100 * (h / x) := by
    rw [div_le_iff₀ hA0]
    have : 26 / 100 * (h / x) * A = h / x * (26 / 100 * A) := by ring
    rw [this]
    have h2 : h / x * x ≤ h / x * (26 / 100 * A) := by gcongr
    have h3 : h / x * x = h := by field_simp
    linarith
  have hμ : 0 ≤ max (P - Q) 0 / A := by positivity
  set μ := max (P - Q) 0 / A with hμd
  constructor
  · -- `G - G'`
    have h2 : (1 / 2 * (μ * G) - 16 * (h / x * G)) * Kw ≤ (G - G') * Kw := by
      have h3 : (G - G') * Kw = G * (Kw - Kz) + ((P ^ 4 - P ^ 2) - (Q ^ 4 - Q ^ 2)) := by
        rw [← hGX, ← hGY]; ring
      have h4 := mul_le_mul_of_nonneg_left hKd hG0.le
      rw [← hGX] at hnum
      rw [← hGX, h3] at *
      have h5 : μ * G * (1 / 2 * Kw) ≤ μ * G * Kz := by gcongr; linarith
      have h6 : 7 * (h / A) * (G * Kz) ≤ 7 * (26 / 100 * (h / x)) * (G * (x ^ 3)) := by
        have h7 : G * Kz ≤ G * x ^ 3 := mul_le_mul_of_nonneg_left hKz2 hG0.le
        exact mul_le_mul (by linarith) h7 (by positivity) (by positivity)
      have h7 : G * (h * (4 * x ^ 2)) = 4 * (h / x * G * x ^ 3) := by field_simp
      have h8 : h / x * G * (72 / 100 * x ^ 3) ≤ h / x * G * Kw := by gcongr
      have h9 : 0 ≤ h / x * G * x ^ 3 := by positivity
      linarith
    have h3 := le_of_mul_le_mul_right h2 hKw0
    have h4 : μ * X ≤ μ * G := by gcongr
    have h5 : X - Y = (G - G') + (w - z) := by rw [← hG, ← hG']; ring
    rw [hG, h5]; linarith
  · have h2 : G' * Kw ≤ 19 / 10 * G * Kw := by
      rw [hGY]
      have h3 : Q ^ 4 - Q ^ 2 ≤ 107 / 100 * (P ^ 4 - P ^ 2) := by
        have h4 : 7 * (h / A) * (P ^ 4 - P ^ 2) ≤ 7 * (1 / 100) * (P ^ 4 - P ^ 2) := by gcongr
        have : 0 ≤ μ * (P ^ 4 - P ^ 2) := by positivity
        linarith
      rw [← hGX] at h3
      have h4 : G * Kz ≤ G * x ^ 3 := by gcongr
      have h5 : G * (72 / 100 * x ^ 3) ≤ G * Kw := by gcongr
      have : 0 ≤ G * x ^ 3 := by positivity
      linarith
    have h3 := le_of_mul_le_mul_right h2 hKw0
    have h4 : 0 ≤ G' := by
      have : 0 ≤ G' * Kw := by
        rw [hGY]; have : Q ^ 4 - Q ^ 2 = Q ^ 2 * (Q ^ 2 - 1) := by ring
        rw [this]; have : 0 ≤ Q ^ 2 - 1 := by nlinarith only [hQ1]
        positivity
      exact nonneg_of_mul_nonneg_left this hKw0
    have h5 : w ≤ G := by linarith
    rw [hG, abs_le]; constructor <;> linarith

/-- The linear part for `x > 10h`, with the gain. -/
lemma linear_two (hh : h ≤ A / 100) {t : ℝ} (ht : t = x + w - h) (ht' : t ≤ A / 2 - 1) (hx : 10 * h < x) :
    2 / 5 * (x * (max (P - Q) 0 / A * X)) - 200 * (h * E) ≤ D + t * (X - Y) := by
  have hxA := H.linear_x hh ht ht'
  obtain ⟨k1, k2, k3, k4⟩ := H.small_E hxA
  obtain ⟨hA, hQ, hQP, hwx, hσ, hQP', hde⟩ := H.small_h hh
  obtain ⟨g1, g2⟩ := H.profile_diff hh hxA hx
  have hwx := abs_le.1 hwx; have g2 := abs_le.1 g2
  have h1 := H.h1; have hz := H.hz; have hP := H.hP; have hxw := H.hxw; have hM := H.M8; have hV := H.V0; have he := H.e0
  have hA0 : 0 < A := by linarith
  have hx0 : 0 < x := by linarith
  have hhV : 0 ≤ h * V := by positivity
  have heA : 0 ≤ e * A := by positivity
  have hX0 : 0 ≤ X := by linarith
  have hXE : h * X ≤ h * E := by gcongr; linarith
  have hDD : D + t * (X - Y) = M + 2 * (P ^ 2 - Q ^ 2) + 2 * (w ^ 2 - z ^ 2) + (w - h + 1 / 2) * (X - Y) + (w - z) * Y := by
    have h2 := H.first_coord
    have h3 : et ^ 2 * (1 + q) ^ 2 + c₂ = w * Y - 2 * (Q ^ 2 - w ^ 2) := by
      have hw0 : w ≠ 0 := by have := H.w1; positivity
      have h4 : w * Y = (Q - w) * w * ((1 + q) * (1 + q ^ 2)) + c₂ := by rw [H.hY]; field_simp
      have h5 : et ^ 2 = (Q - w) ^ 2 := by rw [H.het, mul_pow, sq σ, H.σσ, one_mul]
      rw [h4, h5, ← H.hq]; ring
    have h4 : t = x + w - h := ht
    have h5 : x = z + 1 / 2 := by linarith
    rw [H.hD, h4, h5]; linear_combination h3 - h2
  have hg0 : 0 ≤ w - h + 1 / 2 := by linarith
  have hμ : 0 ≤ max (P - Q) 0 / A * X := by positivity
  set N := max (P - Q) 0 / A * X
  obtain ⟨S, hS⟩ : ∃ S, h / x * (X + z) = S := ⟨_, rfl⟩
  rw [hS] at g1
  have h2 := mul_le_mul_of_nonneg_left g1 hg0
  have h3 : 4 / 5 * x * N ≤ (w - h + 1 / 2) * N := by gcongr; linarith
  have h4 : (w - h + 1 / 2) * S ≤ h * (X + z) := by
    rw [← hS]
    have h5 : (w - h + 1 / 2) * (h / x * (X + z)) ≤ x * (h / x * (X + z)) := by
      have : 0 ≤ X + z := by linarith [H.z32]
      gcongr; linarith
    have h6 : x * (h / x * (X + z)) = h * (X + z) := by field_simp
    linarith
  have h5 : (w - h + 1 / 2) * h ≤ x * h := by gcongr; linarith
  have h6 : -(h * (2 * (X + z))) ≤ (w - z) * Y := by
    have h7 : |(w - z) * Y| ≤ h * (2 * (X + z)) := by
      rw [abs_mul]
      have : |w - z| ≤ h := abs_le.2 ⟨by linarith, by linarith⟩
      have : |Y| ≤ 2 * (X + z) := abs_le.2 g2
      gcongr
    exact (abs_le.1 h7).1
  have h8 : -(h * (4 * A)) ≤ P ^ 2 - Q ^ 2 := by
    rcases le_total Q P with h9 | h9
    · have : 0 ≤ P ^ 2 - Q ^ 2 := by nlinarith only [h9, H.Q1]
      have : 0 ≤ h * (4 * A) := by positivity
      linarith
    · have h10 : (Q - P) * (Q + P) ≤ (3 / 2 * h) * (201 / 100 * A) := by
        have : 0 ≤ Q + P := by linarith
        have : Q + P ≤ 201 / 100 * A := by linarith
        gcongr
      have : 0 ≤ h * A := by positivity
      linarith
  have h9 : -(h * (4 * A)) ≤ w ^ 2 - z ^ 2 := by
    have h10 : -h * (w + z) ≤ (w - z) * (w + z) := by
      have := H.w1; have := H.z32
      gcongr; linarith
    have h11 : h * (w + z) ≤ h * (4 * A) := by gcongr; linarith
    linarith
  have h10 : h * (50 * A) ≤ h * X := by gcongr
  have h11 : h * z ≤ h * A := by gcongr; linarith
  have h12 : x * h ≤ h * A := by have : h * x ≤ h * A := by gcongr; linarith
                                 linarith
  have : 0 ≤ h * A := by positivity
  rw [hDD]; linarith

end UniformGap.MidSite
