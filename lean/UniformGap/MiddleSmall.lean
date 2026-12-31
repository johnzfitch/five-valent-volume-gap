/-
"A Uniform Volume Gap at Equal Weights", Section 7.3: estimates at small `x`, among them equation (38), and a bound for `Y`.
-/
import UniformGap.MiddleSite

namespace UniformGap.MidSite

/-- `[Y]₊ ≤ 112 [Q - w]₊ + 3V` for `w ≥ 2`. -/
lemma Y_bound {Q w q c₂ : ℝ} (hw : 2 ≤ w) (hq : q * w = Q) (hq0 : 0 < q)
    (hc : c₂ * (w ^ 2 - 1) = q ^ 2 * (q ^ 2 - 1) * w ^ 2) :
    (Q - w) * ((1 + q) * (1 + q ^ 2)) + c₂ / w ≤ 112 * max (Q - w) 0 + 3 * ((Q - w) ^ 2 * (1 + q ^ 2) / w) := by
  have hw0 : 0 < w := by linarith
  have h3 : 3 ≤ w ^ 2 - 1 := by nlinarith
  have hV : 0 ≤ (Q - w) ^ 2 * (1 + q ^ 2) / w := by positivity
  have hcw : c₂ / w * (w ^ 2 - 1) = q ^ 2 * (q + 1) * (Q - w) := by
    rw [div_mul_eq_mul_div, hc, ← hq]; field_simp; ring
  rcases le_total Q w with h | h
  · have h1 : (Q - w) * ((1 + q) * (1 + q ^ 2)) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    have h2 : c₂ / w ≤ 0 := by
      have : c₂ / w * (w ^ 2 - 1) ≤ 0 := by
        rw [hcw]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
      by_contra h4; push Not at h4
      have : 0 < c₂ / w * (w ^ 2 - 1) := by positivity
      linarith
    have := le_max_right (Q - w) 0
    linarith
  · have hv : 0 ≤ Q - w := by linarith
    rw [max_eq_left hv]
    have h2 : c₂ / w ≤ q ^ 2 * (q + 1) * (Q - w) / 3 := by
      rw [le_div_iff₀ (by norm_num)]
      have h4 : 0 ≤ c₂ / w := by
        have : 0 ≤ c₂ / w * (w ^ 2 - 1) := by rw [hcw]; positivity
        exact nonneg_of_mul_nonneg_left this (by linarith)
      have := mul_le_mul_of_nonneg_left h3 h4
      linarith
    rcases le_total q 4 with h4 | h4
    · have h5 : (1 + q) * (1 + q ^ 2) ≤ (1 + 4) * (1 + 4 ^ 2) := by gcongr
      have h6 : q ^ 2 * (q + 1) ≤ 4 ^ 2 * (4 + 1) := by gcongr
      have h7 := mul_le_mul_of_nonneg_left h5 hv
      have h8 := mul_le_mul_of_nonneg_left h6 hv
      linarith
    · have h5 : (Q - w) ^ 2 * (1 + q ^ 2) / w = (Q - w) * ((q - 1) * (1 + q ^ 2)) := by
        rw [← hq]; field_simp
      have h6 : (1 + q) * (1 + q ^ 2) + q ^ 2 * (q + 1) / 3 ≤ 3 * ((q - 1) * (1 + q ^ 2)) := by
        have h7 : 0 ≤ q ^ 2 * (q - 4) := mul_nonneg (sq_nonneg q) (by linarith)
        have h8 : 0 ≤ q * (q - 4) := mul_nonneg hq0.le (by linarith)
        linarith
      have h7 := mul_le_mul_of_nonneg_left h6 hv
      rw [h5]; linarith

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

/-- The first coordinate of `𝒟`: `δ²(1+p)² + c₁ = zX - 2(P² - z²)`. -/
lemma first_coord : del ^ 2 * (1 + p) ^ 2 + c₁ = z * X - 2 * (P ^ 2 - z ^ 2) := by
  have h1 := H.z32
  have h3 : z * X = del * z * ((1 + p) * (1 + p ^ 2)) + c₁ := by rw [H.hX]; field_simp
  rw [h3, ← H.pz, ← H.hp]; ring

/-- Equation (38) and its companions, for `x ≤ 0.26 A`. -/
lemma small_E (hx : x ≤ 26 / 100 * A) :
    M + X + e * A / 2 + h * V ≤ E ∧ 148 / 100 ≤ ds ∧ 148 / 100 * h ≤ Cy ∧ 50 * A ≤ X := by
  have hA := H.A2; have hA0 : 0 < A := by linarith
  have hd := H.hdel; have hx2 := H.x2; have h1 := H.h1; have hs := H.s1; have hp1 := H.p1; have hz := H.z32
  have hd74 : 74 / 100 * A ≤ del := by linarith
  have hds : 148 / 100 ≤ ds := by
    have h5 : 148 / 100 * A ≤ ds * A := by linarith [H.ds_ge]
    exact le_of_mul_le_mul_right h5 hA0
  have hCy : 148 / 100 * h ≤ Cy := by
    have h5 : 148 / 100 * h * A ≤ Cy * A := by
      have : h * (74 / 100 * A) ≤ h * del := by gcongr
      linarith [H.Cy_del]
    exact le_of_mul_le_mul_right h5 hA0
  have hp : 38 / 10 ≤ p := by
    by_contra h2; push Not at h2
    linarith [mul_lt_mul_of_pos_right h2 (by linarith : 0 < z), H.hp, H.hP, H.hz]
  have hX : 70 * del ≤ X := by
    have h2 : (1 + 38 / 10) * (1 + (38 / 10) ^ 2) ≤ (1 + p) * (1 + p ^ 2) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 H.del0
    have h4 : 0 ≤ c₁ / z := div_nonneg H.c₁0 (by linarith)
    rw [H.hX]; linarith [H.del0]
  obtain ⟨e1, e2, e3, e4, e5, e6, hE⟩ := H.E_parts
  refine ⟨?_, hds, hCy, by linarith⟩
  have h2 : 148 / 100 * M ≤ ds * M := by have := H.M8; gcongr
  have h3 : 148 / 100 * X₂ ≤ ds * X₂ := by have := H.X₂_ge; gcongr
  have h4 : 148 / 100 * h * V ≤ Cy * V := by have := H.V0; gcongr
  have h5 : e * (74 / 100 * A) ≤ e * del := by have := H.e0; gcongr
  have h6 := H.hX₂; have := H.M8; have := H.del0
  have : 0 ≤ h * V := by have := H.V0; positivity
  have : 0 ≤ e * A := by have := H.e0; positivity
  linarith

/-- The size of `X` for `x ≤ A/8`. -/
lemma X_small (hx : x ≤ A / 8) :
    A ^ 4 ≤ 2 * x ^ 3 * X ∧ x ^ 3 * X ≤ 5 * A ^ 4 ∧ 256 * A ≤ X ∧ 16 ≤ A := by
  have hx2 := H.x2; have hz := H.z32; have hp1 := H.p1; have hzx := H.hz; have hP := H.hP; have hpz := H.hp
  have hz0 : 0 < z := by linarith
  have hA : 16 ≤ A := by linarith
  have hp : 8 ≤ p := by
    by_contra h2; push Not at h2
    linarith [mul_lt_mul_of_pos_right h2 hz0]
  have hXz : X = z * (p ^ 4 - 1) + c₁ / z := by rw [H.hX, ← H.pz]; ring
  have hc : 0 ≤ c₁ / z := div_nonneg H.c₁0 hz0.le
  have hP4 : z ^ 4 * p ^ 4 = P ^ 4 := by rw [← hpz]; ring
  have hPA : 31 / 32 * A ≤ P := by linarith
  have hp4 : (8 : ℝ) ^ 4 ≤ p ^ 4 := by gcongr
  have hlow : A ^ 4 ≤ 2 * x ^ 3 * X := by
    have h1 : 99 / 100 * (z * p ^ 4) ≤ X := by
      have := mul_le_mul_of_nonneg_left hp4 hz0.le
      rw [hXz]; linarith
    have h2 : (31 / 32 * A) ^ 4 ≤ P ^ 4 := by gcongr
    have h3 : z ^ 3 * (99 / 100 * (z * p ^ 4)) ≤ x ^ 3 * X := by
      have : z ≤ x := by linarith
      gcongr
    have h4 : z ^ 3 * (99 / 100 * (z * p ^ 4)) = 99 / 100 * P ^ 4 := by rw [← hP4]; ring
    have : 0 ≤ A ^ 4 := by positivity
    norm_num at h2
    linarith
  refine ⟨hlow, ?_, ?_, hA⟩
  · have h1 : c₁ / z ≤ 4 / 5 * (z * p ^ 4) := by
      have h2 := H.hc₁
      have h3 : 0 < z ^ 2 - 1 := by nlinarith only [hz]
      rw [div_le_iff₀ hz0]
      have h4 : c₁ * (z ^ 2 - 1) ≤ 4 / 5 * (z * p ^ 4) * z * (z ^ 2 - 1) := by
        rw [h2]
        have h5 : p ^ 2 * (p ^ 2 - 1) * z ^ 2 ≤ p ^ 4 * z ^ 2 := by
          have : 0 ≤ p ^ 2 * z ^ 2 := by positivity
          linarith
        have h6 : p ^ 4 * z ^ 2 * 1 ≤ p ^ 4 * z ^ 2 * (4 / 5 * (z ^ 2 - 1)) := by
          gcongr; nlinarith only [hz]
        linarith
      exact le_of_mul_le_mul_right h4 h3
    have h2 : X ≤ 9 / 5 * (z * p ^ 4) := by rw [hXz]; linarith
    have h3 : (3 / 4 * x) ^ 3 ≤ z ^ 3 := by gcongr; linarith
    have h4 : (3 / 4 * x) ^ 3 * X ≤ z ^ 3 * (9 / 5 * (z * p ^ 4)) := by
      have : 0 ≤ X := by linarith [H.X_ge, H.del0]
      gcongr
    have h5 : z ^ 3 * (9 / 5 * (z * p ^ 4)) = 9 / 5 * P ^ 4 := by rw [← hP4]; ring
    have h6 : P ^ 4 ≤ A ^ 4 := by have : 0 ≤ P := by linarith
                                  gcongr; linarith
    norm_num [mul_pow] at h4
    linarith
  · have h1 : x ^ 3 ≤ (A / 8) ^ 3 := by gcongr
    have hX0 : 0 ≤ X := by linarith [H.X_ge, H.del0]
    have h2 : A ^ 4 ≤ 2 * (A / 8) ^ 3 * X := hlow.trans (by gcongr)
    have h3 : 256 * A * A ^ 3 ≤ X * A ^ 3 := by linarith
    exact le_of_mul_le_mul_right h3 (by positivity)

end UniformGap.MidSite
