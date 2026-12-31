/-
"A Uniform Volume Gap at Equal Weights", Section 8.3: the cost before the simultaneous addition, equation (out-cost), at every
lower site.
-/
import UniformGap.OuterCost

namespace UniformGap
namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g bi Wt ℓ u : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
include H

/-- The second regime of the cost: `t` close to `L` and `s > 4 (L - t)`. -/
lemma cost_two {ω Fs Fb : ℝ} (hω : 1 / 2 ≤ ω) (hv : 2 * ω < v) (hu : 1 / 2 ≤ u) (hb0 : 0 ≤ bi)
    (hb : bi ≤ 2 * v + 2 + 2 * ω) (hW0 : 0 ≤ Wt) (hX2 : u * v * X₂ ≤ 2 * Wt) (hR : v * R / 32 ≤ Wt)
    (hW : 2 * Wt = (1 + Fs) * D + (Fb + 2 * v) * X + (2 * v - Fb) * Y) (h0 : 0 ≤ 1 + Fs) (h1 : 1 + Fs ≤ 2)
    (h2 : 0 ≤ Fb) (h3 : Fb ≤ 2 * ω) : bi ^ 2 * (X + Y) ≤ 200000 * x * Wt := by
  have hX := H.X0; have hY := H.Y1; have hR0 := H.R0; have hv0 := H.v1; have hz := H.z32; have hM := H.M8
  have hv1 : 1 < v := by linarith
  have hx : v ≤ x := by linarith [H.hx, H.t1]
  have hzx : z ≤ x := by linarith [H.hz]
  have hbv : bi ≤ 5 * v := by linarith
  have hb2 : bi ^ 2 ≤ 25 * v ^ 2 := by
    have := pow_le_pow_left₀ hb0 hbv 2; linarith
  have hvW : v * Wt ≤ x * Wt := by gcongr
  have hX20 := H.X₂0
  have hx0 : 0 ≤ x := by linarith
  have hxW0 : 0 ≤ x * Wt := by positivity
  have hxX0 : 0 ≤ x * X₂ := by positivity
  rcases le_or_gt (-(9 / 10 * v * X)) D with hD | hD
  · have e1 : -(9 / 5 * v * X) ≤ (1 + Fs) * D := by
      have h4 : 0 ≤ 9 / 10 * v * X := by positivity
      have h5 := mul_le_mul_of_nonneg_left hD h0
      have h6 := mul_le_mul_of_nonneg_right h1 h4
      linarith
    have e2 : 0 ≤ Fb * X := by positivity
    have e3 : v * Y ≤ (2 * v - Fb) * Y := by gcongr; linarith
    have e4 : v * (X + Y) ≤ 10 * Wt := by
      have : 0 ≤ v * Y := by positivity
      linarith
    calc bi ^ 2 * (X + Y) ≤ 25 * v ^ 2 * (X + Y) := by gcongr
      _ = 25 * v * (v * (X + Y)) := by ring
      _ ≤ 25 * v * (10 * Wt) := by gcongr
      _ ≤ _ := by linarith
  · have h4 := H.D_ge
    have h5 : X / z ≤ 2 / 3 * X := by
      rw [div_le_iff₀ (by linarith)]
      have : X * (3 / 2) ≤ X * z := by gcongr
      linarith
    have h6 := H.fz_sq; have hb1 := H.b1
    have hXpos : 0 < X := by
      rcases hX.eq_or_lt with h | h
      · rw [← h] at h6 h5 hD h4; linarith [sq_nonneg b]
      · exact h
    have h7 : 23 / 100 * v ≤ del := by
      have : (9 / 10 * v) * X ≤ (del + 2 / 3) * X := by linarith [sq_nonneg b]
      have := le_of_mul_le_mul_right this hXpos
      linarith
    have hdX := H.X_eq
    have h8 : b ≤ X := by
      have h9 : b ^ 2 ≤ (del + 2 / 3) * X := by
        have : 0 ≤ 9 / 10 * v * X := by positivity
        linarith
      have h10 : (del + 2 / 3) * X ≤ X * X := by gcongr; linarith
      exact (abs_le_of_sq_le_sq' (by linarith) hX).2
    have h9 := H.Y_le; have h10 := H.et_le_b
    have hd0 : 0 < del := by linarith
    -- `v X ≤ 7 x X₂`
    have h11 : v * X ≤ 7 * x * X₂ := by
      have h12 := H.X₂_del
      have h13 : del * v ≤ 1.45 * (x * X₂) := by
        have : del * (69 / 100 * v) ≤ X₂ * z := by
          calc del * (69 / 100 * v) ≤ del * (3 * del) := mul_le_mul_of_nonneg_left (by linarith) hd0.le
            _ = 3 * del ^ 2 := by ring
            _ ≤ _ := h12
        have h14 : X₂ * z ≤ X₂ * x := by gcongr
        linarith
      have h15 : v * X₂ ≤ x * X₂ := by gcongr
      rw [hdX]; linarith
    have h12 : v * X₂ ≤ 4 * Wt := by
      have : 1 / 2 * v * X₂ ≤ u * v * X₂ := by gcongr
      linarith
    have h13 : v ^ 2 * X ≤ 28 * x * Wt := by
      calc v ^ 2 * X = v * (v * X) := by ring
        _ ≤ v * (7 * x * X₂) := by gcongr
        _ = 7 * x * (v * X₂) := by ring
        _ ≤ 7 * x * (4 * Wt) := by gcongr
        _ = _ := by ring
    have h14 : v ^ 2 * R ≤ 32 * v * Wt := by
      calc v ^ 2 * R = 32 * v * (v * R / 32) := by ring
        _ ≤ _ := by gcongr
    calc bi ^ 2 * (X + Y) ≤ 25 * v ^ 2 * (X + (6 * X + 2 * R)) := by gcongr; linarith
      _ = 175 * (v ^ 2 * X) + 50 * (v ^ 2 * R) := by ring
      _ ≤ _ := by linarith

variable (K : OutStop h Q σ P t T S L f g)
include K

/-- Equation (out-cost). -/
theorem cost (W : OutW σ h M t v x T L f g b X Y D X₂ R bi Wt) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hℓx : ℓ * x ≤ h) :
    bi ^ 2 * (ℓ * (X + Y)) ≤
      200000 * (x + if x < A / 2 ∧ x < h then min (x ^ 2) ((min h A) ^ 2 / x) else 0) * Wt := by
  have hX20 := H.X₂0; have hM := H.M8; have hX := H.X0; have hY := H.Y1; have hx2 := H.x2
  have hW0 : 0 ≤ Wt := by linarith [W.w1]
  have hv := H.v1; have ht := H.t1; have hhx := H.hx; have het := H.et1
  have hif : 0 ≤ (if x < A / 2 ∧ x < h then min (x ^ 2) ((min h A) ^ 2 / x) else 0) := by
    split_ifs
    · exact le_min (by positivity) (by positivity)
    · exact le_rfl
  have hdrop : bi ^ 2 * (X + Y) ≤ 200000 * x * Wt → bi ^ 2 * (ℓ * (X + Y)) ≤
      200000 * (x + if x < A / 2 ∧ x < h then min (x ^ 2) ((min h A) ^ 2 / x) else 0) * Wt := by
    intro h1
    have h2 : ℓ * (X + Y) ≤ 1 * (X + Y) := by gcongr
    have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg bi)
    have h4 := mul_nonneg hif hW0
    linarith
  have hb0 := W.b0
  rcases W.alt with ⟨-, -, a1, a2, -⟩ | ⟨u, a1, a2, a3, a4, a5, a6, a7, a8, -, Fs, Fb, f1, f2, f3, f4, f5⟩
  · apply hdrop
    calc bi ^ 2 * (X + Y) ≤ (4 * v) ^ 2 * (X + Y) := by gcongr
      _ = 48 * v * (v * (X + Y) / 3) := by ring
      _ ≤ 48 * v * Wt := by gcongr
      _ ≤ 48 * x * Wt := by gcongr; linarith
      _ ≤ _ := by linarith [mul_nonneg (by linarith : 0 ≤ x) hW0]
  · have hω : 1 / 2 ≤ L - t := by linarith
    have hL : 0 < L := by linarith
    have hdL : 1 - u = (L - t) / L := by rw [← a4]; field_simp
    have hLA : L ≤ A := by linarith [K.LA, H.hP]
    have hωη : L - t ≤ et := by linarith [H.et_eq, H.cA]
    have hvη : 2 * v ≤ et := by linarith [H.et_gt, H.del0]
    have e6 : u * v * X₂ ≤ 2 * Wt := by
      have : 0 ≤ 1 - u := by linarith
      have : 0 ≤ 2 * (1 - u) / 3 * X₂ := by positivity
      linarith
    have p1 : σ = 1 → 2 * (1 - u) * (h * R) ≤ 8 * Wt := fun hs => by
      have := a7 hs
      have hR := H.R0
      have : 0 ≤ u * v * R := by positivity
      linarith
    have p2 : σ = -1 → 2 * (1 - u) * b ^ 2 ≤ 40 * Wt := fun hs => by linarith [a8 hs]
    have go := fun k1 k2 => H.cost_one (d := 2 * (1 - u)) (by linarith) hℓ0 hℓ1 hℓx hb0 W.b3 hW0
      (by linarith [W.w1]) k1 k2 p1 p2 rfl
    rcases le_or_gt u (1 / 2) with hu | hu
    · have hd : 1 ≤ 2 * (1 - u) := by linarith
      have b5 : bi ≤ 5 * et := by linarith
      have b3 := W.b3
      apply go
      · calc bi ^ 2 ≤ (3 * x) ^ 2 := by gcongr
          _ ≤ 1 * (100 * x ^ 2) := by linarith [sq_nonneg x]
          _ ≤ 2 * (1 - u) * (100 * x ^ 2) := by gcongr
          _ = _ := by ring
      · have hxe : 0 ≤ x * et := by positivity
        calc bi ^ 2 = bi * bi := by ring
          _ ≤ 3 * x * (5 * et) := by gcongr
          _ ≤ 1 * (100 * (x * et)) := by linarith
          _ ≤ 2 * (1 - u) * (100 * (x * et)) := by gcongr
          _ = _ := by ring
    · rcases le_or_gt v (2 * (L - t)) with hv2 | hv2
      · have b10 : bi ≤ 10 * (L - t) := by linarith
        have hL2 : L ≤ 2 * t := by
          have : 1 / 2 * L ≤ u * L := by gcongr
          linarith
        have hωx : L - t ≤ 2 * (1 - u) * x := by
          have : L - t = (1 - u) * L := by rw [hdL]; field_simp
          have h3 : (1 - u) * L ≤ (1 - u) * (2 * x) := by
            have : 0 ≤ 1 - u := by linarith
            gcongr; linarith
          linarith
        have hω0 : 0 ≤ L - t := by linarith
        have b11 : bi ^ 2 ≤ 100 * ((L - t) * (L - t)) := by
          have := pow_le_pow_left₀ hb0 b10 2; linarith
        apply go
        · have : (L - t) * (L - t) ≤ 2 * (1 - u) * x * x := by gcongr; linarith
          linarith
        · have : (L - t) * (L - t) ≤ 2 * (1 - u) * x * et := by gcongr
          linarith
      · exact hdrop (H.cost_two hω hv2 hu.le hb0 a5 hW0 e6 W.wR f1 f2 f3 f4 f5)
end OutSite

end UniformGap
