/-
"A Uniform Volume Gap at Equal Weights", Section 8.2, the lower weight below the stopping point: the quadratic part, equation
(out-quad), the cubic correction, equation (out-cubic), and the reduction to a bound for the quadratic part.

Here `u = t/L`, `κ = 1/(2L)`, `d₀ = 2(1 - u)`; `W₂` is `2 W₀`, twice the weight of the quadratic `F₀`.
-/
import UniformGap.OuterStop

namespace UniformGap

/-- The cubic `F` of (out-F) inside its interval. -/
noncomputable def cubF (κ r : ℝ) : ℝ := (1 - κ * r / 2048) * (r * (1 - κ * r))

/-- The facts at a site below the stopping point. -/
structure OutBelow (L t κ u : ℝ) : Prop where
  tL : t ≤ L - 1 / 2
  κL : κ * L = 1 / 2
  hu : u = 2 * κ * t

namespace OutBelow
variable {L t κ u : ℝ} (B : OutBelow L t κ u)
include B
lemma L1 (ht : 1 / 2 ≤ t) : 1 ≤ L := by linarith [B.tL]
lemma κ0 (ht : 1 / 2 ≤ t) : 0 < κ := by
  have h1 := B.κL; have h2 := B.L1 ht
  by_contra h; push Not at h; nlinarith
lemma u0 (ht : 1 / 2 ≤ t) : 0 < u := by rw [B.hu]; have := B.κ0 ht; positivity
lemma uL : u * L = t := by have := B.κL; rw [B.hu]; linear_combination 2 * t * this
/-- `1 - u = 2κ(L - t)`. -/
lemma one_sub : 1 - u = 2 * κ * (L - t) := by have := B.κL; rw [B.hu]; linear_combination -2 * this
/-- `κ ≤ 1 - u`. -/
lemma κu (ht : 1 / 2 ≤ t) : κ ≤ 1 - u := by
  rw [B.one_sub]; nlinarith [B.κ0 ht, B.tL]
lemma u1 (_ht : 1 / 2 ≤ t) : u < 1 := by linarith [B.κu _ht, B.κ0 _ht]
end OutBelow

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g κ u W₂ : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (B : OutBelow L t κ u)
include H

lemma tv : 3 / 4 ≤ t * v := by
  nlinarith [mul_nonneg (sub_nonneg.2 H.t1) (sub_nonneg.2 H.v1), H.x2, H.hx]

/-- Equation (out-quad). -/
lemma quad (hu : u = 2 * κ * t) (h0 : W₂ = 2 * (1 - u) * D + (2 * t - κ * (4 * t ^ 2 + 1) + 2 * v) * X +
      (2 * v - (2 * t - κ * (4 * t ^ 2 + 1))) * Y) :
    W₂ = 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + σ * h * Y) +
      (2 * u * v - κ) * X + (2 * u * v + κ) * Y := by
  rw [h0, H.D_lin]
  have h2 : σ * w = σ * h + (t - v) := by rw [H.hw]; linear_combination (t - v) * H.σσ
  rw [h2, H.hx, hu]; ring

omit H in
/-- Equation (out-cubic). -/
lemma cubic (hu : u = 2 * κ * t) {Fp Fm : ℝ} (hp : Fp = cubF κ (2 * t + 1)) (hm : Fm = cubF κ (2 * t - 1))
    (h0 : W₂ = 2 * (1 - u) * D + (2 * t - κ * (4 * t ^ 2 + 1) + 2 * v) * X +
      (2 * v - (2 * t - κ * (4 * t ^ 2 + 1))) * Y) :
    (1 + (Fp - Fm) / 2) * D + ((Fp + Fm) / 2 + 2 * v) * X + (2 * v - (Fp + Fm) / 2) * Y =
      (1 - u / 2048) * W₂ + (u ^ 2 + κ ^ 2) / 2048 * D +
        ((2 * u * v - κ * (1 - 2 * u)) * X + (2 * u * v + κ * (1 - 2 * u)) * Y) / 2048 := by
  rw [hp, hm, h0, hu]; unfold cubF; ring

include B

lemma uv_κ : 3 * κ ≤ 2 * u * v := by
  have h1 := H.tv; have h2 := B.κ0 H.t1
  rw [B.hu]; nlinarith

/-- `u² + κ² ≤ 2 u²` and `u² + κ² ≤ u (1 + 1/(4 t²))`. -/
lemma uκ : u ^ 2 + κ ^ 2 ≤ 2 * u ^ 2 := by
  have h2 := B.κ0 H.t1; have h3 := H.t1
  have : κ ≤ u := by rw [B.hu]; nlinarith
  nlinarith

/-- The explicit `X` term of (out-cubic) covers the correction `X/z`. -/
lemma X_cover : (u ^ 2 + κ ^ 2) * (X / z) ≤ (2 * u * v - κ * (1 - 2 * u)) * X := by
  have h2 := B.κ0 H.t1; have h3 := H.t1; have h4 := H.X0; have h5 := H.tz; have h6 := H.uv_κ B
  have h7 := B.u0 H.t1; have h8 := B.κu H.t1; have h9 := B.hu; have hz := H.z32
  have e : (u ^ 2 + κ ^ 2) * (X / z) = (u ^ 2 + κ ^ 2) / z * X := by ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ h4
  rw [div_le_iff₀ (by linarith)]
  have h10 : (2 * u * v - κ * (1 - 2 * u)) * t ≤ (2 * u * v - κ * (1 - 2 * u)) * z :=
    mul_le_mul_of_nonneg_left h5 (by nlinarith)
  refine le_trans ?_ h10
  have h11 : 0 ≤ u * κ := by positivity
  -- `u² + κ² ≤ 2 u² ≤ ... `
  have h12 : 3 * κ * t ≤ 2 * u * v * t := mul_le_mul_of_nonneg_right h6 (by linarith)
  have h13 : u ^ 2 + κ ^ 2 = 2 * κ * t * u + κ ^ 2 := by rw [h9]; ring
  rw [h13]
  nlinarith [mul_nonneg h2.le (by linarith : 0 ≤ t - 1 / 2), mul_pos h2 (by linarith : 0 < t)]

/-- The reduction: the cubic keeps the quadratic part and a share of the margin. -/
lemma reduce {Wt : ℝ} (hW : 2 * Wt = (1 - u / 2048) * W₂ + (u ^ 2 + κ ^ 2) / 2048 * D +
        ((2 * u * v - κ * (1 - 2 * u)) * X + (2 * u * v + κ * (1 - 2 * u)) * Y) / 2048)
    (h0 : 0 ≤ W₂) : 2047 / 2048 * W₂ + (u ^ 2 + κ ^ 2) / 2048 * (M - 1 / 3 + b ^ 2 - fz ^ 2) ≤ 2 * Wt := by
  have h1 := H.D_ge; have h2 := H.X_cover B; have h3 := H.uv_κ B; have h4 := B.κ0 H.t1
  have h5 := B.u0 H.t1; have h6 := B.u1 H.t1; have h7 := H.Y1
  have h8 : 0 ≤ (2 * u * v + κ * (1 - 2 * u)) * Y := mul_nonneg (by nlinarith) (by linarith)
  have h9 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (u ^ 2 + κ ^ 2) / 2048)
  have h10 : 0 ≤ (1 - u) * W₂ := mul_nonneg (by linarith) h0
  rw [hW]
  linarith [(by ring : (u ^ 2 + κ ^ 2) / 2048 * (M - 1 / 3 + b ^ 2 - fz ^ 2 - X / z) =
    (u ^ 2 + κ ^ 2) / 2048 * (M - 1 / 3 + b ^ 2 - fz ^ 2) - (u ^ 2 + κ ^ 2) * (X / z) / 2048)]
end OutSite

end UniformGap
