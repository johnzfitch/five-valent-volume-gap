/-
"A Uniform Volume Gap at Equal Weights", Section 8.2, the lower weight below the stopping point for the negative sign
`σ = -1`, that is `Q < h - A`: the quadratic part, equation (out-minus).

The loss of the cubic correction is treated in `OuterNegLoss.lean`.
-/
import UniformGap.OuterQuad

namespace UniformGap
namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R T S L f g κ u W₂ m : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
variable (K : OutStop h Q σ P t T S L f g)
variable (B : OutBelow L t κ u)
include H K

omit H in
/-- `h - T ≥ Q` for `σ = -1`. -/
lemma _root_.UniformGap.OutStop.Q_le_hT (hs : σ = -1) : Q ≤ h - T := by
  have h1 := K.hQ; have h2 := K.hS hs; have h3 := K.TP; have h4 := K.PS
  rw [hs] at h1
  have : Q ^ 2 ≤ (h - T) ^ 2 := by rw [h1]; nlinarith
  exact (abs_le_of_sq_le_sq' this (by linarith)).2

/-- `b ≤ g(T) + 2(T - t + v)`, with `g(T) = f(T) = S - T`. -/
lemma b_le_gT (hs : σ = -1) (htT : t ≤ T) : b ≤ S - T + 2 * (T - t + v) := by
  have h1 := H.b_eq; have h2 := K.Q_le_hT hs; have h3 := K.hQ; have h4 := H.hw; have h5 := H.w2
  have hv := H.v1; have hQ := H.Q1
  rw [hs] at h1 h3 h4
  have e : (S - T + 2 * (T - t + v) - b) * (w * (h - T)) = (T - t + v) * (w * (h - T) - Q ^ 2) := by
    have h3' : Q ^ 2 = (h - T) * (h - S) := by rw [h3]; ring
    have h1' : b * w = w ^ 2 - Q ^ 2 := by linarith
    have : (S - T + 2 * (T - t + v) - b) * (w * (h - T)) =
      (S - T + 2 * (T - t + v)) * (w * (h - T)) - b * w * (h - T) := by ring
    rw [this, h1', h3', h4]; ring
  have h6 : 0 ≤ w * (h - T) - Q ^ 2 := by
    have : Q * Q ≤ w * (h - T) := mul_le_mul (by linarith) h2 (by linarith) (by linarith)
    linarith
  have h7 : 0 ≤ (T - t + v) * (w * (h - T) - Q ^ 2) := mul_nonneg (by linarith) h6
  by_contra h8; push Not at h8
  nlinarith [mul_pos (by linarith : 0 < w) (by linarith : 0 < h - T)]

/-- For `T ≤ P/100` the number `b` is much larger than `t`. -/
lemma b_big (hs : σ = -1) (hT : T ≤ P / 100) : 12 * t ≤ b := by
  have h1 := K.hQ; have h2 := K.hS hs; have h3 := K.TS; have h4 := H.hc; have h5 := H.h1
  have h6 := H.tP K; have h7 := H.et_le_b; have h8 := H.et_eq; have hv := H.v1; have hP := H.P1
  have hQh : Q ≤ h := by linarith [K.Q_le_hT hs, K.T0]
  rw [hs] at h1 h4
  have h9 : S / 2 ≤ c := by
    have e : c * (h + Q) = h * S + T * (h - S) := by rw [h4]; linear_combination -h1
    have : 0 ≤ T * (h - S) := mul_nonneg K.T0.le (by linarith)
    have hc : 0 ≤ c := by linarith
    nlinarith [mul_nonneg hc (sub_nonneg.2 hQh)]
  have h10 : 100 * P ≤ S := by
    have hT0 := K.T0
    by_contra h11; push Not at h11
    nlinarith [mul_le_mul_of_nonneg_left h11.le hT0.le]
  linarith

/-- The claim in the proof of (out-minus): the squares of the first coordinate pay for `2γ b`. -/
lemma gamma_claim (hs : σ = -1) (htT : t ≤ T) (hT : P / 100 < T) (htL : t ≤ L - 1 / 2)
    (hm : m * (L - t) = v) (hγ : 0 < t - L * m) :
    2 * (t - L * m) * b ≤ 2 * (A ^ 2 - x ^ 2) + 4 * (t * m) * del := by
  have h1 := H.b_le_gT K hs htT; obtain ⟨h2, h3⟩ := K.big hT
  have hv := H.v1; have ht := H.t1; have hTS := K.TS; have hPS := K.PS; have hTP := K.TP
  have hA : A = P + 1 / 2 := by linarith [H.hP]
  have hω : 1 / 2 ≤ L - t := by linarith
  have hm0 : 0 < m := by
    by_contra h; push Not at h; nlinarith
  have hm1 : m < 1 := by
    by_contra h; push Not at h; nlinarith
  have hGT : (S - T) * t ≤ P ^ 2 - T ^ 2 := by nlinarith
  obtain ⟨j, hj0, hj1, hj2⟩ : ∃ j : ℝ, 0 ≤ j ∧ T - L ≤ j ∧ t * (S - T) + 2 * t * j ≤ A ^ 2 - L ^ 2 := by
    rcases le_or_gt T L with h | h
    · refine ⟨0, le_rfl, by linarith, ?_⟩
      have : (P - T) * (P + T) ≤ (A - L) * (A + L) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
    · refine ⟨T - L, by linarith, le_rfl, ?_⟩
      have : (T - L) * (2 * t) ≤ (T - L) * (T + L) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have : P ^ 2 ≤ A ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  have h1m : 0 ≤ 1 - m := by linarith
  -- the left side
  have hγle : t - L * m ≤ t * (1 - m) := by nlinarith
  have hb : b ≤ (S - T) + 2 * j + 2 * ((L - t) + v) := by linarith
  have hb0 := H.b1
  have l1 : (t - L * m) * b ≤ t * (1 - m) * ((S - T) + 2 * j + 2 * ((L - t) + v)) :=
    mul_le_mul hγle hb (by linarith) (by positivity)
  have l2 : t * (1 - m) * ((S - T) + 2 * j) ≤ t * ((S - T) + 2 * j) := by
    have : 0 ≤ t * m * ((S - T) + 2 * j) := by
      have : 0 ≤ (S - T) + 2 * j := by linarith
      positivity
    linarith
  -- the right side
  have hδ : del = (A - L) + ((L - t) - v) := by rw [H.hdel, H.hx]; ring
  have r1 : A ^ 2 - x ^ 2 + 2 * (t * m) * del =
      (A ^ 2 - L ^ 2) + 2 * (t * m) * (A - L) + ((L - t) - v) * (2 * t + (L - t) + v + 2 * (t * m)) := by
    rw [hδ, H.hx]; ring
  have r2 : ((L - t) - v) * (2 * t + 2 * (t * m)) ≤ ((L - t) - v) * (2 * t + (L - t) + v + 2 * (t * m)) := by
    refine mul_le_mul_of_nonneg_left (by linarith) ?_
    nlinarith
  have r3 : ((L - t) - v) * (2 * t + 2 * (t * m)) = t * (1 - m) * (2 * ((L - t) + v)) := by
    rw [← hm]; ring
  have r4 : 0 ≤ 2 * (t * m) * (A - L) := mul_nonneg (by positivity) (by linarith [K.LA])
  linarith

include B

/-- Equation (out-minus). -/
lemma minus_quad (hs : σ = -1) (hm : m * (L - t) = v)
    (h0 : W₂ = 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + σ * h * Y) +
      (2 * u * v - κ) * X + (2 * u * v + κ) * Y) :
    2 * (1 - u) * (M / 2 + X₂ / 2 + b ^ 2 / 2 + 2 / 3 * (max 0 (t - L * m) / w * b ^ 2)) +
      4 / 3 * (u * v) * X₂ ≤ W₂ := by
  have h2 := H.uv_κ B; have h3 := B.κ0 H.t1; have h4 := B.u1 H.t1
  have h6 := H.X₂0; have hb1 := H.b1; have hY := H.Y1; have hw2 := H.w2; have hM := H.M8
  have hd0 := H.del0; have htL := B.tL; have hdb : del ≤ b := by linarith [H.et_gt, H.et_le_b, H.v1]
  have ht := H.t1; have hv := H.v1
  have hd : 0 ≤ 2 * (1 - u) := by linarith
  have hω : 1 / 2 ≤ L - t := by linarith
  have hm0 : 0 < m := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨γ, hγ⟩ : ∃ γ, γ = t - L * m := ⟨_, rfl⟩
  -- `w Y = 2 b w - b² + e₂`
  have eY : w * Y = 2 * b * w - b ^ 2 + e₂ := by
    have h1 := H.b_eq; have hq := H.hq
    rw [hs] at h1
    have : w * Y = b * w + q ^ 2 * w * b + e₂ := by rw [H.hY]; field_simp
    have e2 : q ^ 2 * w * b = (Q ^ 2 / w) * b := by rw [← hq]; field_simp
    have e3 : Q ^ 2 / w = w - b := by rw [div_eq_iff (by linarith)]; linarith
    rw [this, e2, e3]; ring
  have hhw : h = w + γ + t * m := by
    have := H.hw; rw [hs] at this; rw [hγ, this]; linear_combination hm
  have huv : 2 * u * v = 2 * (1 - u) * (t * m) := by rw [B.one_sub, B.hu, ← hm]; ring
  have e1 : 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + σ * h * Y) + 2 * u * v * Y =
      2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2) + b ^ 2 - e₂ - γ * Y) := by
    have h1 := H.b_eq
    rw [hs] at h1 ⊢
    rw [huv]
    have : 2 * (w ^ 2 - Q ^ 2) - w * Y = b ^ 2 - e₂ := by rw [eY]; linarith
    have e4 : 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) + -1 * h * Y) +
        2 * (1 - u) * (t * m) * Y = 2 * (1 - u) * (M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2) +
          (2 * (w ^ 2 - Q ^ 2) - w * Y) + (w + t * m - h) * Y) := by ring
    rw [e4, this, hhw]; ring
  have e5 : (2 * u * v - κ) * X = 2 * (1 - u) * (4 * (t * m) * del) - 4 * κ * del + (2 * u * v - κ) * X₂ := by
    rw [H.X_eq]; linear_combination 4 * del * huv
  have a4 : 4 / 3 * (u * v) * X₂ ≤ (2 * u * v - κ) * X₂ := mul_le_mul_of_nonneg_right (by linarith) h6
  have a5 : 4 * κ * del ≤ 2 * (1 - u) * (2 * del) := by
    linarith [mul_nonneg hd0 (sub_nonneg.2 (B.κu H.t1))]
  have a6 : 0 ≤ κ * Y := by positivity
  have hx2 : 0 ≤ A ^ 2 - x ^ 2 := by
    have := pow_le_pow_left₀ (by linarith [H.x2] : 0 ≤ x) H.xA 2
    linarith
  have he2 := H.e₂_neg hs; have he20 := H.e₂0
  have hsq : 2 * del ≤ b ^ 2 / 3 + 3 := by linarith [sq_nonneg (b - 3)]
  have hsq1 : 1 ≤ b ^ 2 := one_le_pow₀ hb1.le
  -- the core
  have key : M / 2 + X₂ / 2 + b ^ 2 / 2 + 2 / 3 * (max 0 (t - L * m) / w * b ^ 2) ≤
      M + X₂ / 2 + 2 * (A ^ 2 - x ^ 2) + b ^ 2 - e₂ - γ * Y + 4 * (t * m) * del - 2 * del := by
    have htm : 0 ≤ 4 * (t * m) * del := by positivity
    rw [← hγ]
    rcases le_or_gt γ 0 with h | h
    · rw [max_eq_left h]
      have : 0 ≤ -γ * Y := mul_nonneg (by linarith) (by linarith)
      rw [zero_div, zero_mul]
      linarith
    · rw [max_eq_right h.le]
      have hc : 2 * γ * b ≤ 2 * (A ^ 2 - x ^ 2) + 4 * (t * m) * del + b ^ 2 / 6 := by
        rcases le_or_gt T (P / 100) with h' | h'
        · have h7 := H.b_big K hs h'
          have h8 : γ ≤ t := by rw [hγ]; linarith [mul_nonneg K.L0 hm0.le]
          have : 12 * γ * b ≤ b * b := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          linarith
        · rcases le_or_gt t T with h9 | h9
          · have := H.gamma_claim K hs h9 h' htL hm (by rw [← hγ]; exact h)
            rw [← hγ] at this
            linarith [sq_nonneg b]
          · linarith [(K.big h').2]
      have eY' : γ * Y = 2 * γ * b - γ / w * b ^ 2 + γ / w * e₂ := by
        have : Y = 2 * b - b ^ 2 / w + e₂ / w := by field_simp; linarith
        rw [this]; ring
      have hγw : 0 ≤ γ / w := by positivity
      have : γ / w * e₂ ≤ γ / w * (1 / 3 * b ^ 2) := mul_le_mul_of_nonneg_left (by linarith) hγw
      rw [eY']
      linarith
  have key' := mul_le_mul_of_nonneg_left key hd
  rw [h0]
  linarith
end OutSite

end UniformGap
