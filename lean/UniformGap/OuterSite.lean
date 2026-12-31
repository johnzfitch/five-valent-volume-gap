/-
"A Uniform Volume Gap at Equal Weights", Section 8 (the outer range): the facts of one lower site, in the variables of the
paper, and the elementary bounds on its link profiles, equations (out-profile) and (out-links). Nothing here mentions the spins.

The names: `c = |Q - h|`, `del = δ`, `et = η`, `p = P/z`, `q = Q/w`, `fz = P²/z - z`, `b = σ(Q²/w - w)`, `Y` is the paper's
`Y_* = σ Y`, `R` is `R(w)` for `σ = 1` and `0` otherwise, and `c₁`, `σ e₂` are the corrections in the square identity (23) for the
two coordinates.
-/
import Mathlib.Tactic

namespace UniformGap

/-- The facts of a lower site in the outer range. -/
structure OutSite (A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R : ℝ) : Prop where
  hσ : σ = 1 ∨ σ = -1
  hc : c = σ * (Q - h)
  cA : A < c
  h1 : 1 ≤ h
  Q1 : 1 ≤ Q
  M8 : 8 ≤ M
  t1 : 1 / 2 ≤ t
  v1 : 1 / 2 ≤ v
  hx : x = t + v
  x2 : 2 ≤ x
  xA : x ≤ A
  hw : w = h + σ * (t - v)
  hxw : x + 1 ≤ w + h
  hz : z = x - 1 / 2
  hP : P = A - 1 / 2
  hp : p * z = P
  hq : q * w = Q
  w2 : 2 ≤ w
  hc₁ : c₁ * (z ^ 2 - 1) = p ^ 2 * (p ^ 2 - 1) * z ^ 2
  he₂ : e₂ * (w ^ 2 - 1) = σ * (q ^ 2 * (q ^ 2 - 1) * w ^ 2)
  hdel : del = A - x
  het : et = σ * (Q - w)
  hfz : fz = del * (1 + p)
  hb : b = et * (1 + q)
  hX : X = fz * (1 + p ^ 2) + c₁ / z
  hY : Y = b * (1 + q ^ 2) + e₂ / w
  hD : D = M - fz ^ 2 - c₁ + b ^ 2 + σ * e₂
  hX₂ : X₂ = X - 4 * del
  hR : σ = 1 ∧ R = et ^ 2 * (q ^ 2 + 2 * q + 3) / w ∨ σ = -1 ∧ R = 0

namespace OutSite

variable {A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R : ℝ}
variable (H : OutSite A h Q M σ t v x w z P c p q c₁ e₂ X Y D del et fz b X₂ R)
include H

lemma z32 : 3 / 2 ≤ z := by linarith [H.hz, H.x2]
lemma del0 : 0 ≤ del := by linarith [H.hdel, H.xA]
lemma del_eq : del = P - z := by linarith [H.hdel, H.hz, H.hP]
lemma σσ : σ * σ = 1 := by rcases H.hσ with h | h <;> rw [h] <;> norm_num
lemma et_eq : et = c - t + v := by
  have := H.σσ; rw [H.het, H.hw, H.hc]; linear_combination (v - t) * this
lemma et_gt : del + 2 * v < et := by linarith [H.et_eq, H.hdel, H.cA, H.hx]
lemma et1 : 1 < et := by linarith [H.et_gt, H.del0, H.v1]
lemma tz : t ≤ z := by linarith [H.hz, H.hx, H.v1]
lemma zP : z ≤ P := by linarith [H.hz, H.hP, H.xA]
lemma p1 : 1 ≤ p := by
  have h1 := H.hp; have h2 := H.z32; have := H.zP
  by_contra h; nlinarith
lemma pz : del = (p - 1) * z := by have := H.hp; have := H.del_eq; linarith
lemma q0 : 0 < q := by
  have h1 := H.hq; have h2 := H.w2; have := H.Q1
  by_contra h; nlinarith
lemma et_q : et = σ * ((q - 1) * w) := by have := H.hq; rw [H.het]; linear_combination -σ * this
lemma q_pos (hs : σ = 1) : 1 < q := by
  have h1 := H.et_q; have h2 := H.w2; have := H.et1; rw [hs] at h1
  by_contra h; nlinarith
lemma q_neg (hs : σ = -1) : q < 1 := by
  have h1 := H.et_q; have h2 := H.w2; have := H.et1; rw [hs] at h1
  by_contra h; nlinarith
lemma fz0 : 0 ≤ fz := by rw [H.hfz]; have := H.del0; have := H.p1; positivity
lemma fz_eq : fz * z = P ^ 2 - z ^ 2 := by rw [H.hfz, H.pz, ← H.hp]; ring
lemma b_eq : b * w = σ * (Q ^ 2 - w ^ 2) := by rw [H.hb, H.et_q, ← H.hq]; ring
lemma et_le_b : et ≤ b := by
  rw [H.hb]; have := H.et1; have := H.q0; nlinarith [mul_pos (by linarith : 0 < et) H.q0]
lemma b1 : 1 < b := H.et1.trans_le H.et_le_b
lemma c₁0 : 0 ≤ c₁ := by
  have h1 := H.hc₁; have h2 := H.z32; have h3 := H.p1
  have h4 : 0 ≤ p ^ 2 * (p ^ 2 - 1) * z ^ 2 := by
    have : 0 ≤ p ^ 2 - 1 := by nlinarith
    positivity
  have h5 : 0 < z ^ 2 - 1 := by nlinarith
  by_contra h; nlinarith
/-- The correction at `z` costs at most `X / z`. -/
lemma c₁_le : c₁ ≤ X / z := by
  have h1 := H.hc₁; have h2 := H.z32; have h3 := H.p1
  have hz : 0 < z := by linarith
  rw [le_div_iff₀ hz, H.hX, H.hfz, H.pz]
  have e : (p - 1) * z * (1 + p) * (1 + p ^ 2) + c₁ / z - c₁ * z =
      ((p ^ 4 - 1) * z ^ 2 - c₁ * (z ^ 2 - 1)) / z := by field_simp; ring
  have : 0 ≤ ((p ^ 4 - 1) * z ^ 2 - c₁ * (z ^ 2 - 1)) / z := by
    rw [h1]
    have h4 : (p ^ 4 - 1) * z ^ 2 - p ^ 2 * (p ^ 2 - 1) * z ^ 2 = (p ^ 2 - 1) * z ^ 2 := by ring
    rw [h4]
    have : 0 ≤ p ^ 2 - 1 := by nlinarith
    positivity
  linarith
lemma e₂0 : 0 ≤ e₂ := by
  have h1 := H.he₂; have h2 := H.w2
  have h5 : 0 < w ^ 2 - 1 := by nlinarith
  have h4 : 0 ≤ σ * (q ^ 2 * (q ^ 2 - 1) * w ^ 2) := by
    rcases H.hσ with hs | hs
    · have := H.q_pos hs
      have : 0 ≤ q ^ 2 - 1 := by nlinarith
      rw [hs]; positivity
    · have := H.q_neg hs; have := H.q0
      have : 0 ≤ 1 - q ^ 2 := by nlinarith
      rw [hs]
      have e : -1 * (q ^ 2 * (q ^ 2 - 1) * w ^ 2) = q ^ 2 * (1 - q ^ 2) * w ^ 2 := by ring
      rw [e]; positivity
  by_contra h; nlinarith
lemma e₂_neg (hs : σ = -1) : e₂ ≤ 1 / 3 := by
  have h1 := H.he₂; have h2 := H.w2
  rw [hs] at h1
  by_contra h3
  push Not at h3
  have h4 : 0 ≤ w ^ 2 - 4 := by nlinarith
  have h5 : 0 ≤ (q ^ 2 - 1 / 2) ^ 2 * w ^ 2 := by positivity
  nlinarith
lemma σe₂ : -(1 / 3) ≤ σ * e₂ := by
  rcases H.hσ with hs | hs
  · rw [hs]; linarith [H.e₂0]
  · rw [hs]; linarith [H.e₂_neg hs]
/-- Equation (out-profile). -/
lemma D_ge : M - 1 / 3 + b ^ 2 - fz ^ 2 - X / z ≤ D := by
  rw [H.hD]; linarith [H.c₁_le, H.σe₂]
/-- The second form of (24). -/
lemma D_lin : D = M + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) - x * X + σ * w * Y + X₂ / 2 := by
  have h1 := H.z32; have h2 := H.w2
  have hz : z ≠ 0 := by positivity
  have hw : w ≠ 0 := by positivity
  have h3 : z * X = fz * z * (1 + p ^ 2) + c₁ := by rw [H.hX]; field_simp
  have h4 : σ * w * Y = σ * (b * w * (1 + q ^ 2)) + σ * e₂ := by rw [H.hY]; field_simp
  have h6 : x * X = z * X + X / 2 := by linear_combination -X * H.hz
  have h7 : b ^ 2 = (q ^ 2 - 1) ^ 2 * w ^ 2 := by
    rw [H.hb, H.et_q]; linear_combination ((q - 1) * w * (1 + q)) ^ 2 * H.σσ
  have h8 : fz ^ 2 = (p ^ 2 - 1) ^ 2 * z ^ 2 := by rw [H.hfz, H.pz]; ring
  have hA : A = P + 1 / 2 := by linarith [H.hP]
  have hx : x = z + 1 / 2 := by linarith [H.hz]
  rw [H.hX₂, H.hD, h4, h6, h3, H.fz_eq, H.b_eq, h7, h8, H.del_eq, ← H.hq, ← H.hp, hA, hx, ← H.hp]
  linear_combination -((q * w) ^ 2 - w ^ 2) * (1 + q ^ 2) * H.σσ
lemma X₂_ge : del ^ 2 * (p ^ 2 + 2 * p + 3) / z ≤ X₂ := by
  have h1 := H.p1; have h2 := H.c₁0; have h3 := H.z32
  have h5 : 0 ≤ c₁ / z := by positivity
  have hz : z ≠ 0 := by positivity
  have e : fz * (1 + p ^ 2) - 4 * del = del ^ 2 * (p ^ 2 + 2 * p + 3) / z := by
    rw [H.hfz, H.pz]; field_simp; ring
  rw [H.hX₂, H.hX]; linarith
lemma X₂0 : 0 ≤ X₂ := by
  refine le_trans ?_ H.X₂_ge
  have h1 := H.p1; have h3 := H.z32; positivity
/-- `3δ² ≤ z X₂`. -/
lemma X₂_del : 3 * del ^ 2 ≤ X₂ * z := by
  have h1 := H.X₂_ge; have h3 := H.z32; have := H.p1
  rw [div_le_iff₀ (by linarith)] at h1
  nlinarith [mul_nonneg (sq_nonneg del) (by positivity : 0 ≤ p ^ 2 + 2 * p)]
lemma X_eq : X = 4 * del + X₂ := by linarith [H.hX₂]
lemma X0 : 0 ≤ X := by linarith [H.X_eq, H.X₂0, H.del0]
lemma X_ge_fz : fz * (1 + p ^ 2) ≤ X := by
  have h2 := H.c₁0; have h3 := H.z32
  have h5 : 0 ≤ c₁ / z := by positivity
  linarith [H.hX]
lemma two_fz : 2 * fz ≤ X := by nlinarith [H.X_ge_fz, H.fz0, H.p1, mul_nonneg H.fz0 (by nlinarith [H.p1] : 0 ≤ p ^ 2 - 1)]
lemma fz_sq : fz ^ 2 ≤ del * X := by
  have h := mul_le_mul_of_nonneg_left H.X_ge_fz H.del0
  refine le_trans ?_ h
  have h1 := H.p1; have h2 := H.fz0
  have : fz ^ 2 = del * (fz * (1 + p)) := by rw [H.hfz]; ring
  rw [this]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ h2) H.del0
  nlinarith
lemma R0 : 0 ≤ R := by
  have := H.q0; have := H.w2
  rcases H.hR with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]
  positivity
lemma Y_ge : 4 * et + R ≤ Y ∨ σ = -1 := by
  rcases H.hR with ⟨hs, h⟩ | ⟨hs, h⟩
  · left
    have h2 := H.w2; have h3 := H.e₂0
    have h5 : 0 ≤ e₂ / w := by positivity
    have e : b * (1 + q ^ 2) = 4 * et + et ^ 2 * (q ^ 2 + 2 * q + 3) / w := by
      rw [H.hb, H.et_q, hs]; field_simp; ring
    rw [H.hY, e, h]; linarith
  · right; exact hs
lemma Y_b : b ≤ Y := by
  have h2 := H.w2; have h3 := H.e₂0; have := H.b1
  have h5 : 0 ≤ e₂ / w := by positivity
  rw [H.hY]; nlinarith [mul_nonneg (by linarith : 0 ≤ b) (sq_nonneg q)]
lemma Y1 : 1 < Y := H.b1.trans_le H.Y_b
lemma R_le_Y : R ≤ Y := by
  rcases H.Y_ge with h | h
  · linarith [H.et1]
  · rcases H.hR with h' | h'
    · linarith [h'.1]
    · linarith [h'.2, H.Y1]
/-- `Y_* ≤ 6η + 2R(w)`. -/
lemma Y_le : Y ≤ 6 * et + 2 * R := by
  have h2 := H.w2; have h3 := H.e₂0; have h4 := H.q0; have h5 := H.et1
  have h6 := H.he₂
  have hw1 : 0 < w ^ 2 - 1 := by nlinarith
  have hw0 : w ≠ 0 := by positivity
  rcases H.hR with ⟨hs, h⟩ | ⟨hs, h⟩
  · have hq := H.q_pos hs
    rw [hs, one_mul] at h6
    have h7 : e₂ ≤ 4 / 3 * (q ^ 2 * (q ^ 2 - 1)) := by
      have h8 : 0 ≤ q ^ 2 * (q ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
      by_contra h9; push Not at h9
      nlinarith [mul_nonneg h8 (by nlinarith : 0 ≤ w ^ 2 - 4)]
    have e1 : b * (1 + q ^ 2) = 4 * et + et ^ 2 * (q ^ 2 + 2 * q + 3) / w := by
      rw [H.hb, H.et_q, hs]; field_simp; ring
    have e3 : et ^ 2 * (q ^ 2 + 2 * q + 3) / w = (q - 1) ^ 2 * w * (q ^ 2 + 2 * q + 3) := by
      rw [H.et_q, hs]; field_simp
    have h9 : e₂ / w ≤ 1 / 3 * (q ^ 2 * (q ^ 2 - 1) * w) := by
      rw [div_le_iff₀ (by linarith)]
      have h8 : 0 ≤ q ^ 2 * (q ^ 2 - 1) := mul_nonneg (sq_nonneg _) (by nlinarith)
      nlinarith [mul_nonneg h8 (by nlinarith : 0 ≤ w ^ 2 - 4)]
    rw [H.hY, h, e1, e3, H.et_q, hs]
    have h10 : 0 ≤ w * (q - 1) := mul_nonneg (by linarith) (by linarith)
    have h11 : 0 ≤ 2 + (q - 1) * (q ^ 2 + 2 * q + 3) - 1 / 3 * (q ^ 2 * (q + 1)) := by
      nlinarith [mul_pos (sub_pos.2 hq) (sub_pos.2 hq), mul_pos (mul_pos (sub_pos.2 hq) (sub_pos.2 hq)) (sub_pos.2 hq)]
    nlinarith [mul_nonneg h10 h11]
  · have hq := H.q_neg hs
    have h7 := H.e₂_neg hs
    have h9 : e₂ / w ≤ 1 := by rw [div_le_iff₀ (by linarith)]; linarith
    rw [H.hY, h, H.hb]
    have h10 : (1 + q) * (1 + q ^ 2) ≤ 4 := by nlinarith [mul_pos h4 h4]
    nlinarith [mul_le_mul_of_nonneg_left h10 (by linarith : 0 ≤ et)]
/-- `b ≤ 2η` for `σ = -1`. -/
lemma b_le (hs : σ = -1) : b ≤ 2 * et := by
  rw [H.hb]; have := H.q_neg hs; have := H.et1; nlinarith

lemma v_lt_h (hs : σ = 1) : v ≤ h - 1 / 2 := by
  have h1 := H.hxw; rw [H.hw, H.hx, hs] at h1; linarith
lemma t_lt_h (hs : σ = -1) : t ≤ h - 1 / 2 := by
  have h1 := H.hxw; rw [H.hw, H.hx, hs] at h1; linarith
lemma v_lt_h' : v < h := by
  rcases H.hσ with hs | hs
  · linarith [H.v_lt_h hs]
  · have h1 := H.cA; have h2 := H.hc; rw [hs] at h2
    linarith [H.xA, H.hx, H.t1, H.Q1]
/-- `R(w) ≥ b²/w` for `σ = 1`. -/
lemma R_ge_b (hs : σ = 1) : b ^ 2 ≤ R * w := by
  have h2 := H.w2; have h4 := H.q0
  rcases H.hR with ⟨-, h⟩ | ⟨h, -⟩
  · have e : R * w = et ^ 2 * (q ^ 2 + 2 * q + 3) := by rw [h]; field_simp
    rw [e, H.hb]; nlinarith [sq_nonneg et]
  · rw [hs] at h; norm_num at h
end OutSite

end UniformGap
