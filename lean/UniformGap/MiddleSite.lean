/-
"A Uniform Volume Gap at Equal Weights", Section 7 (the middle range): the facts of one lower site, in the variables of the
paper, and their first consequences. The structure `MidSite` is a list of equations and inequalities between real numbers;
`MiddleFacts.lean` proves that every lower site of a pairing satisfies it.

The names: `del = δ`, `et = η`, `a = a_*`, `ds = d_*`, `Cy = C_y`, `E = 𝓔`, `p = P/z`, `q = Q/w`, and `c₁`, `c₂` are the
corrections in the square identity (23) for the two coordinates (at `w = 1` the number `c₂` is `Y`).
-/
import Mathlib.Tactic

namespace UniformGap

/-- The facts of a lower site in the middle range. -/
structure MidSite (A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ) : Prop where
  hσ : σ = 1 ∨ σ = -1
  hc : c = σ * (Q - h)
  c0 : 0 ≤ c
  cA : c ≤ A
  h1 : 1 ≤ h
  Q1 : 1 ≤ Q
  x2 : 2 ≤ x
  xA : x ≤ A
  r1 : 1 ≤ r
  s1 : 1 ≤ s
  hxw : x + 1 ≤ w + h
  M8 : 8 ≤ M
  he : e = A - c
  hR : R = A + c
  hdel : del = A - x
  het : et = σ * (Q - w)
  hr : r = x + σ * (w - h)
  hs : s = x - σ * (w - h)
  ha : a * R ^ 2 = 2 * c
  hds : ds = 2 * (1 - a * r)
  hCy : Cy = h * ds + σ * a * r * s
  hz : z = x - 1 / 2
  hP : P = A - 1 / 2
  hp : p * z = P
  hq : q * w = Q
  hc₁ : c₁ * (z ^ 2 - 1) = p ^ 2 * (p ^ 2 - 1) * z ^ 2
  hc₂ : 2 ≤ w ∧ c₂ * (w ^ 2 - 1) = q ^ 2 * (q ^ 2 - 1) * w ^ 2 ∨ w = 1 ∧ Q = 1 ∧ 0 ≤ c₂
  hX : X = del * ((1 + p) * (1 + p ^ 2)) + c₁ / z
  hY : Y = (Q - w) * ((1 + q) * (1 + q ^ 2)) + c₂ / w
  hD : D = M - del ^ 2 * (1 + p) ^ 2 - c₁ + et ^ 2 * (1 + q) ^ 2 + c₂
  hX₂ : X₂ = X - 4 * del
  hY₂ : Y₂ = Y - 4 * (Q - w)
  hV : V = (Q - w) ^ 2 * (1 + q ^ 2) / w
  hE : E = ds * M + e * (del + et ^ 2 / A) + ds * X₂ + Cy * (max Y₂ 0 + V)
  hT : T = e + s + del

namespace MidSite

variable {A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂ : ℝ}
variable (H : MidSite A h Q x w σ c M X Y D e R del et r s a ds Cy X₂ Y₂ V E T z P p q c₁ c₂)
include H

lemma A2 : 2 ≤ A := H.x2.trans H.xA
lemma w1 : 1 ≤ w := by rcases H.hc₂ with h | h <;> linarith [h.1]
lemma σσ : σ * σ = 1 := by rcases H.hσ with h | h <;> rw [h] <;> norm_num
lemma del0 : 0 ≤ del := by linarith [H.hdel, H.xA]
lemma e0 : 0 ≤ e := by linarith [H.he, H.cA]
lemma eA : e ≤ A := by linarith [H.he, H.c0]
lemma RA : A ≤ R := by linarith [H.hR, H.c0]
lemma R2A : R ≤ 2 * A := by linarith [H.hR, H.cA]
lemma Rr : R - r = del + et := by
  have := H.σσ; rw [H.hR, H.hr, H.hdel, H.het, H.hc]; ring
lemma s_eq : s = e + et - del := by rw [H.hs, H.he, H.hdel, H.het, H.hc]; ring
lemma T_eq : T = 2 * e + et := by rw [H.hT, H.s_eq]; ring
lemma rs : r + s = 2 * x := by rw [H.hr, H.hs]; ring
lemma Ar : 2 * A - r = 2 * del + s := by linarith [H.rs, H.hdel]
lemma a0 : 0 ≤ a := by
  have h1 := H.ha; have := H.RA; have := H.A2
  have h2 : 0 < R ^ 2 := pow_pos (by linarith) 2
  by_contra h3; nlinarith [H.c0]
/-- `a_* ≤ 1/(2A)`: from `4Ac ≤ (A + c)²`. -/
lemma aA : a * (2 * A) ≤ 1 := by
  have h1 := H.ha; have := H.RA; have := H.A2
  have h2 : 0 < R ^ 2 := pow_pos (by linarith) 2
  have h3 : 4 * A * c ≤ R ^ 2 := by rw [H.hR]; nlinarith [sq_nonneg (A - c)]
  by_contra h4
  have h5 : R ^ 2 * 1 < R ^ 2 * (a * (2 * A)) := by gcongr; exact not_le.mp h4
  nlinarith
/-- `1 - a_* R = e/R`. -/
lemma aR : (1 - a * R) * R = e := by
  have := H.ha; have := H.hR; have := H.he; nlinarith
/-- `g = 1 - 2 A a_* = e²/R²`. -/
lemma g_eq : (1 - 2 * A * a) * R ^ 2 = e ^ 2 := by
  have h1 := H.ha
  have : (1 - 2 * A * a) * R ^ 2 = R ^ 2 - 2 * A * (a * R ^ 2) := by ring
  rw [this, h1, H.hR, H.he]; ring
lemma g0 : 0 ≤ 1 - 2 * A * a := by linarith [H.aA]
lemma g_ge : e ^ 2 ≤ (1 - 2 * A * a) * (4 * A ^ 2) := by
  rw [← H.g_eq]
  have := H.RA; have := H.R2A; have := H.A2
  have h : R ^ 2 ≤ 4 * A ^ 2 := by nlinarith
  exact mul_le_mul_of_nonneg_left h H.g0
lemma ds_eq : ds = 2 * (1 - 2 * A * a) + 2 * a * (2 * del + s) := by
  rw [H.hds, ← H.Ar]; ring
/-- `d_* ≥ (2δ + s)/A`. -/
lemma ds_ge : 2 * del + s ≤ ds * A := by
  have h1 := H.ds_eq; have h2 := H.g0; have h3 := H.Ar; have h4 := H.r1; have := H.del0; have := H.s1
  have h5 := H.A2
  have h6 : ds * A - (2 * del + s) = (1 - 2 * A * a) * (2 * A - (2 * del + s)) := by rw [h1]; ring
  have h7 : 0 ≤ (1 - 2 * A * a) * (2 * A - (2 * del + s)) := mul_nonneg h2 (by linarith)
  linarith
lemma ds0 : 0 < ds := by
  have := H.ds_ge; have := H.del0; have := H.s1; have := H.A2
  by_contra h; nlinarith
lemma ds2 : ds ≤ 2 := by have := H.hds; nlinarith [H.a0, H.r1, mul_nonneg H.a0 (by linarith [H.r1] : 0 ≤ r)]
/-- Equation (31): in the minus orientation `C_y = 2hg + 4h a_* δ + a_* s (2w - s)`. -/
lemma Cy_neg (h' : σ = -1) :
    Cy = 2 * h * (1 - 2 * A * a) + 4 * h * a * del + a * s * (2 * w - s) := by
  have h1 := H.hr; have h2 := H.hs
  rw [H.hCy, H.ds_eq]; rw [h'] at h1 h2 ⊢; rw [h1, h2]; ring
lemma w_s (h' : σ = -1) : s ≤ 2 * w - 1 := by
  have h2 := H.hs; rw [h'] at h2; linarith [H.hxw]
/-- `C_y ≥ 2hg + 4h a_* δ` in both orientations. -/
lemma Cy_ge : 2 * h * (1 - 2 * A * a) + 4 * h * a * del ≤ Cy := by
  have h0 := H.a0; have := H.s1; have := H.h1; have := H.r1
  rcases H.hσ with h' | h'
  · rw [H.hCy, H.ds_eq, h']
    nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ r)) (by linarith : 0 ≤ s),
      mul_nonneg (mul_nonneg (by linarith : 0 ≤ h) h0) (by linarith : 0 ≤ s)]
  · rw [H.Cy_neg h']
    have := H.w_s h'
    nlinarith [mul_nonneg (mul_nonneg h0 (by linarith : 0 ≤ s)) (by linarith : 0 ≤ 2 * w - s)]
/-- `C_y ≥ 2hδ/A`. -/
lemma Cy_del : 2 * h * del ≤ Cy * A := by
  have h1 := H.Cy_ge; have h2 := H.g0; have h3 := H.A2; have h4 := H.del0; have h5 := H.h1
  have h6 : del ≤ A := by linarith [H.hdel, H.x2]
  have h7 : (2 * h * (1 - 2 * A * a) + 4 * h * a * del) * A - 2 * h * del
      = 2 * h * ((1 - 2 * A * a) * (A - del)) := by ring
  have h8 : 0 ≤ 2 * h * ((1 - 2 * A * a) * (A - del)) := by
    have := mul_nonneg h2 (by linarith : 0 ≤ A - del); positivity
  nlinarith
lemma Cy_e : 2 * h * e ^ 2 ≤ Cy * (4 * A ^ 2) := by
  have h1 := H.Cy_ge; have h2 := H.g_ge; have h3 := H.A2; have h4 := H.del0; have h5 := H.h1
  have h6 : 0 ≤ 4 * h * a * del := by have := H.a0; positivity
  calc 2 * h * e ^ 2 ≤ 2 * h * ((1 - 2 * A * a) * (4 * A ^ 2)) := by gcongr
    _ ≤ Cy * (4 * A ^ 2) := by nlinarith [sq_nonneg A]
lemma Cy_pos (h' : σ = 1) : h * ds + a * r * s ≤ Cy := by rw [H.hCy, h']; linarith
lemma Cy0 : 0 ≤ Cy := by
  have := H.Cy_del; have := H.A2; have := H.del0; have := H.h1
  have : 0 ≤ 2 * h * del := by positivity
  by_contra h; nlinarith

lemma z32 : 3 / 2 ≤ z := by linarith [H.hz, H.x2]
lemma p1 : 1 ≤ p := by
  have h1 := H.hp; have h2 := H.z32; have : z ≤ P := by linarith [H.hz, H.hP, H.xA]
  by_contra h; nlinarith
lemma pz : (p - 1) * z = del := by have := H.hp; have := H.hz; have := H.hP; have := H.hdel; nlinarith
lemma q0 : 0 < q := by
  have h1 := H.hq; have h2 := H.w1; have := H.Q1
  by_contra h; nlinarith
lemma qw : (q - 1) * w = Q - w := by have := H.hq; nlinarith
lemma c₁0 : 0 ≤ c₁ := by
  have h1 := H.hc₁; have h2 := H.z32; have h3 := H.p1
  have h4 : 0 ≤ p ^ 2 * (p ^ 2 - 1) * z ^ 2 := by
    have : 0 ≤ p ^ 2 - 1 := by nlinarith
    positivity
  have h5 : 0 < z ^ 2 - 1 := by nlinarith
  by_contra h; nlinarith
/-- `c₂ ≥ -1/3`. -/
lemma c₂_ge : -(1 / 3) ≤ c₂ := by
  rcases H.hc₂ with ⟨h2, h⟩ | h
  · by_contra h3
    push Not at h3
    have h4 : 0 ≤ w ^ 2 - 4 := by nlinarith
    have h5 : 0 ≤ (q ^ 2 - 1 / 2) ^ 2 * w ^ 2 := by positivity
    nlinarith
  · linarith [h.2.2]
lemma X₂_ge : 0 ≤ X₂ := by
  have h1 := H.p1; have h2 := H.c₁0; have h3 := H.z32; have h4 := H.del0
  have h5 : 0 ≤ c₁ / z := by positivity
  have h6 : 0 ≤ (1 + p) * (1 + p ^ 2) - 4 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h1)]
  rw [H.hX₂, H.hX]; nlinarith [mul_nonneg h4 h6]
lemma X_ge : 4 * del ≤ X := by linarith [H.X₂_ge, H.hX₂]
lemma V0 : 0 ≤ V := by rw [H.hV]; have := H.w1; positivity
lemma V_et : et ^ 2 ≤ V * w := by
  have h1 := H.w1
  have h2 : V * w = (Q - w) ^ 2 * (1 + q ^ 2) := by rw [H.hV]; field_simp
  have h3 : et ^ 2 = (Q - w) ^ 2 := by rw [H.het, mul_pow, sq σ, H.σσ, one_mul]
  rw [h2, h3]; nlinarith [mul_nonneg (sq_nonneg (Q - w)) (sq_nonneg q)]
/-- The second form of (24), with `X₂`. -/
lemma D_lin : D = M + 2 * (A ^ 2 - x ^ 2 + w ^ 2 - Q ^ 2) - x * X + w * Y + X₂ / 2 := by
  have h1 := H.z32; have h2 := H.w1
  have hz : z ≠ 0 := by positivity
  have hw : w ≠ 0 := by positivity
  have h3 : z * X = del * z * ((1 + p) * (1 + p ^ 2)) + c₁ := by rw [H.hX]; field_simp
  have h4 : w * Y = (Q - w) * w * ((1 + q) * (1 + q ^ 2)) + c₂ := by rw [H.hY]; field_simp
  have h5 : et ^ 2 = (Q - w) ^ 2 := by rw [H.het, mul_pow, sq σ, H.σσ, one_mul]
  have hA : A = p * z + 1 / 2 := by linarith [H.hp, H.hP]
  have hx : x = z + 1 / 2 := by linarith [H.hz]
  rw [H.hX₂, H.hD, h5, h4, ← H.hq]
  have h6 : x * X = z * X + X / 2 := by rw [hx]; ring
  rw [h6, h3, H.hdel, hA, hx]; ring
/-- The four parts of `𝓔` are nonnegative. -/
lemma E_parts : 0 ≤ ds * M ∧ 0 ≤ e * del ∧ 0 ≤ e * et ^ 2 / A ∧ 0 ≤ ds * X₂ ∧ 0 ≤ Cy * max Y₂ 0 ∧ 0 ≤ Cy * V ∧
    E = ds * M + e * del + e * et ^ 2 / A + ds * X₂ + Cy * max Y₂ 0 + Cy * V := by
  have h1 := H.ds0; have h2 := H.M8; have h3 := H.e0; have h4 := H.del0; have h5 := H.A2; have h6 := H.X₂_ge
  have h7 := H.Cy0; have h8 := H.V0
  refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity, by positivity, ?_⟩
  rw [H.hE]; ring

end MidSite

end UniformGap
