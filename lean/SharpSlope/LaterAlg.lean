/-
"The Sharp Slope on Every Fixed-Difference Ray", Section 6, the later steps: the Taylor coefficients of `N` at `v₀`,
the scalars in the form without cancellation, and the conclusion from the tests.
-/
import SharpSlope.Defs
import SharpSlope.LaterReal

namespace SharpSlope.Later

open Polynomial

/-! ### The Taylor coefficients -/

/-- The Taylor expansion of `N`: here `C₀ p - G = R(v)`, `C₀ p'= R'(v)`. -/
theorem taylor_N (c : LaterScalars) (hF : c.F = c.L + c.x * c.J₀) (v : ℝ) {r r1 vm D0 D1 D2 I0 : ℝ}
    (hr : r = c.C₀ * (v * (c.Q * (v - c.n) - 2) - (1 - c.α) * c.g *
      (1 + c.n * c.Q / 2 * (1 + 2 * c.x * v - c.α * c.x * c.g))) - c.G)
    (hr1 : r1 = c.C₀ * (c.Q * (2 * v - c.n) - 2 - (1 - c.α) * c.g * c.n * c.x * c.Q))
    (hvm : vm = v - c.n * c.d)
    (hD0 : D0 = (1 + c.x * v) ^ 2 * c.J₀ + (1 - c.x * v) * vm * c.F + c.W * (1 + c.x * v) * v * vm)
    (hD1 : D1 = 2 * c.x * (1 + c.x * v) * c.J₀ + (1 - 2 * (c.x * v) + c.x * (c.n * c.d)) * c.F +
      c.W * (c.x * v * vm + (1 + c.x * v) * (v + vm)))
    (hD2 : D2 = c.W * (c.x * (v + vm) + 1 + c.x * v) - c.x * c.L)
    (hI0 : I0 = vm * c.F + (1 - c.x * v) * c.J₀) :
    taylor v c.N = C (r * D0 + 4 * v * c.F * c.J₀ + c.W * (v ^ 2 * (1 + c.x * v)) * I0) +
      C (r * D1 + r1 * D0 + 4 * c.F * c.J₀ + c.W * (v * (2 + 3 * (c.x * v)) * I0 + v ^ 2 * (1 + c.x * v) * c.L)) * X +
      C (r * D2 + r1 * D1 + c.C₀ * c.Q * D0 + c.W * ((1 + 3 * (c.x * v)) * I0 + v * (2 + 3 * (c.x * v)) * c.L)) *
        X ^ 2 +
      C (r * (c.W * c.x) + r1 * D2 + c.C₀ * c.Q * D1 + c.W * (c.x * I0 + (1 + 3 * (c.x * v)) * c.L)) * X ^ 3 +
      C (r1 * (c.W * c.x) + c.C₀ * c.Q * D2 + c.W * c.x * c.L) * X ^ 4 +
      C (c.C₀ * c.Q * (c.W * c.x)) * X ^ 5 := by
  have two : (2 : ℝ[X]) = C 2 := rfl
  have three : (3 : ℝ[X]) = C 3 := rfl
  have four : (4 : ℝ[X]) = C 4 := rfl
  have R' : taylor v c.R = C r + C r1 * X + C (c.C₀ * c.Q) * X ^ 2 := by
    rw [hr, hr1, LaterScalars.R, taylor_apply]
    have h2 : (C (c.n * c.Q / 2) : ℝ[X]) * 2 = C (c.n * c.Q) := by rw [two, ← C_mul]; congr 1; ring
    have h3 : (C (c.n * c.Q) : ℝ[X]) = C c.n * C c.Q := C_mul
    simp only [sub_comp, mul_comp, add_comp, X_comp, C_comp, one_comp, ofNat_comp, C_sub, C_mul, C_add, C_1, ← two]
    simp only [C_mul] at h2
    linear_combination (-(C c.C₀ * (1 - C c.α) * C c.g * C c.x * X)) * h2
  have D' : taylor v c.D = C D0 + C D1 * X + C D2 * X ^ 2 + C (c.W * c.x) * X ^ 3 := by
    rw [hD0, hD1, hD2, hvm, hF, LaterScalars.D, taylor_apply]
    simp only [sub_comp, mul_comp, add_comp, pow_comp, X_comp, C_comp, one_comp, hF, C_sub, C_mul, C_add, C_1, C_pow,
      ← two]
    ring
  have I' : taylor v c.I = C I0 + C c.L * X := by
    rw [hI0, hvm, hF, LaterScalars.I, taylor_apply]
    simp only [sub_comp, mul_comp, add_comp, X_comp, C_comp, one_comp, hF, C_sub, C_mul, C_add, C_1]
    ring
  simp only [LaterScalars.N, map_add, taylor_mul]
  rw [R', D', I']
  simp only [taylor_apply, mul_comp, pow_comp, X_comp, C_comp, one_comp, ofNat_comp, C_mul, C_add, C_pow, C_1,
    ← two, ← three, ← four]
  ring

theorem coef_poly (a0 a1 a2 a3 a4 a5 : ℝ) (j : ℕ) :
    (C a0 + C a1 * X + C a2 * X ^ 2 + C a3 * X ^ 3 + C a4 * X ^ 4 + C a5 * X ^ 5 : ℝ[X]).coeff j =
      if j = 0 then a0 else if j = 1 then a1 else if j = 2 then a2 else if j = 3 then a3 else
        if j = 4 then a4 else if j = 5 then a5 else 0 := by
  simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow, coeff_X]
  rcases j with _ | _ | _ | _ | _ | _ | j <;> simp

/-! ### The scalars -/

theorem L_eq {n w l : ℝ} (hn : 0 < n) (hn1 : n < 1) (hl0 : 0 ≤ l) (hl : l ^ 2 = (1 - n * w) / (1 - n)) :
    (l - 1) / n = (1 - w) * ((1 - n) * (l + 1))⁻¹ := by
  have h1 : (1 - n) ≠ 0 := by linarith
  have h2 : l + 1 ≠ 0 := by linarith
  rw [eq_div_iff h1] at hl
  field_simp
  linear_combination hl

theorem Q_eq {n w b e : ℝ} (hn : 0 < n) (hb : 0 < b) (he : 0 < e) (hbn : b ^ 4 = 1 - n) (hen : e ^ 4 = 1 - n * w) :
    ((1 - n) ^ (-(7 : ℝ) / 4) * (1 - n * w) ^ (-(3 : ℝ) / 4) - 1) / n =
      (w * ((e + 1 + e ^ 2) * ((e + 1) * (e ^ 2 + 1))⁻¹) +
        ((1 - n) * (b + 1 + b ^ 2) + (b + 1 + b ^ 2 + b ^ 3)) *
          ((b + 1) * (b ^ 2 + 1) * (b ^ 3 * (1 - n)))⁻¹) * (e ^ 3)⁻¹ := by
  have hb' : (1 - n) ^ (-(7 : ℝ) / 4) = (b ^ 7)⁻¹ := by
    rw [← hbn, ← Real.rpow_natCast b 4, ← Real.rpow_mul hb.le, ← Real.rpow_natCast b 7, ← Real.rpow_neg hb.le]
    norm_num
  have he' : (1 - n * w) ^ (-(3 : ℝ) / 4) = (e ^ 3)⁻¹ := by
    rw [← hen, ← Real.rpow_natCast e 4, ← Real.rpow_mul he.le, ← Real.rpow_natCast e 3, ← Real.rpow_neg he.le]
    norm_num
  have h1 : n * w = 1 - e ^ 4 := by linarith
  have h2 : n = 1 - b ^ 4 := by linarith
  have k1 : n * (w * ((e + 1 + e ^ 2) * ((e + 1) * (e ^ 2 + 1))⁻¹)) = 1 - e ^ 3 := by
    rw [← mul_assoc, h1]; field_simp; ring
  have k2 : n * (((1 - n) * (b + 1 + b ^ 2) + (b + 1 + b ^ 2 + b ^ 3)) *
          ((b + 1) * (b ^ 2 + 1) * (b ^ 3 * (1 - n)))⁻¹) = (b ^ 7)⁻¹ - 1 := by
    rw [← hbn, h2]; field_simp; ring
  rw [hb', he', div_eq_iff hn.ne', mul_comm _ n, ← mul_assoc, mul_add, k1, k2]
  field_simp
  ring

/-- the scalars, from the values of the program -/
@[simps] noncomputable def Vals.sc {fb : Bool} {n x z : ℝ} (V : Vals fb n x z) : LaterScalars where
  α := V.a
  d := V.d
  J₀ := V.J
  F := V.F
  C₀ := V.C
  K := V.K
  W := V.W
  G := V.G
  g := V.g
  Q := V.Q
  L := V.L
  n := n
  x := x
  v₀ := V.v
  Ai := x * V.A

/-- the values of the program are the scalars -/
theorem scalars {fb : Bool} {n x z : ℝ} (V : Vals fb n x z) (hn : 0 < n) (hn1 : n < 1) (hx : 0 < x)
    (hnw : n * (x ^ 2 * z ^ 4) < 1) : laterScalars n x z = V.sc := by
  have hw : V.w = x ^ 2 * z ^ 4 := by rw [V.q_w, V.q_x2, V.q_y2, V.q_y]; ring
  have hy2 : V.y2 = z ^ 4 := by rw [V.q_y2, V.q_y]; ring
  have ha : V.a = n * x := V.q_a
  have ha0 : 0 < n * x := mul_pos hn hx
  have hh : V.h = 1 + n * x := by rw [V.q_h, ha]; push_cast; ring
  have hsh : V.sh = √(1 + n * x) := by rw [V.q_sh, hh]
  have hs0 : 0 < √(1 + n * x) := Real.sqrt_pos.2 (by linarith)
  have hnw' : V.nw = n * (x ^ 2 * z ^ 4) := by rw [V.q_nw, hw]
  have hn1' : V.n1 = 1 - n := by rw [V.q_n1]; push_cast; ring
  have hd : V.d = (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x) := by
    rw [V.q_d, V.q_d0, V.q_ia2, V.q_a2, hnw', ha, add_comm (n * x)]; push_cast; ring
  have hdm : V.dm = (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 - n * x) := by
    rw [V.q_dm, V.q_dm0, hnw', ha]; push_cast; ring
  have p1 : 0 < 1 - n := by linarith
  have p2 : 0 < 1 - n * (x ^ 2 * z ^ 4) := by linarith
  have hb2 : V.b2 = √(1 - n) := by rw [V.q_b2, hn1']
  have hb20 : 0 < V.b2 := by rw [hb2]; exact Real.sqrt_pos.2 p1
  have hb0 : 0 < V.b := by rw [V.q_b]; exact Real.sqrt_pos.2 hb20
  have he2 : V.e2 = √(1 - n * (x ^ 2 * z ^ 4)) := by rw [V.q_e2, hnw']; norm_num
  have he20 : 0 < V.e2 := by rw [he2]; exact Real.sqrt_pos.2 p2
  have he0 : 0 < V.e := by rw [V.q_e]; exact Real.sqrt_pos.2 he20
  have hbb : V.b2 = V.b ^ 2 := by rw [V.q_b, Real.sq_sqrt hb20.le]
  have hee : V.e2 = V.e ^ 2 := by rw [V.q_e, Real.sq_sqrt he20.le]
  have hb4 : V.b ^ 4 = 1 - n := by
    rw [show V.b ^ 4 = (V.b ^ 2) ^ 2 by ring, ← hbb, hb2, Real.sq_sqrt p1.le]
  have he4 : V.e ^ 4 = 1 - n * (x ^ 2 * z ^ 4) := by
    rw [show V.e ^ 4 = (V.e ^ 2) ^ 2 by ring, ← hee, he2, Real.sq_sqrt p2.le]
  have hl : V.l = √((1 - n * (x ^ 2 * z ^ 4)) / (1 - n)) := by
    rw [V.q_l, V.q_ib2, he2, hb2, Real.sqrt_div p2.le, div_eq_mul_inv]
  have hL : V.L = (V.l - 1) / n := by
    rw [L_eq hn hn1 (by rw [hl]; exact Real.sqrt_nonneg _)
      (by rw [hl, Real.sq_sqrt (div_nonneg p2.le p1.le)]), V.q_L, V.q_w1, hn1', hw]
    push_cast; ring
  have hQ : V.Q = ((1 - n) ^ (-(7 : ℝ) / 4) * (1 - n * (x ^ 2 * z ^ 4)) ^ (-(3 : ℝ) / 4) - 1) / n := by
    rw [Q_eq hn hb0 he0 hb4 he4, V.q_Q, V.q_q1, V.q_e1, V.q_s3, V.q_b7, V.q_b3, V.q_b1, V.q_e3, V.q_e30, hn1', hw,
      hbb, hee]
    push_cast; ring
  have hl0 : V.l0 = V.l * (1 - n * x * V.d)⁻¹ := by rw [V.q_l0, V.q_ad, ha]; push_cast; ring
  have hJ : V.J = V.l * V.d / (1 - n * x * V.d) := by rw [V.q_J, hl0]; ring
  have hC : V.C = z / (3 / 20 * √(1 + n * x)) := by
    rw [V.q_C, V.q_ish, hsh]; push_cast; field_simp; norm_num
  have hG : V.G = V.l / ((1 - n * x * V.d) * √(1 + n * x)) *
      (1 / (1 + √(1 + n * x)) - (V.dm - V.d) / (1 - n * x * V.dm)) := by
    rw [V.q_G, hl0, V.q_ish, hsh, ha]
    push_cast
    rw [div_eq_mul_inv V.l, mul_inv, one_div, div_eq_mul_inv (V.dm - V.d), add_comm 1 (√(1 + n * x))]
    ring
  have hg : V.g = ((3 - (n * x) ^ 2 / 2) * z ^ 4 - 2 + n + x ^ 2 * z ^ 4 * (1 - n)) / (4 - (n * x) ^ 2) := by
    rw [V.q_g, V.q_aa, ha, hy2, hn1', hw]; push_cast; ring
  have hA : V.A = (z ^ 4 * (1 + n * x) + 2 - n - x ^ 2 * z ^ 4 * (1 - n)) / (2 + n * x) := by
    rw [V.q_A, V.q_ia2, V.q_a2, ha, hy2, hn1', hw, hh, add_comm (n * x)]; push_cast; ring
  have hv : V.v = 1 / 2 * (V.A + z ^ 2 * √(2 + n - (1 + n / 2) ^ 2 * (x ^ 2 * z ^ 4))) := by
    have : n - V.hn1 ^ 2 * V.w + ((2 : ℤ) : ℝ) = 2 + n - (1 + n / 2) ^ 2 * (x ^ 2 * z ^ 4) := by
      rw [V.q_hn1, V.q_hn, hw]; push_cast; ring
    rw [V.q_v, this, V.q_y]; push_cast; ring
  have hF : V.F = V.L + x * V.J := V.q_F
  have hK : V.K = V.Q * (1 + n * x) := by rw [V.q_K, hh]
  have hW : V.W = V.C * (V.Q * (1 + n * x)) := by rw [V.q_W, hK]
  unfold laterScalars Vals.sc
  simp only [LaterScalars.mk.injEq]
  rw [← hl, ← hL, ← hQ, ← hd, ← hdm, ← hJ, ← hC, ← hG, ← hg, ← hA, ← hv, ← hF, ← hK]
  simp [ha, V.q_W]

/-! ### The conclusion -/

/-- The assertion of `LaterStepsCheck` at one point. -/
def Concl (n x z : ℝ) : Prop :=
  let c := laterScalars n x z
  (∀ j, 1 ≤ j → j ≤ 5 → 0 ≤ c.coef j) ∧
    (0 < c.coef 0 ∨ (0 < c.δ₀.eval c.v₀ ∧ 0 < c.M.eval c.v₀ ∧
      0 < c.coef 0 + c.M.eval c.v₀ * (20 * c.Ai - 19 * c.x * c.v₀ - 1) / 100 ∧
      19 * c.x * c.M.eval c.v₀ / 100 < c.coef 1))

theorem concl_of_vals {fb : Bool} {n x z : ℝ} (V : Vals fb n x z) (hn : 0 < n) (hn1 : n < 1) (hx : 0 < x) (hz : 0 < z)
    (hw1 : x ^ 2 * z ^ 4 < 1) : Concl n x z := by
  have hnw : n * (x ^ 2 * z ^ 4) < 1 := by
    have : n * (x ^ 2 * z ^ 4) ≤ 1 * (x ^ 2 * z ^ 4) := by gcongr
    linarith
  have S := scalars V hn hn1 hx hnw
  unfold Concl
  simp only []
  rw [S]
  set c : LaterScalars := V.sc with hc
  have ha : V.a = n * x := V.q_a
  have ha0 : 0 < n * x := mul_pos hn hx
  have hh : V.h = 1 + n * x := by rw [V.q_h, ha]; push_cast; ring
  have hsh0 : 0 < V.sh := by rw [V.q_sh, hh]; exact Real.sqrt_pos.2 (by linarith)
  have hC0 : 0 < V.C := by
    rw [V.q_C, V.q_ish]; positivity
  have hQ0 := V.pos1
  have hG0 := V.pos2
  have hK : V.K = V.Q * (1 + n * x) := by rw [V.q_K, hh]
  have hKQ : V.Q ≤ V.K := by rw [hK]; nlinarith
  have hK0 : 0 < V.K := by linarith
  have hW : V.W = V.C * V.K := V.q_W
  have hL0 : 0 ≤ V.L := by
    have hl : 0 ≤ V.l := by
      rw [V.q_l, V.q_ib2, V.q_b2, V.q_e2]; positivity
    have : V.w = x ^ 2 * z ^ 4 := by rw [V.q_w, V.q_x2, V.q_y2, V.q_y]; ring
    rw [V.q_L, V.q_w1, V.q_n1, this]
    push_cast
    exact mul_nonneg (by linarith) (inv_nonneg.2 (mul_nonneg (by linarith) (by linarith)))
  have hV : V.V = x * V.v := V.q_V
  have hpg : V.pg = (1 - V.a) * V.g * (1 + n * V.Q / 2 * (1 + 2 * x * V.v - V.a * x * V.g)) := by
    rw [V.q_pg, V.q_ag, V.q_nQ, V.q_V2, hV]; push_cast; ring
  have hp : V.p = V.v * (V.Q * (V.v - n) - 2) - V.pg := by rw [V.q_p]; push_cast; ring
  have hr : V.r = V.C * V.p - V.G := V.q_r
  have hp' : V.p_ = V.Q * (2 * V.v - n) - 2 - (1 - V.a) * V.g * n * x * V.Q := by
    rw [V.q_p_, V.q_ag]; nth_rewrite 1 [ha]; push_cast; ring
  have hvm : V.vm = V.v - n * V.d := V.q_vm
  have hV1 : V.V1 = 1 + x * V.v := by rw [V.q_V1, hV]; push_cast; ring
  have hVm : V.Vm = 1 - x * V.v := by rw [V.q_Vm, hV]; push_cast; ring
  have hH : V.H = x * (V.v + V.vm) + 1 + x * V.v := by rw [V.q_H, V.q_vv, hV1]; ring
  have hD0 : V.D0 = (1 + x * V.v) ^ 2 * V.J + (1 - x * V.v) * V.vm * V.F + V.W * (1 + x * V.v) * V.v * V.vm := by
    rw [V.q_D0, V.q_WV, V.q_vF, V.q_vvm, hV1, hVm]; ring
  have hD1 : V.D1 = 2 * x * (1 + x * V.v) * V.J + (1 - 2 * (x * V.v) + x * (n * V.d)) * V.F +
      V.W * (x * V.v * V.vm + (1 + x * V.v) * (V.v + V.vm)) := by
    rw [V.q_D1, V.q_ad, V.q_V2, V.q_vvm, V.q_vv, hV1, hV, ha]; push_cast; ring
  have hD2 : V.D2 = V.W * (x * (V.v + V.vm) + 1 + x * V.v) - x * V.L := by rw [V.q_D2, hH]
  have hI0 : V.I0 = V.vm * V.F + (1 - x * V.v) * V.J := by rw [V.q_I0, V.q_vF, hVm]
  have hS1 : V.S1 = V.v * (2 + 3 * (x * V.v)) := by rw [V.q_S1, V.q_V3, hV]; push_cast; ring
  have hS2 : V.S2 = 1 + 3 * (x * V.v) := by rw [V.q_S2, V.q_V3, hV]; push_cast; ring
  have hS0 : V.S0 = V.v ^ 2 * (1 + x * V.v) := by rw [V.q_S0, hV1]
  have T := taylor_N c V.q_F V.v (r := V.r) (r1 := V.r1) (vm := V.vm) (D0 := V.D0) (D1 := V.D1) (D2 := V.D2)
    (I0 := V.I0) (by rw [hr, hp, hpg]; rfl) (by rw [V.q_r1, hp']; rfl) hvm hD0 hD1 hD2 hI0
  have cd : ∀ j, c.coef j = (taylor V.v V.sc.N).coeff j := fun _ => rfl
  have cf := fun j => (congrArg (fun p : ℝ[X] => p.coeff j) T).trans (coef_poly _ _ _ _ _ _ j)
  simp only [hc, Vals.sc_J₀, Vals.sc_F, Vals.sc_C₀, Vals.sc_W, Vals.sc_Q, Vals.sc_L, Vals.sc_x] at cf
  have hN0 : c.coef 0 = V.N0 := by
    rw [cd, cf, V.q_N0, V.q_FJ, hS0]; push_cast; ring
  have hN1 : c.coef 1 = V.N1 := by
    rw [cd, cf, V.q_N1, V.q_FJ, hS0, hS1]; push_cast; ring
  have hR : c.R.eval V.v = V.r := by
    rw [hr, hp, hpg]; simp [LaterScalars.R, hc, Vals.sc]
  have hδ : c.δ₀.eval V.v = V.C * (V.nQ * V.v * V.V1 + V.pg + ((2 : ℕ) : ℝ) * V.v) + V.G := by
    have : c.δ₀.eval V.v = V.W * V.v ^ 2 - V.r := by rw [← hR]; simp [LaterScalars.δ₀, hc, Vals.sc]
    rw [this, hr, hp, hW, hK, V.q_nQ, hV1]; push_cast; ring
  have hM : c.M.eval V.v = (V.C * (V.nQ * V.v * V.V1 + V.pg + ((2 : ℕ) : ℝ) * V.v) + V.G) *
      (V.W * V.vvm + V.I0) := by
    rw [← hδ, V.q_vvm, hI0, hvm]
    simp only [LaterScalars.M, LaterScalars.I, eval_mul, eval_add, eval_sub, eval_C, eval_X, eval_one, hc, Vals.sc]
    ring
  refine ⟨?_, ?_⟩
  · intro j h1 h5
    have hxL : 0 ≤ x * V.L := mul_nonneg hx.le hL0
    interval_cases j
    · rw [hN1]; exact V.pos3.le
    · have := mul_pos hC0 V.pos4
      have h2 := mul_nonneg hxL hG0.le
      rw [cd, cf]; norm_num
      rw [← hS1, ← hS2]
      refine le_trans (add_nonneg this.le h2) (le_of_eq ?_)
      rw [V.q_r1, hr, V.q_D2, hW]; ring
    · have := mul_pos hC0 V.pos5
      rw [cd, cf]; norm_num
      rw [← hS2]
      refine le_trans this.le (le_of_eq ?_)
      rw [V.q_r1, hW]; ring
    · have := mul_pos (mul_pos (mul_pos hC0 hC0) hK0) V.pos6
      have h2 := mul_nonneg (mul_nonneg hC0.le (sub_nonneg.2 hKQ)) hxL
      rw [cd, cf]; norm_num
      refine le_trans (add_nonneg this.le h2) (le_of_eq ?_)
      rw [V.q_r1, V.q_D2, hW]; ring
    · rw [cd, cf]; norm_num
      rw [hW]; positivity
  · change 0 < c.coef 0 ∨ (0 < c.δ₀.eval V.v ∧ 0 < c.M.eval V.v ∧
        0 < c.coef 0 + c.M.eval V.v * (20 * (x * V.A) - 19 * x * V.v - 1) / 100 ∧
        19 * x * c.M.eval V.v / 100 < c.coef 1)
    rw [hN0, hN1, hM, hδ]
    cases fb with
    | false => exact Or.inl (V.fin0 rfl)
    | true =>
      right
      obtain ⟨h1, h2, h3, h4⟩ := V.fin1 rfl
      refine ⟨h1, h2, lt_of_lt_of_eq h3 ?_, sub_pos.1 (lt_of_lt_of_eq h4 ?_)⟩
      · rw [hV]; push_cast; ring
      · push_cast; ring

end SharpSlope.Later
