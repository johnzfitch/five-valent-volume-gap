/-
Section 5.2: the polynomial inequality (5.7) from the second interval check, and directly for `z ≥ 5/2`.
-/
import SharpSlope.Defs

namespace SharpSlope

open Polynomial

namespace LaterScalars
variable (c : LaterScalars) (v : ℝ)

theorem R_eval : c.R.eval v = c.C₀ * (v * (c.Q * (v - c.n) - 2) - (1 - c.α) * c.g *
    (1 + c.n * c.Q / 2 * (1 + 2 * c.x * v - c.α * c.x * c.g))) - c.G := by
  simp [R]

theorem δ₀_eval : c.δ₀.eval v = c.W * v ^ 2 - c.R.eval v := by simp [δ₀]

theorem D_eval : c.D.eval v = (1 + c.x * v) ^ 2 * c.J₀ + (1 - c.x * v) * (v - c.n * c.d) * c.F +
    c.W * (1 + c.x * v) * v * (v - c.n * c.d) := by simp [D]

theorem I_eval : c.I.eval v = (v - c.n * c.d) * c.F + (1 - c.x * v) * c.J₀ := by simp [I]

theorem N_eval : c.N.eval v = c.R.eval v * c.D.eval v + 4 * v * (c.F * c.J₀) +
    c.W * (v ^ 2 * (1 + c.x * v)) * c.I.eval v := by simp [N]

theorem M_eval : c.M.eval v = c.δ₀.eval v * (c.I.eval v + c.W * v * (v - c.n * c.d)) := by
  simp [M]

theorem natDegree_N : c.N.natDegree < 6 := by
  have hR : c.R.natDegree ≤ 2 := by unfold R; compute_degree
  have hD : c.D.natDegree ≤ 3 := by unfold D; compute_degree
  have hI : c.I.natDegree ≤ 1 := by unfold I; compute_degree
  have h1 : (c.R * c.D).natDegree ≤ 5 := natDegree_mul_le.trans (by omega)
  have h2 : (4 * X * C (c.F * c.J₀) : ℝ[X]).natDegree ≤ 5 :=
    le_trans (b := 1) (by compute_degree) (by norm_num)
  have h3 : (C c.W * (X ^ 2 * (1 + C c.x * X)) * c.I).natDegree ≤ 5 := by
    have : (C c.W * (X ^ 2 * (1 + C c.x * X)) : ℝ[X]).natDegree ≤ 3 := by compute_degree
    exact natDegree_mul_le.trans (by omega)
  unfold N
  have := natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le h1 h2) h3
  omega

theorem N_taylor : c.N.eval v = ∑ j ∈ Finset.range 6, c.coef j * (v - c.v₀) ^ j := by
  rw [← taylor_eval_sub c.v₀ c.N v, eval_eq_sum_range' (n := 6)]
  · rfl
  · rw [natDegree_taylor]; exact c.natDegree_N

/-- The signs of the scalars that the argument uses. -/
structure Good : Prop where
  n0 : 0 < c.n
  n1 : c.n ≤ 1 / 2
  x0 : 0 < c.x
  x1 : c.x ≤ 1
  α_eq : c.α = c.n * c.x
  d0 : 0 < c.d
  J0 : 0 < c.J₀
  L0 : 0 ≤ c.L
  F_eq : c.F = c.L + c.x * c.J₀
  C0 : 0 < c.C₀
  Q0 : 0 ≤ c.Q
  W_eq : c.W = c.C₀ * (c.Q * (1 + c.α))
  g0 : -1 ≤ c.g
  v0 : c.n * c.d < c.v₀

variable {c} {v}

namespace Good

theorem W0 (h : c.Good) : 0 ≤ c.W := by
  rw [h.W_eq, h.α_eq]
  have := h.C0; have := h.Q0; have := h.n0; have := h.x0
  positivity

theorem nd (h : c.Good) : 0 < c.n * c.d := mul_pos h.n0 h.d0

theorem F0 (h : c.Good) : 0 < c.F := by
  rw [h.F_eq]; have := mul_pos h.x0 h.J0; linarith [h.L0]

theorem I0 (h : c.Good) (hv : c.v₀ ≤ v) (hV : c.x * v < 1) :
    0 < c.I.eval v + c.W * v * (v - c.n * c.d) := by
  have e : 0 < v - c.n * c.d := by linarith [h.v0]
  have v0 : 0 < v := by linarith [h.nd]
  rw [I_eval]
  have := mul_pos e h.F0
  have := mul_pos (sub_pos.2 hV) h.J0
  have := mul_nonneg (mul_nonneg h.W0 v0.le) e.le
  linarith

theorem I_mono (h : c.Good) (hv : c.v₀ ≤ v) :
    c.I.eval c.v₀ + c.W * c.v₀ * (c.v₀ - c.n * c.d) ≤ c.I.eval v + c.W * v * (v - c.n * c.d) := by
  rw [I_eval, I_eval, h.F_eq]
  have v0 : 0 < c.v₀ := by linarith [h.nd, h.v0]
  have a := mul_nonneg (sub_nonneg.2 hv) h.L0
  have b := mul_nonneg h.W0 (mul_nonneg (sub_nonneg.2 hv)
    (by linarith [h.v0] : 0 ≤ v + c.v₀ - c.n * c.d))
  have e := h.α_eq
  nlinarith

theorem δ₀_mono (h : c.Good) (hv : c.v₀ ≤ v) : c.δ₀.eval c.v₀ ≤ c.δ₀.eval v := by
  rw [δ₀_eval, δ₀_eval, R_eval, R_eval, h.W_eq]
  have v0 : 0 < c.v₀ := by linarith [h.nd, h.v0]
  have hα : 0 < c.α := by rw [h.α_eq]; exact mul_pos h.n0 h.x0
  have hα1 : c.α ≤ c.n := by rw [h.α_eq]; nlinarith [h.n0, h.x1]
  have hnQ := mul_nonneg h.n0.le h.Q0
  have k1 : 0 ≤ 2 + c.n * c.Q + c.α * c.Q * (v + c.v₀) + (1 - c.α) * c.g * (c.n * c.Q * c.x) := by
    have e1 : 0 ≤ c.α * c.Q * (v + c.v₀) :=
      mul_nonneg (mul_nonneg hα.le h.Q0) (by linarith)
    have e2 : -(c.n * c.Q) ≤ (1 - c.α) * c.g * (c.n * c.Q * c.x) := by
      have h1 : 0 ≤ (1 - c.α) * (c.g + 1) := mul_nonneg (by linarith [h.n1]) (by linarith [h.g0])
      have h2 : -1 ≤ (1 - c.α) * c.g := by nlinarith
      have h3 : 0 ≤ c.n * c.Q * c.x := mul_nonneg hnQ h.x0.le
      have h4 : c.n * c.Q * c.x ≤ c.n * c.Q := mul_le_of_le_one_right hnQ h.x1
      nlinarith
    linarith
  have := mul_nonneg (mul_nonneg h.C0.le (sub_nonneg.2 hv)) k1
  linarith

/-- (5.7) from the second interval check. -/
theorem last_low (h : c.Good) (hc : ∀ j, 1 ≤ j → j ≤ 5 → 0 ≤ c.coef j)
    (h0 : 0 < c.coef 0 ∨ (0 < c.δ₀.eval c.v₀ ∧ 0 < c.M.eval c.v₀ ∧
        0 < c.coef 0 + c.M.eval c.v₀ * (20 * c.Ai - 19 * c.x * c.v₀ - 1) / 100 ∧
        19 * c.x * c.M.eval c.v₀ / 100 < c.coef 1))
    (hv : c.v₀ ≤ v) (hV : c.x * v < 1) (hδ : 0 < c.δ₀.eval v) :
    0 ≤ c.N.eval v + (c.Ai - c.x * v) ^ 2 / (1 - c.x * v) * c.M.eval v := by
  have e : 0 ≤ v - c.v₀ := sub_nonneg.2 hv
  have hN : c.coef 0 + c.coef 1 * (v - c.v₀) ≤ c.N.eval v := by
    rw [N_taylor]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, mul_one, zero_add]
    have h2 := mul_nonneg (hc 2 (by norm_num) (by norm_num)) (pow_nonneg e 2)
    have h3 := mul_nonneg (hc 3 (by norm_num) (by norm_num)) (pow_nonneg e 3)
    have h4 := mul_nonneg (hc 4 (by norm_num) (by norm_num)) (pow_nonneg e 4)
    have h5 := mul_nonneg (hc 5 (by norm_num) (by norm_num)) (pow_nonneg e 5)
    linarith
  have hM : 0 < c.M.eval v := by rw [M_eval]; exact mul_pos hδ (h.I0 hv hV)
  have hsq : 0 ≤ (c.Ai - c.x * v) ^ 2 / (1 - c.x * v) := div_nonneg (sq_nonneg _) (by linarith)
  rcases h0 with h0 | ⟨d0, m0, n0, n1⟩
  · have := mul_nonneg (hc 1 (by norm_num) (by norm_num)) e
    have := mul_nonneg hsq hM.le
    linarith
  · have hMM : c.M.eval c.v₀ ≤ c.M.eval v := by
      rw [M_eval] at m0
      rw [M_eval, M_eval]
      exact mul_le_mul (h.δ₀_mono hv) (h.I_mono hv) (pos_of_mul_pos_right m0 d0.le).le hδ.le
    have hs2 : (20 * c.Ai - 19 * (c.x * v) - 1) / 100 ≤ (c.Ai - c.x * v) ^ 2 / (1 - c.x * v) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [sq_nonneg (c.Ai - c.x * v - (1 - c.x * v) / 10)]
    have a1 := mul_le_mul_of_nonneg_left hMM hsq
    have a2 := mul_le_mul_of_nonneg_right hs2 m0.le
    have a3 := mul_nonneg (sub_nonneg.2 n1.le) e
    nlinarith

/-- (5.7) when `R(v) ≥ 0`. -/
theorem last_high (h : c.Good) (hv : c.v₀ ≤ v) (hV : c.x * v < 1) (hδ : 0 < c.δ₀.eval v)
    (hR : 0 ≤ c.R.eval v) :
    0 ≤ c.N.eval v + (c.Ai - c.x * v) ^ 2 / (1 - c.x * v) * c.M.eval v := by
  have e : 0 < v - c.n * c.d := by linarith [h.v0]
  have v0 : 0 < v := by linarith [h.nd]
  have hsq : 0 ≤ (c.Ai - c.x * v) ^ 2 / (1 - c.x * v) := div_nonneg (sq_nonneg _) (by linarith)
  have hM : 0 < c.M.eval v := by rw [M_eval]; exact mul_pos hδ (h.I0 hv hV)
  have hW := h.W0
  have hF := h.F0
  have hJ := h.J0
  have hx := h.x0
  have hV1 : 0 < 1 - c.x * v := by linarith
  have hD : 0 ≤ c.D.eval v := by rw [D_eval]; positivity
  have hI : 0 ≤ c.I.eval v := by rw [I_eval]; positivity
  rw [N_eval]
  positivity

end Good
end LaterScalars

/-! ### The scalars of Section 5.1 -/

section
variable {n x z : ℝ}

/-- The range of the parameters. -/
structure Range (n x z : ℝ) : Prop where
  n0 : 0 < n
  n1 : n ≤ 1 / 2
  x0 : 0 < x
  x1 : x ≤ 1
  z0 : 0 < z
  w1 : 3 * (x ^ 2 * z ^ 4) < 2

namespace Range

theorem w0 (h : Range n x z) : 0 < x ^ 2 * z ^ 4 := by have := h.x0; have := h.z0; positivity

theorem α0 (h : Range n x z) : 0 < n * x := mul_pos h.n0 h.x0

theorem α1 (h : Range n x z) : n * x ≤ 1 / 2 := by nlinarith [h.n0, h.n1, h.x0, h.x1]

theorem nw (h : Range n x z) : n * (x ^ 2 * z ^ 4) ≤ 1 / 3 := by
  nlinarith [h.n0, h.n1, h.w0, h.w1]

theorem nw0 (h : Range n x z) : 0 < n * (x ^ 2 * z ^ 4) := mul_pos h.n0 h.w0

theorem nw1 (h : Range n x z) : n * (x ^ 2 * z ^ 4) ≤ n := by nlinarith [h.n0, h.w1, h.w0]

/-- `l` is between `1` and `√2`. -/
theorem l_bounds (h : Range n x z) :
    1 ≤ √((1 - n * (x ^ 2 * z ^ 4)) / (1 - n)) ∧ √((1 - n * (x ^ 2 * z ^ 4)) / (1 - n)) ≤ 142 / 100 := by
  have h1 : 0 < 1 - n := by linarith [h.n1]
  constructor
  · rw [Real.one_le_sqrt, le_div_iff₀ h1]; linarith [h.nw1]
  · rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ h1]; nlinarith [h.nw0, h.n1]

/-- `q ≥ 1 + 7n/4`. -/
theorem q_bound (h : Range n x z) :
    1 + 7 / 4 * n ≤ (1 - n) ^ (-(7 : ℝ) / 4) * (1 - n * (x ^ 2 * z ^ 4)) ^ (-(3 : ℝ) / 4) := by
  have h1 : 0 < 1 - n := by linarith [h.n1]
  have a : 1 + 7 / 4 * n ≤ (1 - n) ^ (-(7 : ℝ) / 4) := by
    have e : (1 - n) ^ (-(7 : ℝ) / 4) = (1 + n / (1 - n)) ^ ((7 : ℝ) / 4) := by
      rw [show 1 + n / (1 - n) = (1 - n)⁻¹ by field_simp; ring, neg_div, Real.rpow_neg h1.le,
        Real.inv_rpow h1.le]
    rw [e]
    have hd : n ≤ n / (1 - n) := by rw [le_div_iff₀ h1]; nlinarith [h.n0]
    have := one_add_mul_self_le_rpow_one_add (s := n / (1 - n)) (by linarith [h.n0])
      (p := (7 : ℝ) / 4) (by norm_num)
    linarith
  have b : 1 ≤ (1 - n * (x ^ 2 * z ^ 4)) ^ (-(3 : ℝ) / 4) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos (by linarith [h.nw]) (by linarith [h.nw0])
      (by norm_num)
  have a0 : 0 < 1 + 7 / 4 * n := by linarith [h.n0]
  nlinarith

theorem good (h : Range n x z) : (laterScalars n x z).Good := by
  have n0 := h.n0; have n1 := h.n1; have x0 := h.x0; have x1 := h.x1; have z0 := h.z0
  have w0 := h.w0; have w1 := h.w1; have a0 := h.α0; have a1 := h.α1
  have nw := h.nw; have nw0 := h.nw0
  obtain ⟨l1, l2⟩ := h.l_bounds
  have q1 := h.q_bound
  have hd : 0 < (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x) := div_pos (by linarith) (by linarith)
  have hd1 : (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have had : n * x * ((1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x)) ≤ 1 / 4 := by nlinarith
  have hQ : 0 ≤ ((1 - n) ^ (-(7 : ℝ) / 4) * (1 - n * (x ^ 2 * z ^ 4)) ^ (-(3 : ℝ) / 4) - 1) / n :=
    div_nonneg (by linarith) n0.le
  refine ⟨n0, n1, x0, x1, rfl, hd, div_pos (mul_pos (by linarith) hd) (by linarith),
    div_nonneg (by linarith) n0.le, rfl, ?_, hQ, rfl, ?_, ?_⟩
  · change 0 < z / (3 / 20 * √(1 + n * x))
    have := Real.sqrt_pos.2 (show 0 < 1 + n * x by linarith)
    positivity
  · change -1 ≤ ((3 - (n * x) ^ 2 / 2) * z ^ 4 - 2 + n + x ^ 2 * z ^ 4 * (1 - n)) / (4 - (n * x) ^ 2)
    have e : (n * x) ^ 2 ≤ 1 / 4 := by nlinarith
    have : 0 < z ^ 4 := by positivity
    rw [le_div_iff₀ (by linarith)]
    nlinarith [mul_nonneg w0.le (by linarith : (0 : ℝ) ≤ 1 - n)]
  · change n * ((1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x)) <
      1 / 2 * ((z ^ 4 * (1 + n * x) + 2 - n - x ^ 2 * z ^ 4 * (1 - n)) / (2 + n * x) + z ^ 2 *
        √(2 + n - (1 + n / 2) ^ 2 * (x ^ 2 * z ^ 4)))
    have s0 : 0 ≤ z ^ 2 * √(2 + n - (1 + n / 2) ^ 2 * (x ^ 2 * z ^ 4)) := by positivity
    have z4 : 0 < z ^ 4 * (1 + n * x) := by positivity
    have : n * ((1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x)) <
        1 / 2 * ((z ^ 4 * (1 + n * x) + 2 - n - x ^ 2 * z ^ 4 * (1 - n)) / (2 + n * x)) := by
      rw [← mul_div_assoc, ← mul_div_assoc]
      refine div_lt_div_of_pos_right ?_ (by linarith)
      generalize x ^ 2 * z ^ 4 = w at *
      nlinarith [mul_pos n0 w0, mul_nonneg (mul_pos n0 n0).le w0.le]
    linarith

theorem high_step {n y Q g v b : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 1 / 2) (y0 : 0 ≤ y)
    (hQ : 7 / 4 ≤ Q) (g0 : 0 ≤ g) (hg : g ≤ 16 / 5 * v) (hv : 39 / 4 ≤ v) (b0 : 0 ≤ b) (b1 : b ≤ 3) :
    1 ≤ v * (Q * (v - n) - 2) - (1 - y) * g * (1 + n * Q / 2 * b) := by
  have t1 : (1 - y) * g * (1 + n * Q / 2 * b) ≤ 16 / 5 * v * (1 + 3 / 4 * Q) := by
    have b2 : n * Q / 2 * b ≤ 3 / 4 * Q := by
      have h1 : n * Q / 2 ≤ Q / 4 := by nlinarith
      have h2 := mul_le_mul h1 b1 b0 (by linarith)
      linarith
    have b3 : 0 ≤ n * Q / 2 * b := mul_nonneg (by positivity) b0
    have b4 : (1 - y) * g ≤ 16 / 5 * v := by have := mul_nonneg y0 g0; linarith
    exact mul_le_mul b4 (by linarith) (by linarith) (by linarith)
  have t3 : 5 / 2 * Q ≤ Q * (v - n) - 2 - 16 / 5 * (1 + 3 / 4 * Q) := by
    have := mul_nonneg (by linarith : 0 ≤ Q) (by linarith : 0 ≤ v - n - 37 / 4)
    linarith
  have t4 := mul_le_mul_of_nonneg_left t3 (by linarith : 0 ≤ v)
  have t5 := mul_le_mul hv hQ (by norm_num) (by linarith)
  linarith

theorem high_core {n x Q g v C₀ G : ℝ} (n0 : 0 ≤ n) (n1 : n ≤ 1 / 2) (x0 : 0 ≤ x) (y0 : 0 ≤ n * x)
    (hQ : 7 / 4 ≤ Q) (g0 : 0 ≤ g) (hg : g ≤ 16 / 5 * v) (hv : 39 / 4 ≤ v) (hV : x * v < 1)
    (hVm : 0 ≤ x * v - n * x * x * g) (hC : 1 ≤ C₀) (hG : G ≤ 1) :
    0 ≤ C₀ * (v * (Q * (v - n) - 2) - (1 - n * x) * g *
      (1 + n * Q / 2 * (1 + 2 * x * v - n * x * x * g))) - G := by
  have b1 : 1 + 2 * x * v - n * x * x * g ≤ 3 := by
    have := mul_nonneg (mul_nonneg y0 x0) g0
    linarith
  have b0 : 0 ≤ 1 + 2 * x * v - n * x * x * g := by
    have := mul_nonneg x0 (by linarith : 0 ≤ v)
    linarith
  have := high_step n0 n1 y0 hQ g0 hg hv b0 b1
  nlinarith

theorem G_core {y d d' l ρ : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1 / 2) (had : y * d ≤ 1 / 4)
    (hdm : d ≤ d') (hdm1 : d' ≤ 2 / 3) (l1 : 1 ≤ l) (l2 : l ≤ 142 / 100) (hr : 1 ≤ ρ) :
    l / ((1 - y * d) * ρ) * (1 / (1 + ρ) - (d' - d) / (1 - y * d')) ≤ 1 := by
  have h1 : y * d' ≤ 1 / 3 := by nlinarith
  have t1 : 0 ≤ (d' - d) / (1 - y * d') := div_nonneg (by linarith) (by linarith)
  have t2 : 1 / (1 + ρ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have den : 3 / 4 ≤ (1 - y * d) * ρ := by nlinarith
  have t3 : l / ((1 - y * d) * ρ) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have t4 : 0 ≤ l / ((1 - y * d) * ρ) := div_nonneg (by linarith) (by linarith)
  nlinarith

/-- For `z ≥ 5/2` the polynomial `R` is positive to the right of `v₀`. -/
theorem R_high (h : Range n x z) (hz : 5 / 2 ≤ z) {v : ℝ} (hv : (laterScalars n x z).v₀ ≤ v)
    (hV : x * v < 1) (hVm : 0 ≤ x * v - n * x * x * (laterScalars n x z).g) :
    0 ≤ (laterScalars n x z).R.eval v := by
  have hg := h.good
  have n0 := h.n0; have n1 := h.n1; have x0 := h.x0; have x1 := h.x1
  have w0 := h.w0; have w1 := h.w1; have a0 := h.α0; have a1 := h.α1
  have nw := h.nw; have nw0 := h.nw0
  obtain ⟨l1, l2⟩ := h.l_bounds
  have q1 := h.q_bound
  have hz4 : 39 ≤ z ^ 4 := by
    have : (5 / 2 : ℝ) ^ 4 ≤ z ^ 4 := pow_le_pow_left₀ (by norm_num) hz 4
    norm_num at this; linarith
  set c := laterScalars n x z with hc
  have hQ : 7 / 4 ≤ c.Q := by
    change 7 / 4 ≤ ((1 - n) ^ (-(7 : ℝ) / 4) * (1 - n * (x ^ 2 * z ^ 4)) ^ (-(3 : ℝ) / 4) - 1) / n
    rw [le_div_iff₀ n0]; linarith
  have e4 : (n * x) ^ 2 ≤ 1 / 4 := by nlinarith
  have g0 : 0 ≤ c.g := by
    change 0 ≤ ((3 - (n * x) ^ 2 / 2) * z ^ 4 - 2 + n + x ^ 2 * z ^ 4 * (1 - n)) / (4 - (n * x) ^ 2)
    refine div_nonneg ?_ (by linarith)
    nlinarith [mul_nonneg w0.le (by linarith : (0 : ℝ) ≤ 1 - n)]
  have g1 : c.g ≤ 4 / 5 * z ^ 4 := by
    change ((3 - (n * x) ^ 2 / 2) * z ^ 4 - 2 + n + x ^ 2 * z ^ 4 * (1 - n)) / (4 - (n * x) ^ 2) ≤ _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg w0.le n0.le, mul_nonneg (sq_nonneg (n * x)) (by linarith : 0 ≤ z ^ 4)]
  have hv4 : z ^ 4 / 4 ≤ v := by
    refine le_trans ?_ hv
    change _ ≤ 1 / 2 * ((z ^ 4 * (1 + n * x) + 2 - n - x ^ 2 * z ^ 4 * (1 - n)) / (2 + n * x) + z ^ 2 *
        √(2 + n - (1 + n / 2) ^ 2 * (x ^ 2 * z ^ 4)))
    have s0 : 0 ≤ z ^ 2 * √(2 + n - (1 + n / 2) ^ 2 * (x ^ 2 * z ^ 4)) := by positivity
    have : z ^ 4 / 2 ≤ (z ^ 4 * (1 + n * x) + 2 - n - x ^ 2 * z ^ 4 * (1 - n)) / (2 + n * x) := by
      rw [le_div_iff₀ (by linarith)]
      nlinarith [mul_nonneg w0.le n0.le, mul_nonneg a0.le (by linarith : 0 ≤ z ^ 4)]
    linarith
  -- `G < 1 ≤ C₀`
  have hr : 1 ≤ √(1 + n * x) := by rw [Real.one_le_sqrt]; linarith
  have hr2 : √(1 + n * x) ≤ 5 / 4 := by rw [Real.sqrt_le_left (by norm_num)]; linarith
  have hC : 1 ≤ c.C₀ := by
    change 1 ≤ z / (3 / 20 * √(1 + n * x))
    rw [le_div_iff₀ (by linarith)]; linarith
  have hd : 0 < (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x) := hg.d0
  have hd1 : (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x) ≤ 1 / 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have had : n * x * ((1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x)) ≤ 1 / 4 := by nlinarith
  have hdm : (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 + n * x) ≤ (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 - n * x) :=
    div_le_div_of_nonneg_left (by linarith) (by linarith) (by linarith)
  have hdm1 : (1 - n * (x ^ 2 * z ^ 4) / 2) / (2 - n * x) ≤ 2 / 3 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hG : c.G ≤ 1 := G_core a0.le a1 had hdm hdm1 l1 l2 hr
  rw [LaterScalars.R_eval]
  change 0 ≤ c.C₀ * (v * (c.Q * (v - n) - 2) - (1 - n * x) * c.g *
    (1 + n * c.Q / 2 * (1 + 2 * x * v - n * x * x * c.g))) - c.G
  have hv9 : 39 / 4 ≤ v := by linarith only [hz4, hv4]
  have hgv : c.g ≤ 16 / 5 * v := by linarith only [g1, hv4]
  exact high_core n0.le n1 x0.le a0.le hQ g0 hgv hv9 hV hVm hC hG

end Range
end

end SharpSlope
