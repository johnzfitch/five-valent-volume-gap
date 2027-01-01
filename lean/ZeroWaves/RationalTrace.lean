/-
The traces of the separated products at `s = ∞`, as polynomials in `cos t`. A second order operator acts on them by a tridiagonal matrix, and
its eigenvectors are the free modes `sin (r t)`.
-/
import ZeroWaves.RationalPoly

namespace ZeroWaves

open Polynomial

/-- The polynomial of the first factor. -/
noncomputable def aP (m j : ℕ) : ℚ[X] := gA j (m - 1 - j)

/-- The polynomial of the second factor. -/
noncomputable def cP (dn j : ℕ) : ℚ[X] := if Even dn then gA j (dn / 2 - 1 - j) else gC j (dn / 2)

/-- The polynomial that stands for the powers of `B`. -/
noncomputable def bP (dn : ℕ) : ℚ[X] := if Even dn then X ^ 2 - 1 else X - 1

/-- The trace of the product with the separation constant `j + 1/2`. -/
noncomputable def tP (m dn j : ℕ) : ℚ[X] := bP dn ^ j * (aP m j * cP dn j)

/-- `sin (r t) / sin t` for integral `r`, `sin (r t) / sin (t / 2)` for half-odd `r`, with `R = 2 r`. -/
noncomputable def thP (dn : ℕ) (R : ℤ) : ℚ[X] :=
  if Even dn then Chebyshev.U ℚ (R / 2 - 1) else Chebyshev.U ℚ (R / 2) + Chebyshev.U ℚ (R / 2 - 1)

/-- The operator `-∂_t²` on the traces. -/
noncomputable def dOp (dn : ℕ) (F : ℚ[X]) : ℚ[X] :=
  (X ^ 2 - 1) * derivative (derivative F) + (if Even dn then 3 * X else 1 + 2 * X) * derivative F + C (if Even dn then 1 else 1 / 4) * F

/-- The coefficients of the tridiagonal matrix: up, diagonal, down. -/
noncomputable def xc (m dn j : ℕ) : ℚ :=
  if Even dn then (2 * j + 2) / (2 * j + 1) * (4 * (j + 1) ^ 2 * (m - 1 - j) * (dn / 2 - 1 - j))
  else (2 * j + 2) / (2 * j + 1) * (2 * (j + 1) * (m - 1 - j) * ((dn - 1) / 2 - (j + 1 / 2)))

noncomputable def yc (m dn j : ℕ) : ℚ := (m : ℚ) ^ 2 + (dn / 2) ^ 2 - 1 / 2 - 2 * (j + 1 / 2) ^ 2

noncomputable def zc (m dn j : ℕ) : ℚ :=
  if j = 0 then 0 else if Even dn then (m + j) * (dn / 2 + j) / (2 * j * (2 * j + 1))
  else (m + j) * (j + 1 / 2 + (dn - 1) / 2) / (2 * j + 1)

/-! ### The operator on one trace -/

/-- The pointwise identity, integral case. `b, b1, b2` are the value and derivatives of `β^j`, similarly for the other two factors. -/
lemma core_int {x j a c b b1 b2 A A1 A2 D D1 D2 : ℚ} (hx : x ^ 2 - 1 ≠ 0) (hj : 2 * j + 1 ≠ 0)
    (hb : (x ^ 2 - 1) * b1 = j * (2 * x) * b) (hb2 : (x ^ 2 - 1) * b2 = (j - 1) * (2 * x) * b1 + j * 2 * b)
    (hA : (1 - x ^ 2) * A2 - (2 * j + 3) * x * A1 + a * (a + 2 * j + 2) * A = 0)
    (hD : (1 - x ^ 2) * D2 - (2 * j + 3) * x * D1 + c * (c + 2 * j + 2) * D = 0) :
    (x ^ 2 - 1) * (b2 * (A * D) + 2 * b1 * (A1 * D + A * D1) + b * (A2 * D + 2 * A1 * D1 + A * D2)) +
      3 * x * (b1 * (A * D) + b * (A1 * D + A * D1)) + b * (A * D) =
    (2 * j + 2) / (2 * j + 1) * ((x ^ 2 - 1) * b) * (A1 * D1) +
      ((a + j + 1) ^ 2 + (c + j + 1) ^ 2 - 1 / 2 - 2 * (j + 1 / 2) ^ 2) * (b * (A * D)) +
      2 * j / (2 * j + 1) * (b / (x ^ 2 - 1)) * (((1 - x ^ 2) * A1 - (2 * j + 1) * x * A) * ((1 - x ^ 2) * D1 - (2 * j + 1) * x * D)) := by
  have e1 : b1 = j * (2 * x) * b / (x ^ 2 - 1) := by rw [eq_div_iff hx]; linear_combination hb
  have e2 : b2 = ((j - 1) * (2 * x) * b1 + j * 2 * b) / (x ^ 2 - 1) := by rw [eq_div_iff hx]; linear_combination hb2
  have e3 : A2 = (-(2 * j + 3) * x * A1 + a * (a + 2 * j + 2) * A) / (x ^ 2 - 1) := by rw [eq_div_iff hx]; linear_combination -hA
  have e4 : D2 = (-(2 * j + 3) * x * D1 + c * (c + 2 * j + 2) * D) / (x ^ 2 - 1) := by rw [eq_div_iff hx]; linear_combination -hD
  rw [e2, e1, e3, e4]
  obtain ⟨k, rfl⟩ : ∃ k, j = (k - 1) / 2 := ⟨2 * j + 1, by ring⟩
  have hk : k ≠ 0 := by intro h; apply hj; rw [h]; ring
  rw [show 2 * ((k - 1) / 2) + 1 = k by ring]
  field_simp
  ring

/-- The pointwise identity, half-odd case. -/
lemma core_half {x j a c b b1 b2 A A1 A2 D D1 D2 : ℚ} (hx : x - 1 ≠ 0) (hx' : x + 1 ≠ 0) (hj : 2 * j + 1 ≠ 0)
    (hb : (x - 1) * b1 = j * b) (hb2 : (x - 1) * b2 = (j - 1) * b1)
    (hA : (1 - x ^ 2) * A2 - (2 * j + 3) * x * A1 + a * (a + 2 * j + 2) * A = 0)
    (hD : (1 - x ^ 2) * D2 - 2 * (j + 1 / 2 + x) * D1 + c * (c + 1) * D = 0) :
    (x ^ 2 - 1) * (b2 * (A * D) + 2 * b1 * (A1 * D + A * D1) + b * (A2 * D + 2 * A1 * D1 + A * D2)) +
      (1 + 2 * x) * (b1 * (A * D) + b * (A1 * D + A * D1)) + 1 / 4 * (b * (A * D)) =
    (2 * j + 2) / (2 * j + 1) * ((x - 1) * b) * (A1 * ((1 + x) * D1 - (j + 1 / 2) * D)) +
      ((a + j + 1) ^ 2 + (c + 1 / 2) ^ 2 - 1 / 2 - 2 * (j + 1 / 2) ^ 2) * (b * (A * D)) +
      2 * j / (2 * j + 1) * (b / (x - 1)) * (((1 - x ^ 2) * A1 - (2 * j + 1) * x * A) * ((1 - x) * D1 - (j + 1 / 2) * D)) := by
  have hx2 : x ^ 2 - 1 ≠ 0 := by rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; exact mul_ne_zero hx hx'
  have e1 : b1 = j * b / (x - 1) := by rw [eq_div_iff hx]; linear_combination hb
  have e2 : b2 = ((j - 1) * b1) / (x - 1) := by rw [eq_div_iff hx]; linear_combination hb2
  have e3 : A2 = (-(2 * j + 3) * x * A1 + a * (a + 2 * j + 2) * A) / ((x - 1) * (x + 1)) := by
    rw [eq_div_iff (mul_ne_zero hx hx')]; linear_combination -hA
  have e4 : D2 = (-2 * (j + 1 / 2 + x) * D1 + c * (c + 1) * D) / ((x - 1) * (x + 1)) := by
    rw [eq_div_iff (mul_ne_zero hx hx')]; linear_combination -hD
  rw [e2, e1, e3, e4]
  obtain ⟨k, rfl⟩ : ∃ k, j = (k - 1) / 2 := ⟨2 * j + 1, by ring⟩
  have hk : k ≠ 0 := by intro h; apply hj; rw [h]; ring
  rw [show 2 * ((k - 1) / 2) + 1 = k by ring]
  field_simp
  ring

/-! ### The neighbours, pointwise -/

lemma aP_ode {m j : ℕ} (hj : j < m) (x : ℚ) : (1 - x ^ 2) * (derivative (derivative (aP m j))).eval x -
    (2 * j + 3) * x * (derivative (aP m j)).eval x + ((m : ℚ) - 1 - j) * ((m : ℚ) - 1 - j + 2 * j + 2) * (aP m j).eval x = 0 := by
  have h := congrArg (eval x) (gA_ode j (m - 1 - j))
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_ofNat, eval_zero] at h
  rw [aP, ← h]
  have : ((m - 1 - j : ℕ) : ℚ) = m - 1 - j := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [this]

lemma aP_up {m j : ℕ} (hj : j < m) (x : ℚ) :
    (derivative (aP m j)).eval x = 2 * (j + 1) * (m - 1 - j) * (aP m (j + 1)).eval x := by
  rcases Nat.lt_or_ge (j + 1) m with h1 | h1
  · obtain ⟨k, hk⟩ : ∃ k, m - 1 - j = k + 1 := ⟨m - 2 - j, by omega⟩
    have h := congrArg (eval x) (gA_up j k)
    simp only [eval_add, eval_mul, eval_one, eval_natCast, eval_ofNat] at h
    have e : (m : ℚ) - 1 - j = k + 1 := by
      have : m = k + 1 + j + 1 := by omega
      rw [this]; push_cast; ring
    rw [aP, aP, hk, h, e, show m - 1 - (j + 1) = k by omega]
  · obtain rfl : m = j + 1 := by omega
    simp [aP, gA]

lemma aP_down {m j : ℕ} (hj : j < m) (x : ℚ) :
    2 * j * ((1 - x ^ 2) * (derivative (aP m j)).eval x - (2 * j + 1) * x * (aP m j).eval x) = -((m : ℚ) + j) * (if j = 0 then 0 else (aP m (j - 1)).eval x) := by
  rcases j with _ | j
  · simp
  · have h := congrArg (eval x) (gA_down j (m - 1 - (j + 1)))
    simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_pow, eval_X, eval_one, eval_natCast, eval_ofNat] at h
    have e : ((m - 1 - (j + 1) : ℕ) : ℚ) = m - 2 - j := by
      rw [show m - 1 - (j + 1) = m - (j + 2) by omega, Nat.cast_sub (by omega)]; push_cast; ring
    rw [e, show m - 1 - (j + 1) + 1 = m - 1 - j by omega] at h
    simp only [aP, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
    push_cast
    linear_combination h

lemma poly_ext_off {p q : ℚ[X]} (h : ∀ x : ℚ, x ^ 2 - 1 ≠ 0 → p.eval x = q.eval x) : p = q := by
  have h0 : (X ^ 2 - 1 : ℚ[X]) ≠ 0 := by
    intro h; have := congrArg (eval 0) h; norm_num at this
  apply mul_left_cancel₀ h0
  apply Polynomial.funext
  intro x
  by_cases hx : x ^ 2 - 1 = 0
  · simp [hx]
  · simp [h x hx]

lemma pow_deriv1 (b : ℚ[X]) (j : ℕ) : b * derivative (b ^ j) = (j : ℚ[X]) * derivative b * b ^ j := by
  rcases j with _ | j
  · simp
  · rw [derivative_pow_succ]; simp only [C_add, C_eq_natCast, C_1]; push_cast; ring

lemma pow_deriv2 (b : ℚ[X]) (j : ℕ) : b * derivative (derivative (b ^ j)) =
    ((j : ℚ[X]) - 1) * derivative b * derivative (b ^ j) + (j : ℚ[X]) * derivative (derivative b) * b ^ j := by
  have h := congrArg derivative (pow_deriv1 b j)
  simp only [derivative_mul, derivative_natCast] at h
  linear_combination h

/-- The step down in the pointwise identity. -/
lemma down_term {j : ℕ} {b y z A' D' mm nn β LA LD : ℚ} (hβ : β ≠ 0) (hb : b = β ^ j)
    (ha : 2 * j * LA = -mm * (if j = 0 then 0 else A')) (hd : y * LD = -nn * (if j = 0 then 0 else D'))
    (hz : j ≠ 0 → z * y = mm * nn / (2 * j + 1)) (hy : j ≠ 0 → y ≠ 0) :
    2 * j / (2 * j + 1) * (b / β) * (LA * LD) = (if j = 0 then 0 else z) * (β ^ (j - 1) * (A' * D')) := by
  rcases j with _ | j
  · simp
  · have hj : (2 * ((j + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have h1 : b / β = β ^ j := by rw [hb, pow_succ]; field_simp
    have hy := hy (Nat.succ_ne_zero j)
    have hz := hz (Nat.succ_ne_zero j)
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at ha hd ⊢
    rw [h1]
    apply mul_left_cancel₀ hy
    have e : y * (2 * ((j + 1 : ℕ) : ℚ) / (2 * ((j + 1 : ℕ) : ℚ) + 1) * β ^ j * (LA * LD)) =
        β ^ j / (2 * ((j + 1 : ℕ) : ℚ) + 1) * ((2 * ((j + 1 : ℕ) : ℚ) * LA) * (y * LD)) := by ring
    rw [e, ha, hd, ← mul_assoc y z, mul_comm y z, hz]
    ring

/-- The tridiagonal action on the traces. -/
lemma tP_tri {m dn j : ℕ} (hi : Even dn → 2 * m ≤ dn) (hj : j < m) :
    dOp dn (tP m dn j) = C (xc m dn j) * tP m dn (j + 1) + C (yc m dn j) * tP m dn j + C (zc m dn j) * tP m dn (j - 1) := by
  apply poly_ext_off
  intro x hx
  have hjj : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have a0 := aP_ode hj x
  have a1 := aP_up hj x
  have a2 := aP_down hj x
  by_cases he : Even dn
  · obtain ⟨n, hn⟩ := he
    obtain rfl : dn = 2 * n := by omega
    have he : Even (2 * n) := ⟨n, by ring⟩
    have hjn : j < n := by have := hi he; omega
    have hc : ∀ i, cP (2 * n) i = aP n i := by intro i; simp [cP, aP, he]
    have c0 := aP_ode hjn x
    have c1 := aP_up hjn x
    have c2 := aP_down hjn x
    have b1 := congrArg (eval x) (pow_deriv1 (X ^ 2 - 1) j)
    have b2 := congrArg (eval x) (pow_deriv2 (X ^ 2 - 1) j)
    simp only [dOp, tP, hc, bP, he, ite_true, xc, yc, zc]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_one, derivative_X_pow, eval_add, eval_mul, eval_sub, eval_pow,
      eval_X, eval_one, eval_natCast, eval_C, eval_zero, eval_ofNat] at b1 b2 ⊢
    have key := core_int (x := x) (j := j) (a := m - 1 - j) (c := n - 1 - j) (b := (x ^ 2 - 1) ^ j) hx hjj
      (by rw [b1]; norm_num) (by rw [b2]; norm_num) a0 c0
    rw [down_term (z := ((m : ℚ) + j) * (n + j) / (2 * j * (2 * j + 1))) hx rfl a2 c2 (fun h => by field_simp) (fun h => by positivity)] at key
    rw [show ((2 * n : ℕ) : ℚ) / 2 = n by push_cast; ring]
    rw [a1, c1] at key ⊢
    linear_combination key
  · have hx1 : x - 1 ≠ 0 := by intro h; apply hx; linear_combination (x + 1) * h
    have hx2 : x + 1 ≠ 0 := by intro h; apply hx; linear_combination (x - 1) * h
    have hc : ∀ i, cP dn i = gC i (dn / 2) := by intro i; simp [cP, he]
    have hN : ((dn : ℚ) - 1) / 2 = ((dn / 2 : ℕ) : ℚ) := by
      have : dn = 2 * (dn / 2) + 1 := by have := Nat.not_even_iff_odd.mp he; obtain ⟨k, rfl⟩ := this; omega
      have h2 : (dn : ℚ) = 2 * ((dn / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast this
      rw [h2]; ring
    have hN' : (dn : ℚ) / 2 = ((dn / 2 : ℕ) : ℚ) + 1 / 2 := by rw [← hN]; ring
    have c0 := congrArg (eval x) (gC_ode j (dn / 2))
    have c1 := congrArg (eval x) (gC_up j (dn / 2))
    have c2 : (1 : ℚ) * ((1 - x) * (derivative (gC j (dn / 2))).eval x - (j + 1 / 2) * (gC j (dn / 2)).eval x) =
        -(j + 1 / 2 + ((dn / 2 : ℕ) : ℚ)) * (if j = 0 then 0 else (gC (j - 1) (dn / 2)).eval x) + (if j = 0 then
          (1 - x) * (derivative (gC j (dn / 2))).eval x - (j + 1 / 2) * (gC j (dn / 2)).eval x else 0) := by
      rcases j with _ | i
      · simp
      · have h := congrArg (eval x) (gC_down i (dn / 2))
        simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_X, eval_one, eval_natCast, eval_C] at h
        simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
        push_cast
        linear_combination h
    have b1 := congrArg (eval x) (pow_deriv1 (X - 1) j)
    have b2 := congrArg (eval x) (pow_deriv2 (X - 1) j)
    simp only [dOp, tP, hc, bP, he, ite_false, xc, yc, zc]
    simp only [derivative_mul, derivative_add, derivative_sub, derivative_one, derivative_X, eval_add, eval_mul, eval_sub, eval_pow,
      eval_X, eval_one, eval_natCast, eval_C, eval_zero, eval_ofNat] at b1 b2 c0 c1 ⊢
    have key := core_half (x := x) (j := j) (a := m - 1 - j) (c := ((dn / 2 : ℕ) : ℚ)) (b := (x - 1) ^ j) hx1 hx2 hjj
      (by rw [b1]; norm_num) (by rw [b2]; norm_num) a0 c0
    have h3 : 2 * (j : ℚ) / (2 * j + 1) * ((x - 1) ^ j / (x - 1)) * (((1 - x ^ 2) * (derivative (aP m j)).eval x -
        (2 * j + 1) * x * (aP m j).eval x) * ((1 - x) * (derivative (gC j (dn / 2))).eval x - (j + 1 / 2) * (gC j (dn / 2)).eval x)) =
        (if j = 0 then 0 else ((m : ℚ) + j) * (j + 1 / 2 + ((dn / 2 : ℕ) : ℚ)) / (2 * j + 1)) *
          ((x - 1) ^ (j - 1) * ((aP m (j - 1)).eval x * (gC (j - 1) (dn / 2)).eval x)) := by
      by_cases h0 : j = 0
      · subst h0; simp
      · exact down_term (y := 1) (nn := (j : ℚ) + 1 / 2 + ((dn / 2 : ℕ) : ℚ)) hx1 rfl a2 (by rw [c2]; simp [h0]) (fun h => by ring) (fun h => one_ne_zero)
    rw [h3] at key
    rw [hN, hN']
    rw [c1, a1] at key
    rw [a1]
    linear_combination key

end ZeroWaves
