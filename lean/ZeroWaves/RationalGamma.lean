/-
The polynomial on the diagonal for one source solution, and its differential equation.
-/
import ZeroWaves.RationalCorner

namespace ZeroWaves

open Polynomial

/-- The leading coefficient of the first polynomial. -/
noncomputable def aL (m j : ℕ) : ℚ := (aP m j).coeff (m - 1 - j)

/-- The piece on the diagonal for the separation constant `j + 1/2`. -/
noncomputable def gP (m dn j : ℕ) : ℚ[X] :=
  C (aL m j) * (if Even dn then (X ^ 2 - 1) ^ (m + j) * hP (dn / 2 - 1 - j) (cP dn j)
    else (X - 1) ^ (m + j) * (X + 1) ^ (m - 1 - j) * hP (dn / 2) (cP dn j))

/-- The operator on the diagonal. -/
noncomputable def lOp (m dn : ℕ) (F : ℚ[X]) : ℚ[X] :=
  X * (X ^ 2 - 1) * derivative (derivative F) + (C (3 - 2 * (m : ℚ) - dn) * X ^ 2 + C ((dn : ℚ) - 1)) * derivative F +
    C (((m : ℚ) + dn / 2 - 1) ^ 2) * X * F

lemma aL_up {m j : ℕ} (hj : j + 1 < m) : aL m j = 2 * (j + 1) * aL m (j + 1) := by
  obtain ⟨k, hk⟩ : ∃ k, m - 1 - j = k + 1 := ⟨m - 2 - j, by omega⟩
  rw [aL, aL, aP, aP, hk, show m - 1 - (j + 1) = k by omega, gA_lead]

lemma aL_ne (m j : ℕ) : aL m j ≠ 0 := (gA_natDegree j _).2.ne'

lemma poly_ext_off' {p q : ℚ[X]} (h : ∀ x : ℚ, x ≠ 0 → x ^ 2 - 1 ≠ 0 → p.eval x = q.eval x) : p = q := by
  apply mul_left_cancel₀ (X_ne_zero (R := ℚ))
  apply poly_ext_off
  intro x hx
  by_cases h0 : x = 0
  · simp [h0]
  · simp [h x h0 hx]

lemma pow_vals (c : ℚ) (M : ℕ) {x : ℚ} (hx : x - c ≠ 0) : (derivative ((X - C c) ^ M)).eval x = (x - c) ^ M * (M / (x - c)) ∧
    (derivative (derivative ((X - C c) ^ M))).eval x = (x - c) ^ M * ((M / (x - c)) ^ 2 - M / (x - c) ^ 2) := by
  have b1 := congrArg (eval x) (pow_deriv1 (X - C c) M)
  have b2 := congrArg (eval x) (pow_deriv2 (X - C c) M)
  simp only [derivative_sub, derivative_X, derivative_C, sub_zero, derivative_one, eval_mul, eval_sub, eval_pow, eval_X, eval_one,
    eval_natCast, eval_C, mul_one, mul_zero, zero_mul, add_zero] at b1 b2
  have h1 : (derivative ((X - C c) ^ M)).eval x = (x - c) ^ M * (M / (x - c)) := by
    apply mul_left_cancel₀ hx; rw [b1]; field_simp
  refine ⟨h1, ?_⟩
  apply mul_left_cancel₀ hx; rw [b2, h1]; field_simp

lemma cP_natDegree (dn j : ℕ) : (cP dn j).natDegree ≤ (if Even dn then dn / 2 - 1 - j else dn / 2) := by
  unfold cP; split_ifs
  · exact (gA_natDegree _ _).1
  · exact (gC_natDegree _ _).1

lemma lOp_eval_mul (m dn : ℕ) (a : ℚ) (B G : ℚ[X]) (x : ℚ) : (lOp m dn (C a * (B * G))).eval x =
    a * (x * (x ^ 2 - 1) * ((derivative (derivative B)).eval x * G.eval x + 2 * (derivative B).eval x * (derivative G).eval x +
      B.eval x * (derivative (derivative G)).eval x) + ((3 - 2 * (m : ℚ) - dn) * x ^ 2 + dn - 1) *
      ((derivative B).eval x * G.eval x + B.eval x * (derivative G).eval x) + ((m : ℚ) + dn / 2 - 1) ^ 2 * x * (B.eval x * G.eval x)) := by
  simp only [lOp, derivative_C, zero_mul, zero_add, derivative_mul, derivative_add, eval_add, eval_mul, eval_sub, eval_pow,
    eval_X, eval_one, eval_C]
  ring

lemma gP_tri_int {m n j : ℕ} (hi : m ≤ n) (hj : j < m) :
    lOp m (2 * n) (gP m (2 * n) j) = X * (C (xc m (2 * n) j) * gP m (2 * n) (j + 1) + C (yc m (2 * n) j) * gP m (2 * n) j +
      C (zc m (2 * n) j) * gP m (2 * n) (j - 1)) := by
  apply poly_ext_off'
  intro x h0 hx
  have he : Even (2 * n) := ⟨n, by ring⟩
  have hjn : j < n := by omega
  have hjj : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have h2x : (2 * x) ≠ 0 := by positivity
  have hc : ∀ i, cP (2 * n) i = aP n i := by intro i; simp [cP, aP, he]
  have hdeg : ∀ i, (aP n i).natDegree ≤ n - 1 - i := fun i => (gA_natDegree _ _).1
  have hk : ((n - 1 - j : ℕ) : ℚ) = n - 1 - j := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  simp only [gP, he, ite_true, hc, show 2 * n / 2 = n by omega]
  rw [lOp_eval_mul]
  set Z : ℚ := (1 + x ^ 2) / (2 * x) with hZ
  obtain ⟨g1, g2⟩ := hP_data (hdeg j) h0
  rw [hk, ← hZ] at g1 g2
  have b1 := congrArg (eval x) (pow_deriv1 (X ^ 2 - 1) (m + j))
  have b2 := congrArg (eval x) (pow_deriv2 (X ^ 2 - 1) (m + j))
  simp only [derivative_mul, derivative_sub, derivative_one, derivative_X_pow, derivative_C, derivative_zero, eval_add,
    eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_C, eval_zero] at b1 b2
  have key := diag_int (x := x) (j := j) (m := m) (n := n) (b := (x ^ 2 - 1) ^ (m + j)) h0 hx hjj hZ
      (by rw [b1]; push_cast; ring) (by rw [b2]; push_cast; ring) g1 g2 (aP_ode hjn Z)
  have t1 : aL m j * ((2 * (j : ℚ) + 2) / (2 * j + 1) * (m - 1 - j) * ((x ^ 2 - 1) * (x ^ 2 - 1) ^ (m + j)) * ((2 * x) ^ (n - 1 - j) / (2 * x)) *
      (derivative (aP n j)).eval Z) = xc m (2 * n) j * (aL m (j + 1) * ((x ^ 2 - 1) ^ (m + (j + 1)) * (hP (n - 1 - (j + 1)) (aP n (j + 1))).eval x)) := by
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · rw [aL_up h, aP_up hjn, hP_eval (hdeg _) h0, ← hZ, show n - 1 - j = n - 1 - (j + 1) + 1 by omega, pow_succ (2 * x)]
      simp only [xc, he, ite_true]
      push_cast
      field_simp
      ring
    · have : (m : ℚ) = j + 1 := by exact_mod_cast (show m = j + 1 by omega)
      simp only [xc, he, ite_true, this]; ring
  have t3 : -(aL m j * (2 * (j : ℚ) / (2 * j + 1) * (m + j) * ((x ^ 2 - 1) ^ (m + j) / (x ^ 2 - 1)) * ((2 * x) ^ (n - 1 - j) * (2 * x)) *
      ((1 - Z ^ 2) * (derivative (aP n j)).eval Z - (2 * j + 1) * Z * (aP n j).eval Z))) =
      zc m (2 * n) j * (aL m (j - 1) * ((x ^ 2 - 1) ^ (m + (j - 1)) * (hP (n - 1 - (j - 1)) (aP n (j - 1))).eval x)) := by
    rcases j with _ | j
    · simp [zc]
    · have d := aP_down hjn Z
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel] at d ⊢
      rw [aL_up hj, hP_eval (hdeg _) h0, ← hZ, show n - 1 - j = n - 1 - (j + 1) + 1 by omega, pow_succ (2 * x), ← add_assoc, pow_succ (x ^ 2 - 1)]
      simp only [zc, he, ite_true, Nat.succ_ne_zero, ite_false]
      push_cast at d ⊢
      have hj1 : ((j : ℚ) + 1) ≠ 0 := by positivity
      have hj2 : (2 * ((j : ℚ) + 1) + 1) ≠ 0 := by positivity
      have d' := (eq_div_iff (mul_ne_zero two_ne_zero hj1)).mpr ((mul_comm _ _).trans d)
      rw [d']
      field_simp
  rw [hP_eval (hdeg j) h0, ← hZ]
  simp only [eval_mul, eval_add, eval_X, eval_C, eval_pow, eval_sub, eval_one]
  rw [← t1, ← t3, hP_eval (hdeg j) h0, ← hZ]
  simp only [yc]
  push_cast at key ⊢
  linear_combination aL m j * key

lemma gP_tri_half {m dn j : ℕ} (he : ¬Even dn) (hj : j < m) :
    lOp m dn (gP m dn j) = X * (C (xc m dn j) * gP m dn (j + 1) + C (yc m dn j) * gP m dn j +
      C (zc m dn j) * gP m dn (j - 1)) := by
  apply poly_ext_off'
  intro x h0 hx
  have hx1 : x - 1 ≠ 0 := by intro h; apply hx; linear_combination (x + 1) * h
  have hx2 : x + 1 ≠ 0 := by intro h; apply hx; linear_combination (x - 1) * h
  have hjj : (2 * (j : ℚ) + 1) ≠ 0 := by positivity
  have h2x : (2 * x) ≠ 0 := by positivity
  have hc : ∀ i, cP dn i = gC i (dn / 2) := by intro i; simp [cP, he]
  have hdeg : ∀ i, (gC i (dn / 2)).natDegree ≤ dn / 2 := fun i => (gC_natDegree _ _).1
  have hN' : (dn : ℚ) = 2 * ((dn / 2 : ℕ) : ℚ) + 1 := by
    have : dn = 2 * (dn / 2) + 1 := by have := Nat.not_even_iff_odd.mp he; obtain ⟨k, rfl⟩ := this; omega
    exact_mod_cast this
  have hk : ((m - 1 - j : ℕ) : ℚ) = m - 1 - j := by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  simp only [gP, he, ite_false, hc]
  rw [lOp_eval_mul]
  set Z : ℚ := (1 + x ^ 2) / (2 * x) with hZ
  set N := dn / 2 with hN
  obtain ⟨g1, g2⟩ := hP_data (hdeg j) h0
  rw [← hZ] at g1 g2
  obtain ⟨u1, u2⟩ := pow_vals 1 (m + j) hx1
  obtain ⟨v1, v2⟩ := pow_vals (-1) (m - 1 - j) (x := x) (by simpa using hx2)
  simp only [C_neg, C_1, sub_neg_eq_add] at u1 u2 v1 v2
  rw [hk] at v1 v2
  push_cast at u1 u2
  have c0 := congrArg (eval Z) (gC_ode j N)
  have c1 := congrArg (eval Z) (gC_up j N)
  simp only [eval_add, eval_mul, eval_sub, eval_pow, eval_X, eval_one, eval_natCast, eval_C, eval_zero, eval_ofNat] at c0 c1
  have key := diag_half (x := x) (j := j) (m := m) (N := N) (b := (x - 1) ^ (m + j) * (x + 1) ^ (m - 1 - j)) h0 hx1 hx2 hjj hZ rfl rfl g1 g2 c0
  have t1 : aL m j * ((2 * (j : ℚ) + 2) / (2 * j + 1) * (m - 1 - j) * ((x - 1) ^ (m + j) * (x + 1) ^ (m - 1 - j) * (x - 1) / (x + 1)) * (2 * x) ^ N *
      ((1 + Z) * (derivative (gC j N)).eval Z - (j + 1 / 2) * (gC j N).eval Z)) =
      xc m dn j * (aL m (j + 1) * ((x - 1) ^ (m + (j + 1)) * (x + 1) ^ (m - 1 - (j + 1)) * (hP N (gC (j + 1) N)).eval x)) := by
    rcases Nat.lt_or_ge (j + 1) m with h | h
    · rw [aL_up h, c1, hP_eval (hdeg _) h0, ← hZ, show m - 1 - j = m - 1 - (j + 1) + 1 by omega, pow_succ (x + 1), ← add_assoc, pow_succ (x - 1)]
      simp only [xc, he, ite_false, hN']
      field_simp
      ring
    · have : (m : ℚ) = j + 1 := by exact_mod_cast (show m = j + 1 by omega)
      simp only [xc, he, ite_false, this]; ring
  have t3 : -(aL m j * (2 * (j : ℚ) / (2 * j + 1) * (m + j) * ((x - 1) ^ (m + j) * (x + 1) ^ (m - 1 - j) * (x + 1) / (x - 1)) * (2 * x) ^ N *
      ((1 - Z) * (derivative (gC j N)).eval Z - (j + 1 / 2) * (gC j N).eval Z))) =
      zc m dn j * (aL m (j - 1) * ((x - 1) ^ (m + (j - 1)) * (x + 1) ^ (m - 1 - (j - 1)) * (hP N (gC (j - 1) N)).eval x)) := by
    rcases j with _ | j
    · simp [zc]
    · have d := congrArg (eval Z) (gC_down j N)
      simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_X, eval_one, eval_natCast, eval_C] at d
      rw [Nat.add_sub_cancel, aL_up hj, hP_eval (hdeg _) h0, ← hZ, show m - 1 - j = m - 1 - (j + 1) + 1 by omega, pow_succ (x + 1), ← add_assoc,
        pow_succ (x - 1)]
      simp only [zc, he, Nat.succ_ne_zero, ite_false, hN']
      push_cast at d ⊢
      have hj2 : (2 * ((j : ℚ) + 1) + 1) ≠ 0 := by positivity
      rw [show (1 - Z) * (derivative (gC (j + 1) N)).eval Z - ((j : ℚ) + 1 + 1 / 2) * (gC (j + 1) N).eval Z =
        -((j : ℚ) + 1 + 1 / 2 + N) * (gC j N).eval Z by linear_combination d]
      field_simp
      ring
  rw [hP_eval (hdeg j) h0, ← hZ]
  simp only [derivative_mul, derivative_add, eval_mul, eval_add, eval_X, eval_C, eval_pow, eval_sub, eval_one]
  rw [← t1, ← t3, hP_eval (hdeg j) h0, ← hZ, u1, u2, v1, v2]
  simp only [yc, hN']
  linear_combination aL m j * key

end ZeroWaves
