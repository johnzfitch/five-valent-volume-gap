/-
"Two Reflections at Fixed Common Spin", the left problem in a rational gauge.

The sites are `(ℓ, t)` with `ℓ = i` integral and `t = β + k`, where `β = 0` or `1 / 2`. The real eigenvector of the paper is
`f = i^w ((J+d)! (J-d)! (u+J+1)! / (u-J)! (ℓ+m)! / (ℓ-m)! (2ℓ+1) (t+n)! / (t-n)! (2t+1))^{1/2} g`, `u = ℓ + t`, `d = ℓ - t`, `w = u - J`.
In this gauge the two commuting operators `opM` (eigenvalue `2 r x`, `x = ip`) and `opC` (eigenvalue `r² + x²`), the raising operator
`J → J + 1` and the shift `(m, n) → (m + 1, n + 1)` have rational coefficients. The raising operator does not contain `J`, the shift does not
contain `m` and `n`. The numbers `m` and `n` may have either sign.

The four theorems hold at every site and for every function on the grid. The boundary of the grid is treated in `LeftEdge.lean`.
-/
import TwoReflections.LeftCoeffShift
import TwoReflections.LeftCoeffHalf

namespace TwoReflections.Left

/-- Functions on the sites `(i, β + k)`. -/
abbrev Fun : Type := ℤ → ℤ → ℂ

/-- The first commuting operator: twice the mixed Casimir operator `L · K`. -/
noncomputable def opM (β J m n : ℂ) (g : Fun) : Fun := fun i k =>
  mW J m i (β + k) * g (i - 1) k + mE J m i (β + k) * g (i + 1) k + mS J n i (β + k) * g i (k - 1) + mN J n i (β + k) * g i (k + 1)

/-- The second commuting operator: the Casimir operator `K² - L²`, up to a constant. -/
noncomputable def opC (β J m n : ℂ) (g : Fun) : Fun := fun i k =>
  c0 J m n i (β + k) * g i k + cSW J m n i (β + k) * g (i - 1) (k - 1) + cNE J m n i (β + k) * g (i + 1) (k + 1) +
    cNW J m n i (β + k) * g (i - 1) (k + 1) + cSE J m n i (β + k) * g (i + 1) (k - 1)

/-- The raising operator from the common spin `J` to `J + 1`. -/
noncomputable def raise (β m n : ℂ) (g : Fun) : Fun := fun i k =>
  rW m i * g (i - 1) k + rE m i * g (i + 1) k + rS n (β + k) * g i (k - 1) + rN n (β + k) * g i (k + 1)

/-- The shift from `(m, n)` to `(m + 1, n + 1)`. -/
noncomputable def shift (β J : ℂ) (g : Fun) : Fun := fun i k =>
  2 * g i k + sSW J i (β + k) * g (i - 1) (k - 1) + sNE J i (β + k) * g (i + 1) (k + 1) +
    sNW J i (β + k) * g (i - 1) (k + 1) + sSE J i (β + k) * g (i + 1) (k - 1)

lemma odd_ne (i : ℤ) : 2 * (i : ℂ) + 1 ≠ 0 := by
  exact_mod_cast (by omega : 2 * i + 1 ≠ 0)

lemma odd_ne_sub (i : ℤ) : 2 * (i : ℂ) - 1 ≠ 0 := by
  exact_mod_cast (by omega : 2 * i - 1 ≠ 0)

lemma odd_ne_add (i : ℤ) : 2 * (i : ℂ) + 3 ≠ 0 := by
  exact_mod_cast (by omega : 2 * i + 3 ≠ 0)

variable (β J m n : ℂ) (g : Fun) (i k : ℤ)

/-- The raising operator commutes with `opM`. -/
theorem raise_opM (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    opM β (J + 1) m n (raise β m n g) i k = raise β m n (opM β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  simp only [opM, raise, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) k * raise_M_mz20 J m l0 t0 l1 +
    g (i - 1) (k - 1) * raise_M_mm11 J m n l0 t0 l1 t1 +
    g (i - 1) (k + 1) * raise_M_mp11 J m n l0 t0 l1 t2 +
    g i (k - 1 - 1) * raise_M_zm02 J n l0 t0 t1 +
    g i k * raise_M_zz00 J m n l0 t0 l1 l2 t1 t2 +
    g i (k + 1 + 1) * raise_M_zp02 J n l0 t0 t2 +
    g (i + 1) (k - 1) * raise_M_pm11 J m n l0 t0 l2 t1 +
    g (i + 1) (k + 1) * raise_M_pp11 J m n l0 t0 l2 t2 +
    g (i + 1 + 1) k * raise_M_pz20 J m l0 t0 l2

/-- The raising operator commutes with `opC`. -/
theorem raise_opC (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    opC β (J + 1) m n (raise β m n g) i k = raise β m n (opC β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  simp only [opC, raise, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) (k - 1) * raise_C_mm21 J m n l0 t0 l1 +
    g (i - 1 - 1) (k + 1) * raise_C_mp21 J m n l0 t0 l1 +
    g (i - 1) (k - 1 - 1) * raise_C_mm12 J m n l0 t0 t1 +
    g (i - 1) k * raise_C_mz10 J m n l0 t0 l1 t1 t2 +
    g (i - 1) (k + 1 + 1) * raise_C_mp12 J m n l0 t0 t2 +
    g i (k - 1) * raise_C_zm01 J m n l0 t0 l1 l2 t1 +
    g i (k + 1) * raise_C_zp01 J m n l0 t0 l1 l2 t2 +
    g (i + 1) (k - 1 - 1) * raise_C_pm12 J m n l0 t0 t1 +
    g (i + 1) k * raise_C_pz10 J m n l0 t0 l2 t1 t2 +
    g (i + 1) (k + 1 + 1) * raise_C_pp12 J m n l0 t0 t2 +
    g (i + 1 + 1) (k - 1) * raise_C_pm21 J m n l0 t0 l2 +
    g (i + 1 + 1) (k + 1) * raise_C_pp21 J m n l0 t0 l2

/-- The shift commutes with `opM`. -/
theorem shift_opM (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    opM β J (m + 1) (n + 1) (shift β J g) i k = shift β J (opM β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  simp only [opM, shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) (k - 1) * shift_M_mm21 J m l0 t0 l1 t1 +
    g (i - 1 - 1) (k + 1) * shift_M_mp21 J m l0 t0 l1 t2 +
    g (i - 1) (k - 1 - 1) * shift_M_mm12 J n l0 t0 l1 t1 +
    g (i - 1) k * shift_M_mz10 J m n l0 t0 l1 t1 t2 +
    g (i - 1) (k + 1 + 1) * shift_M_mp12 J n l0 t0 l1 t2 +
    g i (k - 1) * shift_M_zm01 J m n l0 t0 l1 l2 t1 +
    g i (k + 1) * shift_M_zp01 J m n l0 t0 l1 l2 t2 +
    g (i + 1) (k - 1 - 1) * shift_M_pm12 J n l0 t0 l2 t1 +
    g (i + 1) k * shift_M_pz10 J m n l0 t0 l2 t1 t2 +
    g (i + 1) (k + 1 + 1) * shift_M_pp12 J n l0 t0 l2 t2 +
    g (i + 1 + 1) (k - 1) * shift_M_pm21 J m l0 t0 l2 t1 +
    g (i + 1 + 1) (k + 1) * shift_M_pp21 J m l0 t0 l2 t2

/-- The shift commutes with `opC`. -/
theorem shift_opC (t0 : 2 * (β + k) + 1 ≠ 0) (t1 : 2 * (β + k) - 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) :
    opC β J (m + 1) (n + 1) (shift β J g) i k = shift β J (opC β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  simp only [opC, shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc]
  linear_combination g (i - 1 - 1) (k - 1 - 1) * shift_C_mm22 J m n l0 t0 l1 t1 +
    g (i - 1 - 1) k * shift_C_mz20 J m n l0 t0 l1 t1 t2 +
    g (i - 1 - 1) (k + 1 + 1) * shift_C_mp22 J m n l0 t0 l1 t2 +
    g (i - 1) (k - 1) * shift_C_mm11 J m n l0 t0 l1 t1 +
    g (i - 1) (k + 1) * shift_C_mp11 J m n l0 t0 l1 t2 +
    g i (k - 1 - 1) * shift_C_zm02 J m n l0 t0 l1 l2 t1 +
    g i k * shift_C_zz00 J m n l0 t0 l1 l2 t1 t2 +
    g i (k + 1 + 1) * shift_C_zp02 J m n l0 t0 l1 l2 t2 +
    g (i + 1) (k - 1) * shift_C_pm11 J m n l0 t0 l2 t1 +
    g (i + 1) (k + 1) * shift_C_pp11 J m n l0 t0 l2 t2 +
    g (i + 1 + 1) (k - 1 - 1) * shift_C_pm22 J m n l0 t0 l2 t1 +
    g (i + 1 + 1) k * shift_C_pz20 J m n l0 t0 l2 t1 t2 +
    g (i + 1 + 1) (k + 1 + 1) * shift_C_pp22 J m n l0 t0 l2 t2

/-- The same in the row `t = n = 1 / 2`. -/
theorem raise_M_half (hk : β + k = 1 / 2) :
    opM β (J + 1) m (1 / 2) (raise β m (1 / 2) g) i k = raise β m (1 / 2) (opM β J m (1 / 2) g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have t0 : 2 * (1 / 2 : ℂ) + 1 ≠ 0 := by norm_num
  have t2 : 2 * (1 / 2 : ℂ) + 3 ≠ 0 := by norm_num
  simp only [opM, raise, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, hk]
  linear_combination g (i - 1 - 1) k * raise_M_mz20 J m l0 t0 l1 +
    g (i - 1) (k - 1) * raise_M_mm11_half J m l0 l1 +
    g (i - 1) (k + 1) * raise_M_mp11 J m (1 / 2) l0 t0 l1 t2 +
    g i (k - 1 - 1) * raise_M_zm02_half J l0 +
    g i k * raise_M_zz00_half J m l0 l1 l2 +
    g i (k + 1 + 1) * raise_M_zp02 J (1 / 2) l0 t0 t2 +
    g (i + 1) (k - 1) * raise_M_pm11_half J m l0 l2 +
    g (i + 1) (k + 1) * raise_M_pp11 J m (1 / 2) l0 t0 l2 t2 +
    g (i + 1 + 1) k * raise_M_pz20 J m l0 t0 l2

/-- The same in the row `t = n = 1 / 2`. -/
theorem raise_C_half (hk : β + k = 1 / 2) :
    opC β (J + 1) m (1 / 2) (raise β m (1 / 2) g) i k = raise β m (1 / 2) (opC β J m (1 / 2) g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have t0 : 2 * (1 / 2 : ℂ) + 1 ≠ 0 := by norm_num
  have t2 : 2 * (1 / 2 : ℂ) + 3 ≠ 0 := by norm_num
  simp only [opC, raise, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, hk]
  linear_combination g (i - 1 - 1) (k - 1) * raise_C_mm21 J m (1 / 2) l0 t0 l1 +
    g (i - 1 - 1) (k + 1) * raise_C_mp21 J m (1 / 2) l0 t0 l1 +
    g (i - 1) (k - 1 - 1) * raise_C_mm12_half J m l0 +
    g (i - 1) k * raise_C_mz10_half J m l0 l1 +
    g (i - 1) (k + 1 + 1) * raise_C_mp12 J m (1 / 2) l0 t0 t2 +
    g i (k - 1) * raise_C_zm01_half J m l0 l1 l2 +
    g i (k + 1) * raise_C_zp01 J m (1 / 2) l0 t0 l1 l2 t2 +
    g (i + 1) (k - 1 - 1) * raise_C_pm12_half J m l0 +
    g (i + 1) k * raise_C_pz10_half J m l0 l2 +
    g (i + 1) (k + 1 + 1) * raise_C_pp12 J m (1 / 2) l0 t0 t2 +
    g (i + 1 + 1) (k - 1) * raise_C_pm21 J m (1 / 2) l0 t0 l2 +
    g (i + 1 + 1) (k + 1) * raise_C_pp21 J m (1 / 2) l0 t0 l2

/-- The same without the condition on the row `t - 1`, if the rows through `t` vanish. -/
theorem shift_M_first (t0 : 2 * (β + k) + 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) (hg : ∀ i j, j ≤ k → g i j = 0) :
    opM β J (m + 1) (n + 1) (shift β J g) i k = shift β J (opM β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have e0 : ∀ i, g i k = 0 := fun i => hg i k le_rfl
  have e1 : ∀ i, g i (k - 1) = 0 := fun i => hg i _ (by omega)
  have e2 : ∀ i, g i (k - 1 - 1) = 0 := fun i => hg i _ (by omega)
  simp only [opM, shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, e0, e1, e2,
    mul_zero, add_zero, zero_add]
  linear_combination g (i - 1 - 1) (k + 1) * shift_M_mp21 J m l0 t0 l1 t2 +
    g (i - 1) (k + 1 + 1) * shift_M_mp12 J n l0 t0 l1 t2 +
    g i (k + 1) * shift_M_zp01 J m n l0 t0 l1 l2 t2 +
    g (i + 1) (k + 1 + 1) * shift_M_pp12 J n l0 t0 l2 t2 +
    g (i + 1 + 1) (k + 1) * shift_M_pp21 J m l0 t0 l2 t2

/-- The same without the condition on the row `t - 1`, if the rows through `t` vanish. -/
theorem shift_C_first (t0 : 2 * (β + k) + 1 ≠ 0) (t2 : 2 * (β + k) + 3 ≠ 0) (hg : ∀ i j, j ≤ k → g i j = 0) :
    opC β J (m + 1) (n + 1) (shift β J g) i k = shift β J (opC β J m n g) i k := by
  have l0 := odd_ne i
  have l1 := odd_ne_sub i
  have l2 := odd_ne_add i
  have e0 : ∀ i, g i k = 0 := fun i => hg i k le_rfl
  have e1 : ∀ i, g i (k - 1) = 0 := fun i => hg i _ (by omega)
  have e2 : ∀ i, g i (k - 1 - 1) = 0 := fun i => hg i _ (by omega)
  simp only [opC, shift, Int.cast_sub, Int.cast_add, Int.cast_one, sub_add_cancel, add_sub_cancel_right, ← add_sub_assoc, ← add_assoc, e0, e1, e2,
    mul_zero, add_zero, zero_add]
  linear_combination g (i - 1 - 1) (k + 1 + 1) * shift_C_mp22 J m n l0 t0 l1 t2 +
    g (i - 1) (k + 1) * shift_C_mp11 J m n l0 t0 l1 t2 +
    g i (k + 1 + 1) * shift_C_zp02 J m n l0 t0 l1 l2 t2 +
    g (i + 1) (k + 1) * shift_C_pp11 J m n l0 t0 l2 t2 +
    g (i + 1 + 1) (k + 1 + 1) * shift_C_pp22 J m n l0 t0 l2 t2

end TwoReflections.Left
