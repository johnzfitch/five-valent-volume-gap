/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the kernel of the integral transform that exchanges `v` and `k`, and the
algebraic identities behind it. `x = e^w`, `y = e^(w + iθ)`.
-/
import HearingSpins.PermTrace

namespace HearingSpins.Perm

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

/-! ### Rational functions -/

/-- `coth (w / 2)`, `tanh (w / 2)`, `sinh w`, `coth w` for `x = e^w`. -/
noncomputable def ch (x : ℂ) : ℂ := (x + 1) / (x - 1)
noncomputable def th (x : ℂ) : ℂ := (x - 1) / (x + 1)
noncomputable def sh (x : ℂ) : ℂ := (x - x⁻¹) / 2
noncomputable def ct (z : ℂ) : ℂ := (z + 1) / (z - 1)

/-- Their derivatives with respect to `w`. -/
noncomputable def ch' (x : ℂ) : ℂ := -2 * x / (x - 1) ^ 2
noncomputable def th' (x : ℂ) : ℂ := 2 * x / (x + 1) ^ 2
noncomputable def sh' (x : ℂ) : ℂ := (x + x⁻¹) / 2

/-- The logarithmic derivative of the kernel in `w`, its derivative, and the parts of the derivatives in `θ`. -/
noncomputable def la (a b s t x y : ℂ) : ℂ :=
  (-s / 2 - a) * ch x + (-s / 2 - b) * th x + t * sh x + a * ch y + b * th y - t * sh y + ct (y ^ 2) + (s - 1) * ct (x * y)
noncomputable def la' (a b s t x y : ℂ) : ℂ :=
  (-s / 2 - a) * ch' x + (-s / 2 - b) * th' x + t * sh' x + a * ch' y + b * th' y - t * sh' y + 2 * ch' (y ^ 2) + (s - 1) * (2 * ch' (x * y))
noncomputable def l2 (a b s t x y : ℂ) : ℂ := a * ch y + b * th y - t * sh y + ct (y ^ 2) + (s - 1) / 2 * ct (x * y)

/-- `la = (y - x) nu`, and `y ∂_y nu`. -/
noncomputable def nu (a b s t x y : ℂ) : ℂ :=
  -2 * a / ((y - 1) * (x - 1)) + 2 * b / ((y + 1) * (x + 1)) - t / 2 * (1 + (x * y)⁻¹) - 2 * (x + y) / ((y ^ 2 - 1) * (x ^ 2 - 1)) -
    2 * (s - 1) * x / ((x * y - 1) * (x ^ 2 - 1))
noncomputable def nu' (a b s t x y : ℂ) : ℂ :=
  2 * a * y / ((y - 1) ^ 2 * (x - 1)) - 2 * b * y / ((y + 1) ^ 2 * (x + 1)) + t / 2 * (x * y)⁻¹ +
    2 * y * (y ^ 2 + 2 * x * y + 1) / ((y ^ 2 - 1) ^ 2 * (x ^ 2 - 1)) + 2 * (s - 1) * x * (x * y) / ((x * y - 1) ^ 2 * (x ^ 2 - 1))

/-- The coefficient in the variable `x`. -/
noncomputable def qx (u v k t x : ℂ) : ℂ :=
  k * t * ((x + x⁻¹) / 2) + t ^ 2 * ((x + x⁻¹) / 2) ^ 2 + ((u + v) ^ 2 - 1) * x / (4 * (x - 1) ^ 2) - ((u - v) ^ 2 - 1) * x / (4 * (x + 1) ^ 2)

variable {a b s t x y : ℂ}

theorem la_eq (hx : x ≠ 0) (hy : y ≠ 0) (h1 : x - 1 ≠ 0) (h2 : x + 1 ≠ 0) (h3 : y - 1 ≠ 0) (h4 : y + 1 ≠ 0) (h5 : x * y - 1 ≠ 0) :
    la a b s t x y = (y - x) * nu a b s t x y := by
  have h6 : x ^ 2 - 1 ≠ 0 := by rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; exact mul_ne_zero h1 h2
  have h7 : y ^ 2 - 1 ≠ 0 := by rw [show y ^ 2 - 1 = (y - 1) * (y + 1) by ring]; exact mul_ne_zero h3 h4
  have e1 : ch y - ch x = (y - x) * (-2 / ((y - 1) * (x - 1))) := by unfold ch; field_simp; ring
  have e2 : th y - th x = (y - x) * (2 / ((y + 1) * (x + 1))) := by unfold th; field_simp; ring
  have e3 : sh y - sh x = (y - x) * ((1 + (x * y)⁻¹) / 2) := by unfold sh; field_simp; ring
  have e4 : ct (y ^ 2) - ct (x ^ 2) = (y - x) * (-2 * (x + y) / ((y ^ 2 - 1) * (x ^ 2 - 1))) := by unfold ct; field_simp; ring
  have e5 : ct (x * y) - ct (x ^ 2) = (y - x) * (-2 * x / ((x * y - 1) * (x ^ 2 - 1))) := by unfold ct; field_simp; ring
  have e6 : ch x + th x = 2 * ct (x ^ 2) := by
    unfold ch th ct; rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; field_simp; ring
  unfold la nu
  linear_combination a * e1 + b * e2 - t * e3 + e4 + (s - 1) * e5 - s / 2 * e6

/-- The identity that makes the integrand a derivative in `θ`. -/
theorem kernel_id {u v k : ℂ} (ha : a = -1 / 4 - (u + v) / 4) (hb : b = -1 / 4 + (u - v) / 4) (hs : s = (v - k) / 2)
    (hx : x ≠ 0) (hy : y ≠ 0) (h1 : x - 1 ≠ 0) (h2 : x + 1 ≠ 0) (h3 : y - 1 ≠ 0) (h4 : y + 1 ≠ 0) (h5 : x * y - 1 ≠ 0) :
    la a b s t x y ^ 2 + la' a b s t x y + qx u v k t y - qx u k v t x =
      s * (y + x) * nu a b s t x y + (y - x) * (nu a b s t x y + 2 * nu' a b s t x y + 2 * nu a b s t x y * l2 a b s t x y) := by
  have h6 : x ^ 2 - 1 ≠ 0 := by rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring]; exact mul_ne_zero h1 h2
  have h7 : y ^ 2 - 1 ≠ 0 := by rw [show y ^ 2 - 1 = (y - 1) * (y + 1) by ring]; exact mul_ne_zero h3 h4
  have hv : v = -2 * a - 2 * b - 1 := by rw [ha, hb]; ring
  have hu : u = 2 * b - 2 * a := by rw [ha, hb]; ring
  have hk : k = -2 * a - 2 * b - 1 - 2 * s := by rw [hs, ← hv]; ring
  clear ha hb hs
  subst hk hv hu
  unfold la la' l2 nu nu' qx ch th sh ct ch' th' sh'
  rw [show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, show y ^ 2 - 1 = (y - 1) * (y + 1) by ring]
  field_simp
  ring

end HearingSpins.Perm
