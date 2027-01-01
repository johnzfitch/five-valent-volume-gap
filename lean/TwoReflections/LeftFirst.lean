/-
"Two Reflections at Fixed Common Spin", the left problem: the first-order system.

If `opM g = μ g` and `lower' g = L` at a site, the values at the sites east and north of it follow from those at the site and at its neighbours west and
south, without a division by `x`. For `J = r` the source `L` is zero (`East`, `North`). Their
consistency is in `LeftConsistent.lean`.
-/
import TwoReflections.LeftLow

namespace TwoReflections.Left

set_option maxRecDepth 8000

section Forms

variable (J m n x l t : ℂ)

/-- The equation for the value `e` at `(ℓ + 1, t)`, from the values `w`, `s`, `c` at `(ℓ - 1, t)`, `(ℓ, t - 1)`, `(ℓ, t)`. -/
def East (e w s c : ℂ) : Prop :=
  (l + t + J + 1) * ((l + 1 + m) * (J + 1 + (l - t)) * (l + t + J + 2)) * e = (J - (l - t)) * ((l - m) * (J + 1 - (l - t)) * (l + t - J)) * w +
    (2 * l + 1) * ((t - n) * (J + 1 + (l - t)) * (l + t - J)) * s - (2 * l + 1) * (J - (l - t)) * (l + t + J + 1) * x * c

/-- The equation for the value `v` at `(ℓ, t + 1)`. -/
def North (v w s c : ℂ) : Prop :=
  (l + t + J + 1) * ((t + 1 + n) * (J + 1 - (l - t)) * (l + t + J + 2)) * v = (J + (l - t)) * ((t - n) * (J + 1 + (l - t)) * (l + t - J)) * s +
    (2 * t + 1) * ((l - m) * (J + 1 - (l - t)) * (l + t - J)) * w - (2 * t + 1) * (J + (l - t)) * (l + t + J + 1) * x * c

end Forms

variable {J m n x : ℂ}

section Operators

variable {β : ℂ} {g : Fun} {i k : ℤ} {μ L : ℂ}

/-- The value east of a site, with the source of the lowering operator. -/
theorem east_source (t0 : 2 * (β + k) + 1 ≠ 0) (hM : opM β J m n g i k = μ) (hL : lower' β J m n g i k = L) :
    2 * J * ((i + (β + k) + J + 1) * ((i + 1 + m) * (J + 1 + (i - (β + k))) * (i + (β + k) + J + 2))) * g (i + 1) k =
      2 * J * ((J - (i - (β + k))) * ((i - m) * (J + 1 - (i - (β + k))) * (i + (β + k) - J)) * g (i - 1) k +
        (2 * i + 1) * ((β + k - n) * (J + 1 + (i - (β + k))) * (i + (β + k) - J)) * g i (k - 1)) -
        (2 * i + 1) * ((J - (i - (β + k))) * (i + (β + k) + J + 1) * μ - L) := by
  have l0 := odd_ne i
  rw [← hM, ← hL, opM, lower']
  generalize g (i - 1) k = a, g (i + 1) k = b, g i (k - 1) = c, g i (k + 1) = e, β + k = t at *
  simp only [mW, mE, mS, mN, lW, lE, lS, lN]
  field_simp
  ring

/-- The value north of a site, with the source of the lowering operator. -/
theorem north_source (t0 : 2 * (β + k) + 1 ≠ 0) (hM : opM β J m n g i k = μ) (hL : lower' β J m n g i k = L) :
    2 * J * ((i + (β + k) + J + 1) * ((β + k + 1 + n) * (J + 1 - (i - (β + k))) * (i + (β + k) + J + 2))) * g i (k + 1) =
      2 * J * ((J + (i - (β + k))) * ((β + k - n) * (J + 1 + (i - (β + k))) * (i + (β + k) - J)) * g i (k - 1) +
        (2 * (β + k) + 1) * ((i - m) * (J + 1 - (i - (β + k))) * (i + (β + k) - J)) * g (i - 1) k) -
        (2 * (β + k) + 1) * ((J + (i - (β + k))) * (i + (β + k) + J + 1) * μ + L) := by
  have l0 := odd_ne i
  rw [← hM, ← hL, opM, lower']
  generalize g (i - 1) k = a, g (i + 1) k = b, g i (k - 1) = c, g i (k + 1) = e, β + k = t at *
  simp only [mW, mE, mS, mN, lW, lE, lS, lN]
  field_simp
  ring

/-- The first-order system gives the two operators back. -/
theorem of_east_north (t0 : 2 * (β + k) + 1 ≠ 0) (hu : (i : ℂ) + (β + k) + J + 1 ≠ 0)
    (hE : East J m n x i (β + k) (g (i + 1) k) (g (i - 1) k) (g i (k - 1)) (g i k))
    (hN : North J m n x i (β + k) (g i (k + 1)) (g (i - 1) k) (g i (k - 1)) (g i k)) :
    opM β J m n g i k = 2 * J * x * g i k ∧ lower' β J m n g i k = 0 := by
  have l0 := odd_ne i
  unfold East at hE
  unfold North at hN
  rw [opM, lower']
  generalize g (i - 1) k = a, g (i + 1) k = b, g i (k - 1) = c, g i (k + 1) = e, g i k = g0, β + k = t at *
  constructor
  · have : (i + t + J + 1) * ((2 * i + 1) * (2 * t + 1)) * (mW J m i t * a + mE J m i t * b + mS J n i t * c + mN J n i t * e - 2 * J * x * g0) = 0 := by
      have w1 : mW J m i t * (2 * i + 1) = _ := div_mul_cancel₀ _ l0
      have w2 : mE J m i t * (2 * i + 1) = _ := div_mul_cancel₀ _ l0
      have w3 : mS J n i t * (2 * t + 1) = _ := div_mul_cancel₀ _ t0
      have w4 : mN J n i t * (2 * t + 1) = _ := div_mul_cancel₀ _ t0
      linear_combination -(2 * t + 1) * hE - (2 * i + 1) * hN + (i + t + J + 1) * (2 * t + 1) * (a * w1 + b * w2) + (i + t + J + 1) * (2 * i + 1) * (c * w3 + e * w4)
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left (mul_ne_zero hu (mul_ne_zero l0 t0)))
  · have : ((2 * i + 1) * (2 * t + 1)) * (lW J m i t * a + lE J m i t * b + lS J n i t * c + lN J n i t * e) = 0 := by
      have w1 : lW J m i t * (2 * i + 1) = _ := div_mul_cancel₀ _ l0
      have w2 : lE J m i t * (2 * i + 1) = _ := div_mul_cancel₀ _ l0
      have w3 : lS J n i t * (2 * t + 1) = _ := div_mul_cancel₀ _ t0
      have w4 : lN J n i t * (2 * t + 1) = _ := div_mul_cancel₀ _ t0
      linear_combination (2 * t + 1) * (J + (i - t)) * hE - (2 * i + 1) * (J - (i - t)) * hN + (2 * t + 1) * (a * w1 + b * w2) + (2 * i + 1) * (c * w3 + e * w4)
    exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero l0 t0)

end Operators

end TwoReflections.Left
