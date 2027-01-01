/-
"Two Reflections at Fixed Common Spin", the left problem: the first-order system for `J = r` is consistent. The value at `(ℓ, t)` from the centre
`(ℓ - 1, t)` is the one from `(ℓ, t - 1)`, because of the equations at six earlier centres.
-/
import TwoReflections.LeftFirst

namespace TwoReflections.Left

set_option maxRecDepth 8000

variable {J m n x l t : ℂ}

/-- **Consistency** of the first-order system. The letters give the sites relative to `(ℓ, t)`: `g01` is `(ℓ, t - 1)`, `g20` is `(ℓ - 2, t)`. -/
theorem east_of_north {g00 g10 g01 g11 g20 g02 g21 g12 g31 g22 g13 : ℂ} (h1 : l + t + J - 1 ≠ 0) (h2 : l + t + J - 2 ≠ 0) (h3 : t + n ≠ 0)
    (h4 : J - (l - t) ≠ 0) (hN : North J m n x l (t - 1) g00 g11 g02 g01) (n11 : North J m n x (l - 1) (t - 1) g10 g21 g12 g11)
    (e11 : East J m n x (l - 1) (t - 1) g01 g21 g12 g11) (n21 : North J m n x (l - 2) (t - 1) g20 g31 g22 g21)
    (e12 : East J m n x (l - 1) (t - 2) g02 g22 g13 g12) (e21 : East J m n x (l - 2) (t - 1) g11 g31 g22 g21)
    (n12 : North J m n x (l - 1) (t - 2) g11 g22 g13 g12) : East J m n x (l - 1) t g00 g20 g11 g10 := by
  unfold East North at *
  have key : ((l + t + J - 1) * (l + t + J - 2) * ((t + n) * (J - (l - t)))) *
      ((l - 1 + t + J + 1) * ((l - 1 + 1 + m) * (J + 1 + (l - 1 - t)) * (l - 1 + t + J + 2)) * g00 -
        ((J - (l - 1 - t)) * ((l - 1 - m) * (J + 1 - (l - 1 - t)) * (l - 1 + t - J)) * g20 +
          (2 * (l - 1) + 1) * ((t - n) * (J + 1 + (l - 1 - t)) * (l - 1 + t - J)) * g11 -
          (2 * (l - 1) + 1) * (J - (l - 1 - t)) * (l - 1 + t + J + 1) * x * g10)) = 0 := by
    linear_combination ((l + t + J - 1) * (l + t + J - 2) * ((l + m) * (J + (l - t)))) * hN +
      (l + t + J - 2) * x * (2 * l - 1) * (J - l + t) * n11 + (l + t + J - 2) * x * (2 * t - 1) * (-J - l + t) * e11 -
      (J - l + t) * (l - m - 1) * (-J + l + t - 1) * (J - l + t + 1) * n21 +
      (-J - l + t) * (-n + t - 1) * (-J - l + t - 1) * (-J + l + t - 1) * e12 +
      (2 * t - 1) * (J - l + t) * (l - m - 1) * (-J + l + t - 1) * e21 +
      (2 * l - 1) * (-J - l + t) * (-n + t - 1) * (-J + l + t - 1) * n12
  exact sub_eq_zero.1 ((mul_eq_zero.1 key).resolve_left (mul_ne_zero (mul_ne_zero h1 h2) (mul_ne_zero h3 h4)))

end TwoReflections.Left
