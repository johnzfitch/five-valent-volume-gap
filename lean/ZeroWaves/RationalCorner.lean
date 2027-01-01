/-
The differential equation on the diagonal: the pieces for the single separation constants have the same tridiagonal relations as the traces.
-/
import ZeroWaves.RationalDiag

namespace ZeroWaves

open Polynomial

/-- The pointwise identity on the diagonal, integral case. -/
lemma diag_int {x j m n b b1 b2 w H H1 H2 g1 g2 Z : ℚ} (hx0 : x ≠ 0) (hx : x ^ 2 - 1 ≠ 0) (hj : 2 * j + 1 ≠ 0) (hZ : Z = (1 + x ^ 2) / (2 * x))
    (hb : (x ^ 2 - 1) * b1 = (m + j) * (2 * x) * b) (hb2 : (x ^ 2 - 1) * b2 = (m + j - 1) * (2 * x) * b1 + (m + j) * 2 * b)
    (hg1 : x * g1 = w * ((n - 1 - j) * H + (x ^ 2 - 1) / (2 * x) * H1))
    (hg2 : x * g2 = w * (((n - 1 - j) - 1) / x * ((n - 1 - j) * H + (x ^ 2 - 1) / (2 * x) * H1) + H1 +
      (x ^ 2 - 1) / (2 * x ^ 2) * (((n - 1 - j) - 1) * H1 + (x ^ 2 - 1) / (2 * x) * H2)))
    (hH : (1 - Z ^ 2) * H2 - (2 * j + 3) * Z * H1 + (n - 1 - j) * ((n - 1 - j) + 2 * j + 2) * H = 0) :
    x * (x ^ 2 - 1) * (b2 * (w * H) + 2 * b1 * g1 + b * g2) + ((3 - 2 * m - 2 * n) * x ^ 2 + 2 * n - 1) * (b1 * (w * H) + b * g1) +
      (m + n - 1) ^ 2 * x * (b * (w * H)) =
    x * ((2 * j + 2) / (2 * j + 1) * (m - 1 - j) * ((x ^ 2 - 1) * b) * (w / (2 * x)) * H1 +
      (m ^ 2 + n ^ 2 - 1 / 2 - 2 * (j + 1 / 2) ^ 2) * (b * (w * H)) -
      2 * j / (2 * j + 1) * (m + j) * (b / (x ^ 2 - 1)) * (w * (2 * x)) * ((1 - Z ^ 2) * H1 - (2 * j + 1) * Z * H)) := by
  have e1 : b1 = (m + j) * (2 * x) * b / (x ^ 2 - 1) := by rw [eq_div_iff hx]; linear_combination hb
  have e2 : b2 = ((m + j - 1) * (2 * x) * b1 + (m + j) * 2 * b) / (x ^ 2 - 1) := by rw [eq_div_iff hx]; linear_combination hb2
  have e3 := (eq_div_iff hx0).mpr ((mul_comm g1 x).trans hg1)
  have e4 := (eq_div_iff hx0).mpr ((mul_comm g2 x).trans hg2)
  have e5 : H2 = (4 * x ^ 2) * (-(2 * j + 3) * Z * H1 + (n - 1 - j) * ((n - 1 - j) + 2 * j + 2) * H) / (x ^ 2 - 1) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hx)]
    have : (1 - Z ^ 2) * (4 * x ^ 2) = -(x ^ 2 - 1) ^ 2 := by rw [hZ]; field_simp; ring
    linear_combination (-4 * x ^ 2) * hH + H2 * this
  rw [e4, e3, e2, e1, e5, hZ]
  obtain ⟨k, rfl⟩ : ∃ k, j = (k - 1) / 2 := ⟨2 * j + 1, by ring⟩
  have hk : k ≠ 0 := by intro h; apply hj; rw [h]; ring
  rw [show 2 * ((k - 1) / 2) + 1 = k by ring]
  field_simp
  ring

/-- The pointwise identity on the diagonal, half-odd case; `N = n - 1/2`. -/
lemma diag_half {x j m N b b1 b2 w H H1 H2 g1 g2 Z : ℚ} (hx0 : x ≠ 0) (hx : x - 1 ≠ 0) (hx' : x + 1 ≠ 0) (hj : 2 * j + 1 ≠ 0)
    (hZ : Z = (1 + x ^ 2) / (2 * x))
    (hb : b1 = b * ((m + j) / (x - 1) + (m - 1 - j) / (x + 1)))
    (hb2 : b2 = b * (((m + j) / (x - 1) + (m - 1 - j) / (x + 1)) ^ 2 - (m + j) / (x - 1) ^ 2 - (m - 1 - j) / (x + 1) ^ 2))
    (hg1 : x * g1 = w * (N * H + (x ^ 2 - 1) / (2 * x) * H1))
    (hg2 : x * g2 = w * ((N - 1) / x * (N * H + (x ^ 2 - 1) / (2 * x) * H1) + H1 +
      (x ^ 2 - 1) / (2 * x ^ 2) * ((N - 1) * H1 + (x ^ 2 - 1) / (2 * x) * H2)))
    (hH : (1 - Z ^ 2) * H2 - 2 * (j + 1 / 2 + Z) * H1 + N * (N + 1) * H = 0) :
    x * (x ^ 2 - 1) * (b2 * (w * H) + 2 * b1 * g1 + b * g2) + ((3 - 2 * m - 2 * (N + 1 / 2)) * x ^ 2 + 2 * (N + 1 / 2) - 1) * (b1 * (w * H) + b * g1) +
      (m + (N + 1 / 2) - 1) ^ 2 * x * (b * (w * H)) =
    x * ((2 * j + 2) / (2 * j + 1) * (m - 1 - j) * (b * (x - 1) / (x + 1)) * w * ((1 + Z) * H1 - (j + 1 / 2) * H) +
      (m ^ 2 + (N + 1 / 2) ^ 2 - 1 / 2 - 2 * (j + 1 / 2) ^ 2) * (b * (w * H)) -
      2 * j / (2 * j + 1) * (m + j) * (b * (x + 1) / (x - 1)) * w * ((1 - Z) * H1 - (j + 1 / 2) * H)) := by
  have hx2 : x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
  have e3 := (eq_div_iff hx0).mpr ((mul_comm g1 x).trans hg1)
  have e4 := (eq_div_iff hx0).mpr ((mul_comm g2 x).trans hg2)
  have e5 : H2 = (4 * x ^ 2) * (-2 * (j + 1 / 2 + Z) * H1 + N * (N + 1) * H) / ((x - 1) * (x + 1)) ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 (mul_ne_zero hx hx'))]
    have : (1 - Z ^ 2) * (4 * x ^ 2) = -((x - 1) * (x + 1)) ^ 2 := by rw [hZ]; field_simp; ring
    linear_combination (-4 * x ^ 2) * hH + H2 * this
  rw [e4, e3, hb2, hb, e5, hZ, hx2]
  obtain ⟨k, rfl⟩ : ∃ k, j = (k - 1) / 2 := ⟨2 * j + 1, by ring⟩
  have hk : k ≠ 0 := by intro h; apply hj; rw [h]; ring
  rw [show 2 * ((k - 1) / 2) + 1 = k by ring]
  field_simp
  ring

end ZeroWaves
