/-
The links of `Q` as quotients of products of links of the grid (Proposition 4.1 of "The Other Conserved Quantity"):
identities of real square roots.
-/
import ConservedQuantity.PairFun

namespace ConservedQuantity

open VolumeGap

lemma sqrt_mul_sqrt_common {B F G : ℝ} (hB : 0 ≤ B) (hF : 0 ≤ F) : √(B * F) * √(B * G) = B * √(F * G) := by
  rw [← Real.sqrt_mul (mul_nonneg hB hF), show B * F * (B * G) = B ^ 2 * (F * G) by ring,
    Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]

variable (S a₂ a₃ a₄ a₅ : ℕ) (x y : ℤ)

lemma gridF_half (d : ℝ) : gridF (S / 2) (d + 1 / 2) = casR S - d * (d + 1) := by unfold gridF casR; ring

lemma gridF_half' (d : ℝ) : gridF (S / 2) (d - 1 / 2) = casR S - d * (d - 1) := by unfold gridF casR; ring

lemma gridG_eq (u : ℝ) : gridG (S / 2) u = u * (u + 1) - casR S := by unfold gridG casR; ring

/-- `F(v) ≥ 0` for `v ≥ J`. -/
lemma F_nonneg {v : ℝ} (h : (S : ℝ) / 2 ≤ v) : 0 ≤ v * (v + 1) - casR S := by
  unfold casR
  have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  nlinarith

lemma F_pos {v : ℝ} (h : (S : ℝ) / 2 < v) : 0 < v * (v + 1) - casR S := by
  unfold casR
  have : (0 : ℝ) ≤ S := Nat.cast_nonneg S
  nlinarith

/-- The link from `(x, y)` to `(x + 2, y + 2)`, over `(x + 2, y)`. -/
lemma same_real (hB : 0 ≤ casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1)) (hv : (S : ℤ) ≤ x + y) :
    gridX S a₂ a₃ (x + 2, y) * gridD S a₄ a₅ (x + 2, y + 2) =
      8 * (casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1)) * linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) := by
  have hv' : (S : ℝ) ≤ x + y := by exact_mod_cast hv
  have h1 := F_nonneg S (v := ((x : ℝ) + y) / 2 + 1) (by linarith)
  have h2 := sqrt_mul_sqrt_common (G := (((x : ℝ) + y) / 2 + 2) * (((x : ℝ) + y) / 2 + 2 + 1) - casR S) hB h1
  unfold gridX gridD linkSame
  dsimp only
  push_cast
  rw [show ((x : ℝ) + 2 - y) / 2 - 1 / 2 = ((x : ℝ) - y) / 2 + 1 / 2 by ring,
    show ((x : ℝ) + 2 - (y + 2)) / 2 + 1 / 2 = ((x : ℝ) - y) / 2 + 1 / 2 by ring, gridF_half, gridG_eq, gridG_eq,
    show ((x : ℝ) + 2 + y) / 2 = ((x : ℝ) + y) / 2 + 1 by ring,
    show ((x : ℝ) + 2 + (y + 2)) / 2 = ((x : ℝ) + y) / 2 + 2 by ring]
  rw [show (((x : ℝ) + y) / 2 + 2 - 1) = ((x : ℝ) + y) / 2 + 1 by ring,
    mul_comm ((((x : ℝ) + y) / 2 + 2) * (((x : ℝ) + y) / 2 + 2 + 1) - casR S),
    show (((x : ℝ) + y) / 2 + 1) * (((x : ℝ) + y) / 2 + 2) = (((x : ℝ) + y) / 2 + 1) * (((x : ℝ) + y) / 2 + 1 + 1) by ring]
  linear_combination √(pairLinkSq a₂ a₃ ((↑x + 2) / 2)) * √(pairLinkSq a₄ a₅ ((↑y + 2) / 2)) * h2

/-- The link from `(x, y)` to `(x + 2, y + 2)`, over `(x, y + 2)`. -/
lemma same_real' (hB : 0 ≤ casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 - 1)) (hv : (S : ℤ) ≤ x + y) :
    gridD S a₄ a₅ (x, y + 2) * gridX S a₂ a₃ (x + 2, y + 2) =
      8 * (casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 - 1)) * linkSame S a₂ a₃ a₄ a₅ (x + 2, y + 2) := by
  have hv' : (S : ℝ) ≤ x + y := by exact_mod_cast hv
  have h1 := F_nonneg S (v := ((x : ℝ) + y) / 2 + 1) (by linarith)
  have h2 := sqrt_mul_sqrt_common (G := (((x : ℝ) + y) / 2 + 2) * (((x : ℝ) + y) / 2 + 2 + 1) - casR S) hB h1
  unfold gridX gridD linkSame
  dsimp only
  push_cast
  rw [show ((x : ℝ) - (y + 2)) / 2 + 1 / 2 = ((x : ℝ) - y) / 2 - 1 / 2 by ring,
    show ((x : ℝ) + 2 - (y + 2)) / 2 - 1 / 2 = ((x : ℝ) - y) / 2 - 1 / 2 by ring, gridF_half', gridG_eq, gridG_eq,
    show ((x : ℝ) + (y + 2)) / 2 = ((x : ℝ) + y) / 2 + 1 by ring,
    show ((x : ℝ) + 2 + (y + 2)) / 2 = ((x : ℝ) + y) / 2 + 2 by ring]
  rw [show (((x : ℝ) + y) / 2 + 2 - 1) = ((x : ℝ) + y) / 2 + 1 by ring,
    mul_comm ((((x : ℝ) + y) / 2 + 2) * (((x : ℝ) + y) / 2 + 2 + 1) - casR S),
    show (((x : ℝ) + y) / 2 + 1) * (((x : ℝ) + y) / 2 + 2) = (((x : ℝ) + y) / 2 + 1) * (((x : ℝ) + y) / 2 + 1 + 1) by ring]
  linear_combination √(pairLinkSq a₂ a₃ ((↑x + 2) / 2)) * √(pairLinkSq a₄ a₅ ((↑y + 2) / 2)) * h2

/-- The link from `(x, y)` to `(x + 2, y - 2)`, over `(x + 2, y)`. -/
lemma opp_real (hB : 0 ≤ casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1)) (hv : (S : ℤ) ≤ x + y) :
    gridX S a₂ a₃ (x + 2, y) * gridD S a₄ a₅ (x + 2, y) =
      8 * ((((x : ℝ) + y) / 2 + 1) * (((x : ℝ) + y) / 2 + 1 + 1) - casR S) * linkOpp S a₂ a₃ a₄ a₅ (x + 2, y - 2) := by
  have hv' : (S : ℝ) ≤ x + y := by exact_mod_cast hv
  have h1 := F_nonneg S (v := ((x : ℝ) + y) / 2 + 1) (by linarith)
  have h2 := sqrt_mul_sqrt_common (G := casR S - (((x : ℝ) - y) / 2 + 1) * (((x : ℝ) - y) / 2 + 1 + 1)) h1 hB
  unfold gridX gridD linkOpp
  dsimp only
  push_cast
  rw [show ((x : ℝ) + 2 - y) / 2 - 1 / 2 = ((x : ℝ) - y) / 2 + 1 / 2 by ring,
    show ((x : ℝ) + 2 - y) / 2 + 1 / 2 = (((x : ℝ) - y) / 2 + 1) + 1 / 2 by ring, gridF_half, gridF_half, gridG_eq,
    show ((x : ℝ) + 2 + y) / 2 = ((x : ℝ) + y) / 2 + 1 by ring, show ((y : ℝ) - 2) / 2 + 1 = y / 2 by ring,
    mul_comm (casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1)),
    mul_comm (casR S - (((x : ℝ) - y) / 2 + 1) * (((x : ℝ) - y) / 2 + 1 + 1)),
    show casR S - ((x : ℝ) + 2 - (y - 2)) / 2 * (((x : ℝ) + 2 - (y - 2)) / 2 - 1) =
      casR S - (((x : ℝ) - y) / 2 + 1) * (((x : ℝ) - y) / 2 + 1 + 1) by ring,
    show casR S - (((x : ℝ) + 2 - (y - 2)) / 2 - 1) * (((x : ℝ) + 2 - (y - 2)) / 2 - 2) =
      casR S - ((x : ℝ) - y) / 2 * (((x : ℝ) - y) / 2 + 1) by ring,
    mul_comm (casR S - (((x : ℝ) - y) / 2 + 1) * (((x : ℝ) - y) / 2 + 1 + 1)) (casR S - ((x : ℝ) - y) / 2 * _)]
  linear_combination √(pairLinkSq a₂ a₃ ((↑x + 2) / 2)) * √(pairLinkSq a₄ a₅ (↑y / 2)) * h2

/-- The link for `J = 0`, where the two pairs have the same spin `z / 2`. -/
lemma zero_real {z : ℤ} (hz : 1 < z) (h1 : (a₄ : ℤ) - a₅ ≤ z) (h2 : (a₅ : ℤ) - a₄ ≤ z) (h3 : z ≤ a₄ + a₅ + 2) :
    linkSame 0 a₂ a₃ a₄ a₅ (z, z) = z * gridX a₅ a₂ a₃ (z, a₄) / 8 := by
  have hz' : (1 : ℝ) < z := by exact_mod_cast hz
  have hp := pairLinkSq_nonneg h1 h2 h3
  have h4 : (4 * ((z : ℝ) / 2) ^ 2 - 1) ≠ 0 := by nlinarith
  have hm : gridF (a₅ / 2) (((z : ℝ) - (a₄ : ℤ)) / 2 - 1 / 2) * gridG (a₅ / 2) (((z : ℝ) + (a₄ : ℤ)) / 2) =
      pairLinkSq a₄ a₅ (z / 2) * (z ^ 2 - 1) := by
    unfold pairLinkSq gridF gridG
    rw [show ((z : ℝ) ^ 2 - 1) = 4 * ((z : ℝ) / 2) ^ 2 - 1 by ring, div_mul_cancel₀ _ h4]
    push_cast; ring
  unfold linkSame gridX casR
  dsimp only
  rw [hm, Real.sqrt_mul hp]
  have h5 : √((((z : ℝ) + z) / 2 * (((z : ℝ) + z) / 2 + 1) - ((0 : ℕ) : ℝ) / 2 * (((0 : ℕ) : ℝ) / 2 + 1)) *
      ((((z : ℝ) + z) / 2 - 1) * (((z : ℝ) + z) / 2) - ((0 : ℕ) : ℝ) / 2 * (((0 : ℕ) : ℝ) / 2 + 1))) = z * √((z : ℝ) ^ 2 - 1) := by
    rw [← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ z), ← Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by linarith : (0 : ℝ) ≤ z)]
    congr 1; push_cast; ring
  rw [h5]; ring

end ConservedQuantity
