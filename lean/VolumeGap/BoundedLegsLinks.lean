/-
"The Volume Gap at Five-Valent Vertices", Appendix G, three bounded legs: the links of the grid in the coordinates
of the checker (`blk_gridX_sq`, `blk_gridD_sq`), and the table entries that pass `blkEnc` are close to the links
for every `S` of the interval (`blk_encX`, `blk_encD`).
-/
import VolumeGap.BoundedLegsPsd
import VolumeGap.Grid

namespace VolumeGap

/-- The squared `X`-link; `x = 2b = δ + 2m = i + j` and `2c = S + j - i`. -/
lemma blk_gridX_sq {S a b c d : ℕ} {p : ℤ × ℤ} (hp : p ∈ gridSite S a b c d) {m q δ i j : ℕ} (ha : a = m + q)
    (hb : b = a + δ) (hx : p.1 = δ + 2 * m) (hij : i + j = δ + 2 * m) (hy : p.2 = S + j - i) (h2 : 2 ≤ δ + 2 * m) :
    gridX S a b p ^ 2 * (((δ + 2 * m : ℕ) : ℝ) ^ 2 - 1) =
      ((q + 1) * (b + m + 1) * (m * (m + δ)) * (i * j)) * ((S + 1 - i) * (S + 1 + j)) := by
  have h2' : (2 : ℝ) ≤ δ + 2 * m := by exact_mod_cast h2
  have hij' : (i : ℝ) = δ + 2 * m - j := by
    have : (i : ℝ) + j = δ + 2 * m := by exact_mod_cast hij
    linarith
  have hx' : (p.1 : ℝ) = δ + 2 * m := by rw [hx]; push_cast; ring
  have hy' : (p.2 : ℝ) = S + j - i := by rw [hy]; push_cast; ring
  rw [(gridLinks_sq hp).1, hx', hy', hb, ha]
  unfold pairLinkSq gridF gridG
  have h0 : (4 * (((δ : ℝ) + 2 * m) / 2) ^ 2 - 1) ≠ 0 := by nlinarith
  rw [hij']
  push_cast
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff h0]
  ring

/-- The squared `D`-link; `y = 2c = S + j - i = d - c + 2 n` and `i + j = 2 b`. -/
lemma blk_gridD_sq {S a b c d : ℕ} {p : ℤ × ℤ} (hp : p ∈ gridSite S a b c d) {n q i j : ℕ} {y : ℝ} (hc : c = n + q)
    (hy : (p.2 : ℝ) = y) (hyS : y = S + j - i) (hyd : y = d - c + 2 * n) (hx : p.1 = i + j) (h2 : 2 ≤ y) :
    gridD S c d p ^ 2 * ((y + 1) * (y - 1)) =
      ((q + 1) * n * ((i + 1) * j)) * ((S - i) * (S + 1 + j) * ((y + 1 + q) * (y - n))) := by
  have hx' : (p.1 : ℝ) = i + j := by rw [hx]; push_cast; ring
  have hc' : (c : ℝ) = n + q := by rw [hc]; push_cast; ring
  have hd : (d : ℝ) = y + c - 2 * n := by linarith
  have hS : (S : ℝ) = y + i - j := by linarith
  rw [(gridLinks_sq hp).2.2.1, hx', hy, ]
  unfold pairLinkSq gridF gridG
  have h0 : (4 * (y / 2) ^ 2 - 1) ≠ 0 := by nlinarith
  rw [hd, hc', hS, div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_iff h0]
  ring

lemma blk_enc {t e L D H D' : ℕ} (h : blkEnc t e L D H D' = true) {r : ℝ} (hr : 0 ≤ r) (hD : 0 < D) (hD' : 0 < D')
    (hl : (L : ℝ) ≤ r ^ 2 * D) (hh : r ^ 2 * D' ≤ H) : |r - t| ≤ e := by
  unfold blkEnc at h
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  have h1 : (t - e) ^ 2 * D ≤ L := Nat.le_of_ble_eq_true h1
  have h2 : H ≤ (t + e) ^ 2 * D' := Nat.le_of_ble_eq_true h2
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD
  have hD0' : (0 : ℝ) < D' := by exact_mod_cast hD'
  have h1' : (((t - e : ℕ) : ℝ)) ^ 2 * D ≤ L := by exact_mod_cast h1
  have h2' : (H : ℝ) ≤ ((t : ℝ) + e) ^ 2 * D' := by exact_mod_cast h2
  have a1 : ((t - e : ℕ) : ℝ) ^ 2 ≤ r ^ 2 := le_of_mul_le_mul_right (h1'.trans hl) hD0
  have a2 : r ^ 2 ≤ ((t : ℝ) + e) ^ 2 := le_of_mul_le_mul_right (hh.trans h2') hD0'
  have b1 := (sq_le_sq₀ (Nat.cast_nonneg _) hr).1 a1
  have b2 := (sq_le_sq₀ hr (by positivity)).1 a2
  have b3 : (t : ℝ) - e ≤ ((t - e : ℕ) : ℝ) := by
    rw [sub_le_iff_le_add]; exact_mod_cast (by omega : t ≤ t - e + e)
  exact abs_le.2 ⟨by linarith, by linarith⟩

section Real

variable {C S S0 S1 i j r : ℝ}

/-- The bounds of the `X`-link on the interval. -/
lemma blk_boundX {ν : ℝ} (hC : 0 ≤ C) (h0 : 1 ≤ S0) (h1 : S0 ≤ S) (h2 : S ≤ S1) (hi : 1 ≤ i) (hiS : i ≤ S0)
    (hj : 0 ≤ j) (hr : r ^ 2 * S ^ 2 * ν = C * ((S + 1 - i) * (S + 1 + j))) :
    C * ((S0 + 1 - i) * (S1 + 1 + j)) ≤ r ^ 2 * (S0 * S1 * ν) ∧
      r ^ 2 * (S0 * S1 * ν) ≤ C * ((S1 + 1 - i) * (S0 + 1 + j)) := by
  have hS : 0 < S := by linarith
  have hS2 : 0 < S ^ 2 := by positivity
  have e : r ^ 2 * (S0 * S1 * ν) * S ^ 2 = C * (((S + 1 - i) * S0) * ((S + 1 + j) * S1)) := by
    linear_combination S0 * S1 * hr
  have e' : r ^ 2 * (S0 * S1 * ν) * S ^ 2 = C * (((S + 1 - i) * S1) * ((S + 1 + j) * S0)) := by
    linear_combination S0 * S1 * hr
  constructor
  · refine le_of_mul_le_mul_right ?_ hS2
    rw [e, show C * ((S0 + 1 - i) * (S1 + 1 + j)) * S ^ 2 = C * (((S0 + 1 - i) * S) * ((S1 + 1 + j) * S)) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) hC
    · nlinarith
    · nlinarith
    · exact mul_nonneg (by linarith) hS.le
    · exact mul_nonneg (by linarith) (by linarith)
  · refine le_of_mul_le_mul_right ?_ hS2
    rw [e', show C * ((S1 + 1 - i) * (S0 + 1 + j)) * S ^ 2 = C * (((S1 + 1 - i) * S) * ((S0 + 1 + j) * S)) by ring]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ ?_ ?_ ?_) hC
    · nlinarith
    · nlinarith
    · exact mul_nonneg (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) hS.le

/-- The bounds of the `D`-link on the interval; `y`, `y0`, `y1` are the labels `2c` for `S`, `S0`, `S1`. -/
lemma blk_boundD {n P y y0 y1 : ℝ} (hC : 0 ≤ C) (h0 : 1 ≤ S0) (h1 : S0 ≤ S) (h2 : S ≤ S1) (hi : 0 ≤ i)
    (hiS : i ≤ S0) (hj : 0 ≤ j) (hn : 1 ≤ n) (hP : 0 ≤ P) (hy : y = S + j - i) (hy0 : y0 = S0 + j - i)
    (hy1 : y1 = S1 + j - i) (hn0 : n ≤ y0) (h20 : 2 ≤ y0)
    (hr : r ^ 2 * S ^ 2 * ((y + 1) * (y - 1)) = C * ((S - i) * (S + 1 + j) * ((y + 1 + P) * (y - n)))) :
    C * ((S0 - i) * (S1 + 1 + j) * ((y1 + 1 + P) * (y0 - n))) ≤ r ^ 2 * (S0 * S1 * ((y1 + 1) * (y0 - 1))) ∧
      r ^ 2 * (S0 * S1 * ((y0 + 1) * (y1 - 1))) ≤ C * ((S1 - i) * (S0 + 1 + j) * ((y0 + 1 + P) * (y1 - n))) := by
  have hS : 0 < S := by linarith
  have g1 : y0 ≤ y := by linarith
  have g2 : y ≤ y1 := by linarith
  have hS2 : 0 < S ^ 2 * ((y + 1) * (y - 1)) := by
    have : 0 < y - 1 := by linarith
    have : 0 < y + 1 := by linarith
    positivity
  constructor
  · refine le_of_mul_le_mul_right ?_ hS2
    rw [show r ^ 2 * (S0 * S1 * ((y1 + 1) * (y0 - 1))) * (S ^ 2 * ((y + 1) * (y - 1))) =
        C * ((((S - i) * S0) * ((S + 1 + j) * S1)) * (((y + 1 + P) * (y1 + 1)) * ((y - n) * (y0 - 1)))) by
          linear_combination (S0 * S1 * ((y1 + 1) * (y0 - 1))) * hr,
      show C * ((S0 - i) * (S1 + 1 + j) * ((y1 + 1 + P) * (y0 - n))) * (S ^ 2 * ((y + 1) * (y - 1))) =
        C * ((((S0 - i) * S) * ((S1 + 1 + j) * S)) * (((y1 + 1 + P) * (y + 1)) * ((y0 - n) * (y - 1)))) by ring]
    have n1 : 0 ≤ (S0 - i) * S := mul_nonneg (by linarith) hS.le
    have n2 : 0 ≤ (S1 + 1 + j) * S := mul_nonneg (by linarith) hS.le
    have n3 : 0 ≤ (y1 + 1 + P) * (y + 1) := mul_nonneg (by linarith) (by linarith)
    have n4 : 0 ≤ (y0 - n) * (y - 1) := mul_nonneg (by linarith) (by linarith)
    have l1 : (S0 - i) * S ≤ (S - i) * S0 := by linarith [mul_nonneg hi (sub_nonneg.2 h1)]
    have l2 : (S1 + 1 + j) * S ≤ (S + 1 + j) * S1 := by linarith [mul_nonneg hj (sub_nonneg.2 h2)]
    have l3 : (y1 + 1 + P) * (y + 1) ≤ (y + 1 + P) * (y1 + 1) := by linarith [mul_nonneg hP (sub_nonneg.2 g2)]
    have l4 : (y0 - n) * (y - 1) ≤ (y - n) * (y0 - 1) := by
      linarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 g1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul l1 l2 n2 (n1.trans l1)) (mul_le_mul l3 l4 n4 (n3.trans l3))
      (mul_nonneg n3 n4) (mul_nonneg (n1.trans l1) (n2.trans l2))) hC
  · refine le_of_mul_le_mul_right ?_ hS2
    rw [show r ^ 2 * (S0 * S1 * ((y0 + 1) * (y1 - 1))) * (S ^ 2 * ((y + 1) * (y - 1))) =
        C * ((((S - i) * S1) * ((S + 1 + j) * S0)) * (((y + 1 + P) * (y0 + 1)) * ((y - n) * (y1 - 1)))) by
          linear_combination (S0 * S1 * ((y0 + 1) * (y1 - 1))) * hr,
      show C * ((S1 - i) * (S0 + 1 + j) * ((y0 + 1 + P) * (y1 - n))) * (S ^ 2 * ((y + 1) * (y - 1))) =
        C * ((((S1 - i) * S) * ((S0 + 1 + j) * S)) * (((y0 + 1 + P) * (y + 1)) * ((y1 - n) * (y - 1)))) by ring]
    have n1 : 0 ≤ (S - i) * S1 := mul_nonneg (by linarith) (by linarith)
    have n2 : 0 ≤ (S + 1 + j) * S0 := mul_nonneg (by linarith) (by linarith)
    have n3 : 0 ≤ (y + 1 + P) * (y0 + 1) := mul_nonneg (by linarith) (by linarith)
    have n4 : 0 ≤ (y - n) * (y1 - 1) := mul_nonneg (by linarith) (by linarith)
    have l1 : (S - i) * S1 ≤ (S1 - i) * S := by linarith [mul_nonneg hi (sub_nonneg.2 h2)]
    have l2 : (S + 1 + j) * S0 ≤ (S0 + 1 + j) * S := by linarith [mul_nonneg hj (sub_nonneg.2 h1)]
    have l3 : (y + 1 + P) * (y0 + 1) ≤ (y0 + 1 + P) * (y + 1) := by linarith [mul_nonneg hP (sub_nonneg.2 g1)]
    have l4 : (y - n) * (y1 - 1) ≤ (y1 - n) * (y - 1) := by
      linarith [mul_nonneg (sub_nonneg.2 hn) (sub_nonneg.2 g2)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul l1 l2 n2 (n1.trans l1)) (mul_le_mul l3 l4 n4 (n3.trans l3))
      (mul_nonneg n3 n4) (mul_nonneg (n1.trans l1) (n2.trans l2))) hC

end Real

end VolumeGap
