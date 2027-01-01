/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: bounds for the derivative of the phase of the pattern, for all half-odd frequencies.
-/
import LevelCrossing.ThirdPsi
import PhaseRule.Phase

namespace LevelCrossing.ThirdPhase

open Complex Filter Topology PhaseRule ThirdPsi

/-- The three differences of the pattern. -/
noncomputable abbrev D3 : Fin 3 → ℝ := triple 0 3 (-1)

theorem ps_succ' {x x' y : ℝ} (hy : y ≠ 0) (h : x' = x + 1) : ps x' y = ps x y + rh x y := by rw [h]; exact ps_succ (line_ne hy x)

theorem rh_half (a p : ℝ) : rh (a / 2) (p / 2) = 2 * rh a p := by
  unfold rh
  rw [show (a / 2) ^ 2 + (p / 2) ^ 2 = (a ^ 2 + p ^ 2) / 4 by ring]
  rcases eq_or_ne (a ^ 2 + p ^ 2) 0 with h | h
  · rw [h]; simp
  · field_simp; ring

/-- The sum of the derivative. -/
noncomputable def S (r p : ℝ) : ℝ := 2 * ps (1 + r) p + 2 * ps (1 - r) p -
  1 / 2 * (ps ((5 / 2 + r) / 2) (p / 2) + ps ((-1 / 2 + r) / 2) (p / 2) + ps ((1 / 2 + r) / 2) (p / 2)) -
  1 / 2 * (ps ((5 / 2 - r) / 2) (p / 2) + ps ((-1 / 2 - r) / 2) (p / 2) + ps ((1 / 2 - r) / 2) (p / 2))

theorem deriv_eq (r : ℝ) {p : ℝ} (hp : 0 < p) : phaseDeriv D3 r p = S r p := by
  rw [phaseDeriv_eq D3 r hp, Fin.sum_univ_three, Fin.sum_univ_three]
  have h : ∀ a b : ℝ, (digamma ((1 + a + b + p * I) / 2)).re = ps ((1 + a + b) / 2) (p / 2) := fun a b => by
    unfold ps; congr 2; push_cast; ring
  have h' : ∀ a b : ℝ, (digamma ((1 + a - b + p * I) / 2)).re = ps ((1 + a - b) / 2) (p / 2) := fun a b => by
    unfold ps; congr 2; push_cast; ring
  have h1 : (digamma (1 + r + p * I)).re = ps (1 + r) p := by unfold ps; push_cast; rfl
  have h2 : (digamma (1 - r + p * I)).re = ps (1 - r) p := by unfold ps; push_cast; rfl
  have c2 : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by simp
  have c3 : ∀ z : ℂ, (1 / 2 * z).re = 1 / 2 * z.re := fun z => by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, re_ofReal_mul]
  simp only [add_re, sub_re, c2, c3, h, h', h1, h2, D3, triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  unfold S
  push_cast
  ring_nf

/-- The step of two in the frequency. -/
noncomputable def dd (r p : ℝ) : ℝ := 4 * rh (1 + r) p + 2 * rh (2 + r) p + 2 * rh r p - (rh (r + 1 / 2) p + rh (r + 3 / 2) p + 2 * rh (r + 5 / 2) p + 2 * rh (r - 1 / 2) p)

theorem rh_neg (a p : ℝ) : rh (-a) p = -rh a p := by unfold rh; rw [neg_sq, neg_div]

theorem S_step (r : ℝ) {p : ℝ} (hp : p ≠ 0) : S (r + 2) p = S r p + dd r p := by
  have hp2 : p / 2 ≠ 0 := div_ne_zero hp two_ne_zero
  have a1 : ps (1 + (r + 2)) p = ps (1 + r) p + rh (1 + r) p + rh (2 + r) p := by
    rw [ps_succ' hp (show 1 + (r + 2) = (2 + r) + 1 by ring), ps_succ' hp (show 2 + r = (1 + r) + 1 by ring)]
  have a2 : ps (1 - r) p = ps (1 - (r + 2)) p - rh (1 + r) p - rh r p := by
    rw [ps_succ' hp (show 1 - r = -r + 1 by ring), ps_succ' hp (show -r = (1 - (r + 2)) + 1 by ring), rh_neg, show 1 - (r + 2) = -(1 + r) by ring, rh_neg]; ring
  have b : ∀ c, ps ((c + (r + 2)) / 2) (p / 2) = ps ((c + r) / 2) (p / 2) + 2 * rh (c + r) p := fun c => by
    rw [ps_succ' hp2 (show (c + (r + 2)) / 2 = (c + r) / 2 + 1 by ring), rh_half]
  have b' : ∀ c, ps ((c - r) / 2) (p / 2) = ps ((c - (r + 2)) / 2) (p / 2) - 2 * rh (r + 2 - c) p := fun c => by
    rw [ps_succ' hp2 (show (c - r) / 2 = (c - (r + 2)) / 2 + 1 by ring), rh_half, show c - (r + 2) = -(r + 2 - c) by ring, rh_neg]; ring
  unfold S dd
  rw [a1, a2, b, b, b, b', b', b']
  rw [show r + 2 - 5 / 2 = r - 1 / 2 by ring, show r + 2 - -1 / 2 = r + 5 / 2 by ring, show r + 2 - 1 / 2 = r + 3 / 2 by ring, show 5 / 2 + r = r + 5 / 2 by ring,
    show -1 / 2 + r = r - 1 / 2 by ring, show 1 / 2 + r = r + 1 / 2 by ring]
  ring

/-- The frequency `1/2`. -/
theorem S_one {p : ℝ} (hp : p ≠ 0) : S (1 / 2) p = 4 * ps (1 / 2) p + 2 * rh (1 / 2) p - 3 / 2 * (ps (1 / 2) (p / 2) + ps 1 (p / 2)) - 2 * rh 1 p := by
  have hp2 : p / 2 ≠ 0 := div_ne_zero hp two_ne_zero
  have a1 : ps (1 + 1 / 2) p = ps (1 / 2) p + rh (1 / 2) p := ps_succ' hp (by norm_num)
  have a2 : ps ((5 / 2 + 1 / 2) / 2) (p / 2) = ps (1 / 2) (p / 2) + 2 * rh 1 p := by
    rw [ps_succ' hp2 (show ((5 / 2 + 1 / 2) / 2 : ℝ) = 1 / 2 + 1 by norm_num), rh_half]
  have a3 : ps 0 (p / 2) = ps 1 (p / 2) := by
    rw [ps_succ' hp2 (show (1 : ℝ) = 0 + 1 by norm_num)]; simp [rh]
  have a4 : ps ((-1 / 2 - 1 / 2) / 2) (p / 2) = ps (1 / 2) (p / 2) + 2 * rh 1 p := by
    rw [ps_succ' hp2 (show (1 / 2 : ℝ) = (-1 / 2 - 1 / 2) / 2 + 1 by norm_num), show ((-1 / 2 - 1 / 2) / 2 : ℝ) = -(1 / 2) by norm_num, rh_neg, rh_half]; ring
  unfold S
  rw [a1, a2, a4, show ((-1 / 2 + 1 / 2) / 2 : ℝ) = 0 by norm_num, show ((1 / 2 - 1 / 2) / 2 : ℝ) = 0 by norm_num, a3, show ((1 / 2 + 1 / 2) / 2 : ℝ) = 1 / 2 by norm_num,
    show ((5 / 2 - 1 / 2) / 2 : ℝ) = 1 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
  ring

/-- The frequency `3/2`. -/
theorem S_three {p : ℝ} (hp : p ≠ 0) : S (3 / 2) p =
    4 * (ps (1 / 2) p + rh (1 / 2) p) + 2 * rh (3 / 2) p - 3 / 2 * (ps (1 / 2) (p / 2) + ps 1 (p / 2)) - 2 * rh 2 p - rh 1 p := by
  have hp2 : p / 2 ≠ 0 := div_ne_zero hp two_ne_zero
  have a1 : ps (1 + 3 / 2) p = ps (1 / 2) p + rh (1 / 2) p + rh (3 / 2) p := by
    rw [ps_succ' hp (show (1 + 3 / 2 : ℝ) = 3 / 2 + 1 by norm_num), ps_succ' hp (show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num)]
  have a2 : ps (1 - 3 / 2) p = ps (1 / 2) p + rh (1 / 2) p := by
    rw [ps_succ' hp (show (1 / 2 : ℝ) = (1 - 3 / 2) + 1 by norm_num), show (1 - 3 / 2 : ℝ) = -(1 / 2) by norm_num, rh_neg]; ring
  have a3 : ps ((5 / 2 + 3 / 2) / 2) (p / 2) = ps 1 (p / 2) + 2 * rh 2 p := by
    rw [ps_succ' hp2 (show ((5 / 2 + 3 / 2) / 2 : ℝ) = 1 + 1 by norm_num), show rh 1 (p / 2) = rh (2 / 2) (p / 2) by norm_num, rh_half]
  have a4 : ps ((-1 / 2 - 3 / 2) / 2) (p / 2) = ps 1 (p / 2) + 2 * rh 2 p := by
    rw [ps_succ' hp2 (show (1 : ℝ) = 0 + 1 by norm_num), ps_succ' hp2 (show (0 : ℝ) = (-1 / 2 - 3 / 2) / 2 + 1 by norm_num),
      show ((-1 / 2 - 3 / 2) / 2 : ℝ) = -(2 / 2) by norm_num, rh_neg, rh_half]; simp [rh]
  have a5 : ps ((1 / 2 - 3 / 2) / 2) (p / 2) = ps (1 / 2) (p / 2) + 2 * rh 1 p := by
    rw [ps_succ' hp2 (show (1 / 2 : ℝ) = (1 / 2 - 3 / 2) / 2 + 1 by norm_num), show ((1 / 2 - 3 / 2) / 2 : ℝ) = -(1 / 2) by norm_num, rh_neg, rh_half]; ring
  unfold S
  rw [a1, a2, a3, a4, a5, show ((-1 / 2 + 3 / 2) / 2 : ℝ) = 1 / 2 by norm_num, show ((1 / 2 + 3 / 2) / 2 : ℝ) = 1 by norm_num,
    show ((5 / 2 - 3 / 2) / 2 : ℝ) = 1 / 2 by norm_num]
  ring

end LevelCrossing.ThirdPhase
