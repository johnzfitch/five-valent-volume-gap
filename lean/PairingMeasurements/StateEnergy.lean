/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy of an exact wave in one band. A vector that is cut off has the energy of the cutoff
(`ims`), and with the ladder this gives `‖(1 + l_B) χ_k(l_A) w‖ ≤ K n e^{-k}` for the wave `w` (`wave_energy`).
-/
import PairingMeasurements.StateFrame

namespace PairingMeasurements.State

open Finset Radial Wave SectorRow

/-- The energy of a vector that is cut off. -/
theorem ims {n : ℕ} {T : ℕ → ℕ → ℝ} (hT : ∀ i j, T i j = T j i) (h : ℕ → ℝ) (w : ℕ → ℂ) :
    (∑ i ∈ range n, star ((h i : ℂ) * w i) * ∑ j ∈ range n, (T i j : ℂ) * ((h j : ℂ) * w j)).re ≤
      ∑ i ∈ range n, h i ^ 2 * (‖w i‖ * ‖∑ j ∈ range n, (T i j : ℂ) * w j‖) + 1 / 2 * ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w i‖ ^ 2 := by
  set X : ℕ → ℕ → ℝ := fun i j => T i j * (star (w i) * w j).re with hX
  have hXs : ∀ i j, X i j = X j i := fun i j => by
    rw [hX]; dsimp only; rw [hT i j]
    congr 1
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have e1 : (∑ i ∈ range n, star ((h i : ℂ) * w i) * ∑ j ∈ range n, (T i j : ℂ) * ((h j : ℂ) * w j)).re = ∑ i ∈ range n, ∑ j ∈ range n, h i * h j * X i j := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum, Complex.re_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show star ((h i : ℂ) * w i) * ((T i j : ℂ) * ((h j : ℂ) * w j)) = ((h i * h j * T i j : ℝ) : ℂ) * (star (w i) * w j) by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]; push_cast; ring, Complex.re_ofReal_mul, hX]
    ring
  have e2 : ∑ i ∈ range n, ∑ j ∈ range n, h j ^ 2 * X i j = ∑ i ∈ range n, ∑ j ∈ range n, h i ^ 2 * X i j := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hXs]
  have e3 : ∑ i ∈ range n, ∑ j ∈ range n, h i * h j * X i j = ∑ i ∈ range n, ∑ j ∈ range n, h i ^ 2 * X i j - 1 / 2 * ∑ i ∈ range n, ∑ j ∈ range n, (h i - h j) ^ 2 * X i j := by
    have : ∑ i ∈ range n, ∑ j ∈ range n, (h i - h j) ^ 2 * X i j = ∑ i ∈ range n, ∑ j ∈ range n, h i ^ 2 * X i j + ∑ i ∈ range n, ∑ j ∈ range n, h j ^ 2 * X i j -
        2 * ∑ i ∈ range n, ∑ j ∈ range n, h i * h j * X i j := by
      simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [this, e2]; ring
  have e4 : ∀ i ∈ range n, ∑ j ∈ range n, h i ^ 2 * X i j ≤ h i ^ 2 * (‖w i‖ * ‖∑ j ∈ range n, (T i j : ℂ) * w j‖) := fun i _ => by
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have : ∑ j ∈ range n, X i j = (star (w i) * ∑ j ∈ range n, (T i j : ℂ) * w j).re := by
      rw [mul_sum, Complex.re_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [show star (w i) * ((T i j : ℂ) * w j) = (T i j : ℂ) * (star (w i) * w j) by ring, Complex.re_ofReal_mul]
    rw [this]
    refine (Complex.re_le_norm _).trans (le_of_eq ?_)
    rw [norm_mul, norm_star]
  have e5 : ∀ i j, |X i j| ≤ |T i j| * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2 := fun i j => by
    rw [hX]; dsimp only
    rw [abs_mul]
    have h1 : |(star (w i) * w j).re| ≤ ‖w i‖ * ‖w j‖ := (Complex.abs_re_le_norm _).trans (le_of_eq (by rw [norm_mul, norm_star]))
    have h2 : ‖w i‖ * ‖w j‖ ≤ (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2 := by nlinarith [sq_nonneg (‖w i‖ - ‖w j‖)]
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
  have e6 : -∑ i ∈ range n, ∑ j ∈ range n, (h i - h j) ^ 2 * X i j ≤ ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w i‖ ^ 2 := by
    have s1 : ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w j‖ ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w i‖ ^ 2 := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hT j i]; ring
    have s2 : ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w i‖ ^ 2 =
        ∑ i ∈ range n, ∑ j ∈ range n, (h i - h j) ^ 2 * (|T i j| * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) := by
      have : ∑ i ∈ range n, ∑ j ∈ range n, (h i - h j) ^ 2 * (|T i j| * (‖w i‖ ^ 2 + ‖w j‖ ^ 2) / 2) =
          (∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w i‖ ^ 2 + ∑ i ∈ range n, ∑ j ∈ range n, |T i j| * (h i - h j) ^ 2 * ‖w j‖ ^ 2) / 2 := by
        simp only [← sum_add_distrib, sum_div]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      rw [this, s1]; ring
    rw [s2, ← sum_neg_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun j _ => ?_
    have := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans (e5 i j)) (sq_nonneg (h i - h j))
    linarith
  rw [e1, e3]
  linarith [sum_le_sum e4]

/-- The links of the second Casimir. -/
lemma tri_off (D : Dat) {i j : ℕ} (hij : i ≠ j) (hi : i < D.n) (hj : j < D.n) : |tri D i j| ≤ 4 * (D.A * D.C) ∧ (i + 1 ≠ j → j + 1 ≠ i → tri D i j = 0) := by
  have h0 := D.al_nonneg
  have hb := abs_le.1 D.hbe
  have hA : (0 : ℝ) < D.A := by linarith [A_pos D]
  have hAC := D.hC
  have hC : D.A ≤ D.C := D.hC
  have cb : ∀ {i : ℕ}, i + 1 < D.n → D.cb (D.ell i) ≤ 4 * (D.A * D.C) := fun {i} hi => by
    have a1 : (0 : ℝ) ≤ i := i.cast_nonneg
    have a2 : (i : ℝ) + 1 + 1 ≤ D.n := by exact_mod_cast hi
    have a3 : D.ell i = D.al + i := rfl
    have a4 : D.A = D.al + D.n := rfl
    unfold Dat.cb
    set l := D.ell i
    have b1 : (l + 1 + D.al) * (l + 1 + D.be) ≤ (2 * (l + 1)) * (2 * l + 2) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have b2 : (D.A - l - 1) * (D.C + l + 1) ≤ D.A * (2 * D.C) := mul_le_mul (by linarith) (by linarith) (by linarith) hA.le
    rw [mul_assoc, div_le_iff₀ (by nlinarith)]
    refine (mul_le_mul b1 b2 (mul_nonneg (by linarith) (by linarith)) (by nlinarith)).trans ?_
    have hp : 0 ≤ D.A * D.C := mul_nonneg hA.le (hA.le.trans hC)
    have : (2 * (l + 1)) * (2 * l + 2) ≤ 2 * (2 * (l + 1) * (2 * l + 1)) := by nlinarith
    nlinarith
  have ca : ∀ {i : ℕ}, i + 1 < D.n → D.ca (D.ell (i + 1)) ≤ 4 * (D.A * D.C) := fun {i} hi => by
    have a1 : (0 : ℝ) ≤ i := i.cast_nonneg
    have a2 : (i : ℝ) + 1 + 1 ≤ D.n := by exact_mod_cast hi
    have a3 : D.ell (i + 1) = D.al + (i + 1) := by unfold Dat.ell; push_cast; ring
    have a4 : D.A = D.al + D.n := rfl
    unfold Dat.ca
    set l := D.ell (i + 1)
    have b1 : (l - D.al) * (l - D.be) ≤ l * (2 * l) := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have b2 : (D.A + l) * (D.C - l) ≤ (2 * D.A) * D.C := mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    rw [mul_assoc, div_le_iff₀ (by nlinarith)]
    refine (mul_le_mul b1 b2 (mul_nonneg (by linarith) (by linarith)) (by nlinarith)).trans ?_
    have hp : 0 ≤ D.A * D.C := mul_nonneg hA.le (hA.le.trans hC)
    have h5 : l * (2 * l) ≤ 2 * l * (2 * l + 1) := by nlinarith
    have h6 := mul_le_mul_of_nonneg_right h5 hp
    have h7 : 0 ≤ 2 * l * (2 * l + 1) * (D.A * D.C) := mul_nonneg (by nlinarith) hp
    linarith
  have hp : 0 ≤ 4 * (D.A * D.C) := by have := mul_nonneg hA.le (hA.le.trans hC); linarith
  have sq : ∀ {i : ℕ}, i + 1 < D.n → √(D.cb (D.ell i) * D.ca (D.ell (i + 1))) ≤ 4 * (D.A * D.C) := fun {i} hi => by
    refine Real.sqrt_le_iff.2 ⟨hp, ?_⟩
    rw [sq]; exact mul_le_mul (cb hi) (ca hi) (D.ca_pos hi).le hp
  unfold tri
  rw [ite_eq_right hij]
  constructor
  · split_ifs with h1 h2
    · subst h1; rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]; exact sq hj
    · subst h2; rw [abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]; exact sq hi
    · rw [abs_zero]; exact hp
  · intro h1 h2
    rw [ite_eq_right (Ne.symm h1), ite_eq_right (Ne.symm h2)]

lemma tri_symm (D : Dat) (i j : ℕ) : tri D i j = tri D j i := by
  unfold tri
  rcases lt_trichotomy i j with h | rfl | h
  · rw [ite_eq_right h.ne, ite_eq_right h.ne']
    split_ifs <;> first | rfl | omega
  · rfl
  · rw [ite_eq_right h.ne', ite_eq_right h.ne]
    split_ifs <;> first | rfl | omega

end PairingMeasurements.State
