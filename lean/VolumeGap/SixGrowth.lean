/-
The growth of the six-valent chain (Appendix H of "The Volume Gap at Five-Valent Vertices"), run from the
right end to the left: two real sequences `a`, `b` with `a (j-1) ≥ w j (a j - b j)`, `b (j-1) ≤ a j / w j`,
where `w j = y_j / x`. The ratio `b / a` stays small, so `a` grows like the product of the `w j`.
-/
import Mathlib

namespace VolumeGap

open Finset

/-- `(y_j / x)²`. -/
noncomputable def sixW (n j : ℝ) : ℝ := j * (j + 1) * (n + 1 - j) * (n + 2 + j) / (n * (n + 2))

lemma sixW_pos {n j : ℝ} (hj : 0 < j) (hn : j ≤ n) : 0 < sixW n j := by
  unfold sixW
  have : 0 < n + 1 - j := by linarith
  have : 0 < n := by linarith
  positivity

lemma six_step {n j : ℝ} (hj : 0 ≤ j) (hn : j + 1 ≤ n) :
    (n - j) / (n + 1 - j) * (j * (j + 4) / ((j + 1) * (j + 3))) ≤ 1 - 5 / 4 / sixW n (j + 1) := by
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ n = j + 1 + v := ⟨n - j - 1, by linarith, by ring⟩
  have e : 1 - 5 / 4 / sixW (j + 1 + v) (j + 1) -
      (j + 1 + v - j) / (j + 1 + v + 1 - j) * (j * (j + 4) / ((j + 1) * (j + 3))) =
      (8*j^4*v + 8*j^4 + 4*j^3*v^2 + 63*j^3*v + 54*j^3 + 38*j^2*v^2 + 201*j^2*v + 138*j^2 + 7*j*v^3 +
        104*j*v^2 + 297*j*v + 170*j + 9*v^3 + 78*v^2 + 171*v + 102) /
      (4 * (j + 1) * (j + 2) * (j + 3) * (v + 1) * (v + 2) * (2 * j + v + 4)) := by
    unfold sixW
    rw [show j + 1 + v - j = v + 1 by ring, show j + 1 + v + 1 - j = v + 2 by ring,
      show j + 1 + v + 1 - (j + 1) = v + 1 by ring, show j + 1 + v + 2 + (j + 1) = 2 * j + v + 4 by ring,
      show j + 1 + 1 = j + 2 by ring]
    field_simp
    ring
  have : 0 ≤ 1 - 5 / 4 / sixW (j + 1 + v) (j + 1) -
      (j + 1 + v - j) / (j + 1 + v + 1 - j) * (j * (j + 4) / ((j + 1) * (j + 3))) := by
    rw [e]; positivity
  linarith

lemma six_small {n j : ℝ} (hj : 2 ≤ j) (hn : j + 1 ≤ n) : 5 / 4 / sixW n (j + 1) ≤ 1 / 5 := by
  rw [div_le_iff₀ (sixW_pos (by linarith) hn)]
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 ≤ u ∧ j = 2 + u := ⟨j - 2, by linarith, by ring⟩
  obtain ⟨v, hv, rfl⟩ : ∃ v, 0 ≤ v ∧ n = 2 + u + 1 + v := ⟨n - (2 + u) - 1, by linarith, by ring⟩
  unfold sixW
  rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
  have : 0 ≤ 8*u^3*v + 8*u^3 + 4*u^2*v^2 + 92*u^2*v + 63*u^2 + 28*u*v^2 + 298*u*v + 120*u + 23*v^2 +
    232*v + 9 := by positivity
  nlinarith

/-- The two sequences, with `k = n - j - 1`. -/
theorem six_growth {n : ℕ} {w a b : ℕ → ℝ} (hw0 : ∀ j, 1 ≤ j → j ≤ n → 0 < w j)
    (hw : ∀ j, 1 ≤ j → j ≤ n → w j ^ 2 = sixW n j) (han : a n = 1) (hbn : b n = 0)
    (ha : ∀ j < n, w (j + 1) * (a (j + 1) - b (j + 1)) ≤ a j)
    (hb : ∀ j < n, b j ≤ a (j + 1) / w (j + 1)) :
    ∀ k j : ℕ, j + k + 1 = n →
      ((j : ℝ) + 1) / (j + 4) / (n - j) * ∏ i ∈ Ico j n, w (i + 1) ≤ a j ∧ 0 < a j ∧
        (1 ≤ j → b j ≤ 5 / 4 / sixW n (j + 1) * a j) := by
  intro k
  induction k with
  | zero =>
    rintro j hj
    obtain rfl : n = j + 1 := by omega
    have h0 := hw0 (j + 1) (by omega) le_rfl
    have h1 := ha j (by omega)
    have h2 := hb j (by omega)
    rw [han, hbn, sub_zero, mul_one] at h1
    rw [han] at h2
    have hs := hw (j + 1) (by omega) le_rfl
    have hc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    refine ⟨?_, by linarith, fun _ => ?_⟩
    · rw [show Ico j (j + 1) = {j} by simp, prod_singleton, hc, show (j : ℝ) + 1 - j = 1 by ring, div_one]
      have : ((j : ℝ) + 1) / (j + 4) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      nlinarith
    · rw [← hc, ← hs]
      calc b j ≤ 1 / w (j + 1) := h2
        _ ≤ 5 / 4 / w (j + 1) ^ 2 * w (j + 1) := by
          rw [div_le_iff₀ h0]; field_simp; norm_num
        _ ≤ _ := by gcongr
  | succ k ih =>
    rintro j hj
    obtain ⟨i1, i2, i3⟩ := ih (j + 1) (by omega)
    have i3 := i3 (by omega)
    have h0 := hw0 (j + 1) (by omega) (by omega)
    have h1 := ha j (by omega)
    have h2 := hb j (by omega)
    have hs := hw (j + 1) (by omega) (by omega)
    have hc : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
    have hn : (j : ℝ) + 1 + 1 ≤ n := by exact_mod_cast (show j + 1 + 1 ≤ n by omega)
    rw [hc] at i1 i3 hs
    have st := six_step (n := n) (j := (j : ℝ) + 1) (by positivity) hn
    set θ := 5 / 4 / sixW n ((j : ℝ) + 1 + 1)
    have hnj : 0 < (n : ℝ) - j - 1 := by linarith
    have hpos : 0 < 1 - θ := by
      refine lt_of_lt_of_le ?_ st
      have : 0 < (n : ℝ) + 1 - (j + 1) := by linarith
      have : 0 < (n : ℝ) - (j + 1) := by linarith
      positivity
    have h3 : w (j + 1) * ((1 - θ) * a (j + 1)) ≤ a j := by
      refine le_trans ?_ h1
      gcongr
      linarith
    have hP : 0 < ∏ i ∈ Ico (j + 1) n, w (i + 1) := prod_pos fun i hi =>
      hw0 _ (by omega) (by have := (mem_Ico.1 hi).2; omega)
    refine ⟨?_, lt_of_lt_of_le (by positivity) h3, fun hj1 => ?_⟩
    · rw [prod_eq_prod_Ico_succ_bot (by omega)]
      refine le_trans ?_ h3
      have e : ((j : ℝ) + 1) / (j + 4) / (n - j) =
          ((n - (j + 1)) / (n + 1 - (j + 1)) * (((j : ℝ) + 1) * (j + 1 + 4) / ((j + 1 + 1) * (j + 1 + 3)))) *
            (((j : ℝ) + 1 + 1) / (j + 1 + 4) / (n - (j + 1))) := by
        have : (n : ℝ) - (j + 1) ≠ 0 := by linarith
        have : (n : ℝ) + 1 - (j + 1) ≠ 0 := by linarith
        have : (n : ℝ) - j ≠ 0 := by linarith
        rw [show (n : ℝ) + 1 - (j + 1) = n - j by ring, show (j : ℝ) + 1 + 3 = j + 4 by ring]
        field_simp
      rw [e]
      have h5 : 0 ≤ (((j : ℝ) + 1 + 1) / (j + 1 + 4) / (n - (j + 1))) := by
        have : 0 < (n : ℝ) - (j + 1) := by linarith
        positivity
      calc _ = w (j + 1) * (((n - (j + 1)) / (n + 1 - (j + 1)) *
            (((j : ℝ) + 1) * (j + 1 + 4) / ((j + 1 + 1) * (j + 1 + 3)))) *
            ((((j : ℝ) + 1 + 1) / (j + 1 + 4) / (n - (j + 1))) * ∏ i ∈ Ico (j + 1) n, w (i + 1))) := by ring
        _ ≤ _ := by gcongr
    · have hj2 : (2 : ℝ) ≤ (j : ℝ) + 1 := by
        have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
        linarith
      have hθ : θ ≤ 1 / 5 := six_small hj2 hn
      have h4 : w (j + 1) * (4 / 5 * a (j + 1)) ≤ a j := by
        refine le_trans ?_ h3
        gcongr
        linarith
      rw [← hs]
      calc b j ≤ a (j + 1) / w (j + 1) := h2
        _ = 5 / 4 / w (j + 1) ^ 2 * (w (j + 1) * (4 / 5 * a (j + 1))) := by field_simp
        _ ≤ _ := by gcongr

lemma six_prod (n m : ℕ) (hm : m ≤ n) :
    ∏ j ∈ range m, (((j : ℝ) + 1) * (j + 2) * ((n : ℝ) - j)) =
      m.factorial * (m + 1).factorial * (n.factorial / (n - m).factorial) := by
  induction m with
  | zero => simp [n.factorial_ne_zero]
  | succ m ih =>
    rw [prod_range_succ, ih (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, n = m + 1 + d := ⟨n - (m + 1), by omega⟩
    rw [show m + 1 + d - m = d + 1 by omega, show m + 1 + d - (m + 1) = d by omega, Nat.factorial_succ (m + 1),
      Nat.factorial_succ m, Nat.factorial_succ d]
    push_cast
    have : ((d.factorial : ℕ) : ℝ) ≠ 0 := by exact_mod_cast d.factorial_ne_zero
    field_simp
    ring

/-- The left end of the chain. -/
theorem six_growth_end {n : ℕ} (hn : 1 ≤ n) {w a b : ℕ → ℝ} (hw0 : ∀ j, 1 ≤ j → j ≤ n → 0 < w j)
    (hw : ∀ j, 1 ≤ j → j ≤ n → w j ^ 2 = sixW n j) (han : a n = 1) (hbn : b n = 0)
    (ha : ∀ j < n, w (j + 1) * (a (j + 1) - b (j + 1)) ≤ a j)
    (hb : ∀ j < n, b j ≤ a (j + 1) / w (j + 1)) :
    0 < a 0 ∧ (n.factorial : ℝ) ^ 2 * (n + 1).factorial ≤ a 0 ^ 2 * (16 * n ^ 2 * ((n : ℝ) + 2) ^ n) := by
  obtain ⟨h1, h2, -⟩ := six_growth hw0 hw han hbn ha hb (n - 1) 0 (by omega)
  refine ⟨h2, ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hP : 0 < ∏ i ∈ Ico 0 n, w (i + 1) := prod_pos fun i hi =>
    hw0 _ (by omega) (by have := (mem_Ico.1 hi).2; omega)
  have h3 : ∏ i ∈ Ico 0 n, w (i + 1) ≤ a 0 * (4 * n) := by
    have e : ((0 : ℕ) + 1 : ℝ) / ((0 : ℕ) + 4) / (n - (0 : ℕ)) * ∏ i ∈ Ico 0 n, w (i + 1) =
        (∏ i ∈ Ico 0 n, w (i + 1)) / (4 * n) := by
      push_cast; rw [sub_zero]; field_simp; ring
    rw [e, div_le_iff₀ (by positivity)] at h1
    exact h1
  have h4 : (n.factorial : ℝ) ^ 2 * (n + 1).factorial / ((n : ℝ) + 2) ^ n ≤ (∏ i ∈ Ico 0 n, w (i + 1)) ^ 2 := by
    have := six_prod n n le_rfl
    rw [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, div_one] at this
    rw [show (n.factorial : ℝ) ^ 2 * (n + 1).factorial = n.factorial * (n + 1).factorial * n.factorial by ring,
      ← this, ← prod_pow, ← Finset.range_eq_Ico, div_eq_mul_inv, ← inv_pow,
      show (((n : ℝ) + 2)⁻¹) ^ n = ∏ _j ∈ range n, ((n : ℝ) + 2)⁻¹ by simp, ← prod_mul_distrib]
    refine prod_le_prod₀ (fun j hj => ?_) fun j hj => ?_
    · have : (j : ℝ) + 1 ≤ n := by exact_mod_cast mem_range.1 hj
      have : 0 < (n : ℝ) - j := by linarith
      positivity
    · have hj' := mem_range.1 hj
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj'
      have h6 : 0 < (n : ℝ) - j := by linarith
      rw [hw (j + 1) (by omega) (by omega), sixW]
      push_cast
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (n : ℝ) * (n + 2) ≤ (n + 2 + (j + 1)) * (n + 2) := by gcongr; linarith
      calc _ = ((j : ℝ) + 1) * (j + 2) * (n - j) * (n * (n + 2)) := by ring
        _ ≤ ((j : ℝ) + 1) * (j + 2) * (n - j) * ((n + 2 + (j + 1)) * (n + 2)) := by gcongr
        _ = _ := by ring
  rw [div_le_iff₀ (by positivity)] at h4
  calc _ ≤ _ := h4
    _ ≤ (a 0 * (4 * n)) ^ 2 * ((n : ℝ) + 2) ^ n := by gcongr
    _ = _ := by ring

end VolumeGap
