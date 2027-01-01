/-
The energy controls the differences `|√(1+i) v_i - √(1+j) v_j|²` for labels of comparable size, with the weight `1 / |i - j|`.
-/
import PairingMeasurements.FrameSlow

namespace PairingMeasurements.Frame

open Finset Radial SectorRow Box Wave PairingMeasurements.Positive

variable {D D' : Dat} {P P' : ℕ → ℕ → ℝ} {al be Δ : ℝ}

/-- The form of `D = log (1 + l) + log (1 + k) - L`. -/
noncomputable def En (D : Dat) (P : ℕ → ℕ → ℝ) (L : ℝ) (v : ℕ → ℂ) : ℝ :=
  ∑ i ∈ range D.n, Real.log (1 + D.ell i) * ‖v i‖ ^ 2 + ∑ κ ∈ range D.n, Real.log (1 + D.kay κ) * ‖tv D P v κ‖ ^ 2 - L * nsq D v

/-- `1 / √(1 + i)`. -/
noncomputable def ee (i : ℕ) : ℝ := 1 / √(1 + (i : ℝ))

lemma ee_pos (i : ℕ) : 0 < ee i := by unfold ee; positivity

lemma ee_sq (i : ℕ) : ee i ^ 2 = 1 / (1 + i) := by unfold ee; rw [div_pow, Real.sq_sqrt (by positivity), one_pow]

/-- The pairs of labels with comparable size. -/
def near (i j : ℕ) : Prop := j < i ∧ Real.log (1 + (i : ℝ)) - Real.log (1 + j) ≤ 1

lemma near_le {i j : ℕ} (h : near i j) : (1 : ℝ) + i ≤ 3 * (1 + j) := by
  have hx := h.2
  have a1 := Real.exp_le_exp.2 hx
  have hj0 := j.cast_nonneg (α := ℝ)
  have hi0 := i.cast_nonneg (α := ℝ)
  rw [Real.exp_sub, Real.exp_log (by linarith), Real.exp_log (by linarith), div_le_iff₀ (by linarith)] at a1
  have := Real.exp_one_lt_d9
  nlinarith

/-- One square with two different weights. -/
lemma swap {p q e f : ℝ} (hp : 0 < p) (hq : 0 < q) (he : 0 < e) (hf : 0 < f) (a b : ℂ) :
    e * f * ‖a / e - b / f‖ ^ 2 - |f / e - q / p| * ‖a‖ ^ 2 - |e / f - p / q| * ‖b‖ ^ 2 ≤ p * q * ‖a / p - b / q‖ ^ 2 := by
  have key : ∀ p q : ℝ, 0 < p → 0 < q → p * q * ‖a / p - b / q‖ ^ 2 = q / p * ‖a‖ ^ 2 + p / q * ‖b‖ ^ 2 - 2 * (star a * b).re := fun p q hp hq => by
    have e1 : a / p - b / q = ((1 / p : ℝ) : ℂ) * a - ((1 / q : ℝ) : ℂ) * b := by push_cast; ring
    rw [e1]
    simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
    field_simp; ring
  rw [key p q hp hq, key e f he hf]
  have a1 := mul_le_mul_of_nonneg_right (le_abs_self (f / e - q / p)) (sq_nonneg ‖a‖)
  have a2 := mul_le_mul_of_nonneg_right (le_abs_self (e / f - p / q)) (sq_nonneg ‖b‖)
  linarith

/-- The two ratios. -/
lemma ratios {D : Dat} {s K : ℝ} (hK : 0 ≤ K) {i j : ℕ} (h : near i j) (hi : 0 < om0 D s i) (hj : 0 < om0 D s j) (hs : |Real.log (om0 D s i) - Real.log (om0 D s j)| ≤ K * ((i : ℝ) - j) / (1 + j)) :
    |ee j / ee i - om0 D s j / om0 D s i| ≤ Real.exp (2 * K + 1) * (K + 1) * (((i : ℝ) - j) / (1 + j)) ∧ |ee i / ee j - om0 D s i / om0 D s j| ≤ Real.exp (2 * K + 1) * (K + 1) * (((i : ℝ) - j) / (1 + j)) := by
  have h3 := near_le h
  have hj0 := j.cast_nonneg (α := ℝ)
  have hi0 := i.cast_nonneg (α := ℝ)
  have hji : (j : ℝ) < i := by exact_mod_cast h.1
  have hr : ((i : ℝ) - j) / (1 + j) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hr0 : 0 ≤ ((i : ℝ) - j) / (1 + j) := div_nonneg (by linarith) (by linarith)
  have he : ∀ i : ℕ, Real.log (ee i) = -(Real.log (1 + i) / 2) := fun i => by
    unfold ee; rw [Real.log_div one_ne_zero (by positivity), Real.log_one, Real.log_sqrt (by positivity)]; ring
  have hx := log_ratio (show (0 : ℝ) < 1 + i by linarith) (show (0 : ℝ) < 1 + j by linarith)
  rw [min_eq_right (by linarith), show (1 : ℝ) + i - (1 + j) = i - j by ring, abs_of_pos (show (0 : ℝ) < i - j by linarith)] at hx
  have hs' : |Real.log (om0 D s i) - Real.log (om0 D s j)| ≤ K * (((i : ℝ) - j) / (1 + j)) := by rw [← mul_div_assoc]; exact hs
  have hu := abs_le.1 hs'
  have hw := abs_le.1 hx
  have hKr : K * (((i : ℝ) - j) / (1 + j)) ≤ 2 * K := by nlinarith
  have q : ∀ a b : ℝ, 0 < a → 0 < b → a / b = Real.exp (Real.log a - Real.log b) := fun a b ha hb => by rw [Real.exp_sub, Real.exp_log ha, Real.exp_log hb]
  have fin : ∀ A B : ℝ, A ≤ 2 * K + 1 → B ≤ 2 * K + 1 → |A - B| ≤ (K + 1) * (((i : ℝ) - j) / (1 + j)) → |Real.exp A - Real.exp B| ≤ Real.exp (2 * K + 1) * (K + 1) * (((i : ℝ) - j) / (1 + j)) := fun A B hA hB h => by
    rw [mul_assoc]; exact (exp_lip hA hB).trans (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
  constructor
  · rw [q _ _ (ee_pos j) (ee_pos i), q _ _ hj hi, he, he]
    refine fin _ _ (by linarith [hw.1, hw.2]) (by linarith [hu.1, hu.2]) ?_
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2]
  · rw [q _ _ (ee_pos i) (ee_pos j), q _ _ hi hj, he, he]
    refine fin _ _ (by linarith [hw.1, hw.2]) (by linarith [hu.1, hu.2]) ?_
    rw [abs_le]; constructor <;> linarith [hu.1, hu.2, hw.1, hw.2]

open Classical in
/-- The sum of the squares of the differences. -/
noncomputable def J (m : ℕ) (v : ℕ → ℂ) : ℝ := ∑ i ∈ range m, ∑ j ∈ range m, if near i j then ee i * ee j * ‖v i / ee i - v j / ee j‖ ^ 2 / ((i : ℝ) - j) else 0

open Classical in
lemma losses (m : ℕ) (v : ℕ → ℂ) : ∑ i ∈ range m, ∑ j ∈ range m, (if near i j then (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / (1 + (j : ℝ)) else 0) ≤ 5 * ∑ i ∈ range m, ‖v i‖ ^ 2 := by
  have e : ∀ i j, (if near i j then (‖v i‖ ^ 2 + ‖v j‖ ^ 2) / (1 + (j : ℝ)) else 0) = (if near i j then ‖v i‖ ^ 2 / (1 + (j : ℝ)) else 0) + (if near i j then ‖v j‖ ^ 2 / (1 + (j : ℝ)) else 0) := fun i j => by
    split_ifs <;> ring
  simp only [e, sum_add_distrib]
  have h1 : ∑ i ∈ range m, ∑ j ∈ range m, (if near i j then ‖v i‖ ^ 2 / (1 + (j : ℝ)) else 0) ≤ 3 * ∑ i ∈ range m, ‖v i‖ ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have a1 : ∀ j ∈ range m, (if near i j then ‖v i‖ ^ 2 / (1 + (j : ℝ)) else 0) ≤ if j < i then ‖v i‖ ^ 2 * (3 / (1 + i)) else 0 := fun j _ => by
      by_cases h : near i j
      · rw [ite_eq_left h, ite_eq_left h.1, div_eq_mul_inv]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith [near_le h]
      · rw [ite_eq_right h]; split_ifs <;> positivity
    refine (sum_le_sum a1).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have a2 : ((filter (fun j => j < i) (range m)).card : ℝ) ≤ i := by
      have : (filter (fun j => j < i) (range m)).card ≤ (range i).card := card_le_card fun j hj => mem_range.2 (mem_filter.1 hj).2
      rw [card_range] at this; exact_mod_cast this
    calc _ ≤ (i : ℝ) * (‖v i‖ ^ 2 * (3 / (1 + i))) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = 3 * ‖v i‖ ^ 2 * (i / (1 + i)) := by ring
      _ ≤ 3 * ‖v i‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by rw [div_le_one (by positivity)]; linarith) (by positivity)
      _ = _ := mul_one _
  have h2 : ∑ i ∈ range m, ∑ j ∈ range m, (if near i j then ‖v j‖ ^ 2 / (1 + (j : ℝ)) else 0) ≤ 2 * ∑ i ∈ range m, ‖v i‖ ^ 2 := by
    rw [sum_comm, mul_sum]
    refine sum_le_sum fun j hj => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have a2 : ((filter (fun i => near i j) (range m)).card : ℝ) ≤ 2 * (1 + j) := by
      have : (filter (fun i => near i j) (range m)).card ≤ (Ico (j + 1) (3 * j + 3)).card := card_le_card fun i hi => by
        have h := (mem_filter.1 hi).2
        have h3 := near_le h
        have h4 : i ≤ 3 * j + 2 := by
          have : (i : ℝ) ≤ (3 * j + 2 : ℕ) := by push_cast; linarith
          exact_mod_cast this
        exact mem_Ico.2 ⟨h.1, by omega⟩
      rw [Nat.card_Ico, show 3 * j + 3 - (j + 1) = 2 * (1 + j) by omega] at this
      exact_mod_cast this
    calc _ ≤ 2 * (1 + (j : ℝ)) * (‖v j‖ ^ 2 / (1 + j)) := mul_le_mul_of_nonneg_right a2 (by positivity)
      _ = _ := by field_simp
  linarith

end PairingMeasurements.Frame
