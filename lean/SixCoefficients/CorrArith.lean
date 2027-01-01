/-
"Six Coefficients of One Level" (`six.tex`), Section 2: the number `κ / r²` determines the frequency, and the irrationality of the second correction.
-/
import Mathlib

namespace SixCoefficients.Corr

/-- A number whose multiple by a rational is `q + κ ζ` with `κ ≠ 0` is irrational. -/
lemma irrational_of_form {ζ b : ℝ} (hζ : Irrational ζ) {c q κ : ℚ} (hκ : κ ≠ 0) (h : c * b = q + κ * ζ) : Irrational b := by
  rintro ⟨x, rfl⟩
  refine hζ ⟨(c * x - q) / κ, ?_⟩
  have : (κ : ℝ) ≠ 0 := by exact_mod_cast hκ
  push_cast
  rw [h]
  field_simp
  ring

/-- Equal numbers `b` have equal quotients `κ / R²`. -/
lemma quotients_eq {ζ b : ℝ} (hζ : Irrational ζ) {c c' q q' κ κ' : ℚ} (h : c * b = q + κ * ζ) (h' : c' * b = q' + κ' * ζ) :
    κ * c' = κ' * c := by
  by_contra hne
  have hne' : (κ : ℝ) * c' - κ' * c ≠ 0 := by
    rw [sub_ne_zero]
    exact_mod_cast hne
  refine hζ ⟨(c * q' - c' * q) / (κ * c' - κ' * c), ?_⟩
  push_cast
  rw [div_eq_iff hne']
  linear_combination (c' : ℝ) * h - c * h'

/-- `a x² = b y²` forces `a b` to be a square. -/
lemma isSquare_mul {a b x y : ℕ} (hy : 0 < y) (h : a * x ^ 2 = b * y ^ 2) : IsSquare (a * b) := by
  have h1 : (a * x) ^ 2 = (a * b) * y ^ 2 := by linear_combination a * h
  obtain ⟨k, hk⟩ : y ∣ a * x := (Nat.pow_dvd_pow_iff two_ne_zero).1 ⟨a * b, by rw [h1, mul_comm]⟩
  refine ⟨k, Nat.eq_of_mul_eq_mul_right (pow_pos hy 2) ?_⟩
  rw [← h1, hk]
  ring

lemma not_isSquare {n : ℕ} (k : ℕ) (h1 : k * k < n) (h2 : n < (k + 1) * (k + 1)) : ¬IsSquare n := by
  rintro ⟨j, rfl⟩
  have h3 := Nat.mul_self_lt_mul_self_iff.1 h1
  have h4 := Nat.mul_self_lt_mul_self_iff.1 h2
  omega

/-- The coefficient `κ`. -/
def kap (R h : ℕ) : ℚ := if Even R then 13 / 2 - 3 * h else 50

lemma kap_ne_zero (R : ℕ) {h : ℕ} (hh : h ≤ 3) : kap R h ≠ 0 := by
  rw [kap]
  interval_cases h <;> split_ifs <;> norm_num

/-- `κ / R²` determines `R`. -/
theorem frequency_of_quotient {R R' h h' : ℕ} (hR : 0 < R) (hR' : 0 < R') (hh : h ≤ 3) (hh' : h' ≤ 3)
    (e : kap R h * (6 * (R' : ℚ) ^ 2) = kap R' h' * (6 * (R : ℚ) ^ 2)) : R = R' := by
  have hr : (0 : ℚ) < (R : ℚ) ^ 2 := by positivity
  have hr' : (0 : ℚ) < (R' : ℚ) ^ 2 := by positivity
  have same : (R' : ℚ) ^ 2 = (R : ℚ) ^ 2 → R = R' := fun h => by
    have h1 : R' ^ 2 = R ^ 2 := by exact_mod_cast h
    exact (Nat.pow_left_injective two_ne_zero h1).symm
  have bad : ∀ a b k : ℕ, k * k < a * b → a * b < (k + 1) * (k + 1) → (a : ℚ) * (R' : ℚ) ^ 2 = b * (R : ℚ) ^ 2 → R = R' :=
    fun a b k h1 h2 h3 => absurd (isSquare_mul hR (by exact_mod_cast h3)) (not_isSquare k h1 h2)
  have ten : ∀ {x y : ℕ}, ¬Even x → Even y → (100 : ℚ) * (y : ℚ) ^ 2 = (x : ℚ) ^ 2 → R = R' := fun {x y} h1 _ h3 => by
    have h4 : (10 * y) ^ 2 = x ^ 2 := by
      have : 100 * y ^ 2 = x ^ 2 := by exact_mod_cast h3
      rw [← this]; ring
    have h5 := Nat.pow_left_injective two_ne_zero h4
    exact absurd (show Even x from ⟨5 * y, by rw [← show 10 * y = x from h5]; ring⟩) h1
  rw [kap, kap] at e
  split_ifs at e with c c' c'
  · interval_cases h <;> interval_cases h' <;> push_cast at e <;>
      first
      | exact same (by linarith)
      | exact bad 13 7 9 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 7 13 9 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 13 1 3 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 1 13 3 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 7 1 2 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 1 7 2 (by norm_num) (by norm_num) (by push_cast; linarith)
  · interval_cases h <;> push_cast at e <;>
      first
      | (exfalso; linarith)
      | exact bad 13 100 36 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 7 100 26 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact ten c' c (by linarith)
  · interval_cases h' <;> push_cast at e <;>
      first
      | (exfalso; linarith)
      | exact bad 100 13 36 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact bad 100 7 26 (by norm_num) (by norm_num) (by push_cast; linarith)
      | exact ten c c' (by linarith)
  · exact same (by linarith)

end SixCoefficients.Corr
