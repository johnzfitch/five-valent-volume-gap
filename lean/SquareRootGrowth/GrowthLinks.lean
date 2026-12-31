/-
"Square-root growth on the half-step family", Section 2: the size of the diagonal `D²`, equation (5), and of the links.
-/
import SquareRootGrowth.GrowthGrid

namespace SquareRootGrowth

open Finset UniformGap

/-- `(U τ h r)^{1/2}` at a source. -/
noncomputable def rn (K i l : ℕ) : ℝ := √((2 * i) * (2 * i + 2 * K) * (2 * K - 2 * l + 1) * (2 * l))
/-- `(U τ h r)^{1/2}` at an output. -/
noncomputable def rc (K i l : ℕ) : ℝ := √((2 * i + 1) * (2 * i + 2 * K + 1) * (2 * K - 2 * l) * (2 * l + 1))

lemma dd_two (r s t : ℕ) (h : 1 ≤ s + t) :
    √(((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1)) / 2 ≤ dd r s t ∧
      dd r s t ≤ √(((r : ℝ) + 1) * (r + s + t + 2) * (s + 1) * (t + 1)) := by
  refine ⟨?_, Real.le_sqrt_of_sq_le (dd_sq_le r s t)⟩
  rw [div_le_iff₀ two_pos]
  refine Real.sqrt_le_iff.2 ⟨by have := dd_pos r s t; positivity, ?_⟩
  have := dd_sq_ge_rho (r := r) h
  nlinarith

lemma Dn_bounds {K i l : ℕ} (hi : 1 ≤ i) (hl : 1 ≤ l) (hK : l ≤ K) :
    rn K i l / 2 ≤ Dn K i l ∧ Dn K i l ≤ rn K i l := by
  have h := dd_two (2 * i - 1) (2 * K - 2 * l) (2 * l - 1) (by omega)
  have e1 : ((2 * i - 1 : ℕ) : ℝ) = 2 * i - 1 := by push_cast [show 1 ≤ 2 * i by omega]; ring
  have e2 : ((2 * K - 2 * l : ℕ) : ℝ) = 2 * K - 2 * l := by push_cast [show 2 * l ≤ 2 * K by omega]; ring
  have e3 : ((2 * l - 1 : ℕ) : ℝ) = 2 * l - 1 := by push_cast [show 1 ≤ 2 * l by omega]; ring
  rw [e1, e2, e3] at h
  unfold rn Dn
  convert h using 4 <;> ring_nf

lemma Dc_bounds {K i l : ℕ} (hK : l < K) : rc K i l / 2 ≤ Dc K i l ∧ Dc K i l ≤ rc K i l := by
  have h := dd_two (2 * i) (2 * K - 1 - 2 * l) (2 * l) (by omega)
  have e2 : ((2 * K - 1 - 2 * l : ℕ) : ℝ) = 2 * K - 1 - 2 * l := by
    rw [Nat.sub_sub]; push_cast [show 1 + 2 * l ≤ 2 * K by omega]; ring
  rw [e2] at h
  unfold rc Dc
  push_cast at h
  convert h using 4 <;> ring_nf

/-! ### The links -/

lemma lx_sq {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) :
    lx a n ^ 2 = ((a : ℝ) ^ 2 - n ^ 2) / 4 + ((a : ℝ) ^ 2 - n ^ 2) / (4 * (4 * n ^ 2 - 1)) := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ a := by exact_mod_cast h2
  have h3 : (0 : ℝ) < 4 * n ^ 2 - 1 := by nlinarith
  unfold lx
  rw [Real.sq_sqrt (div_nonneg (mul_nonneg (by nlinarith) (by positivity)) h3.le),
    div_add_div _ _ (by norm_num) (by positivity), div_eq_div_iff h3.ne' (by positivity)]
  ring

lemma ly_sq {a : ℕ} {t : ℝ} (h : t ^ 2 ≤ ((a : ℝ) - 1 / 2) ^ 2) :
    ly a t ^ 2 = (((a : ℝ) - 1 / 2) ^ 2 - t ^ 2) / 4 := by
  unfold ly; rw [div_pow, Real.sq_sqrt (by linarith)]; norm_num

lemma lx_nonneg (a n : ℕ) : 0 ≤ lx a n := Real.sqrt_nonneg _
lemma ly_nonneg (a : ℕ) (t : ℝ) : 0 ≤ ly a t := by unfold ly; positivity

lemma dev_of_sq {x a e : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (h : |x ^ 2 - a ^ 2 / 4| ≤ e * a / 2) : |x - a / 2| ≤ e := by
  have h1 : x ^ 2 - a ^ 2 / 4 = (x - a / 2) * (x + a / 2) := by ring
  rw [h1, abs_mul, abs_of_pos (by linarith : 0 < x + a / 2)] at h
  have h2 : |x - a / 2| * (a / 2) ≤ |x - a / 2| * (x + a / 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  by_contra hc
  push Not at hc
  nlinarith

/-- `|x_n - a/2| ≤ n²/a + a/n²`. -/
lemma lx_dev {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) : |lx a n - a / 2| ≤ (n : ℝ) ^ 2 / a + a / n ^ 2 := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ a := by exact_mod_cast h2
  have ha : (0 : ℝ) < a := by linarith
  refine dev_of_sq (lx_nonneg _ _) ha ?_
  rw [lx_sq h1 h2]
  have h3 : (3 : ℝ) * n ^ 2 ≤ 4 * n ^ 2 - 1 := by nlinarith
  have h4 : ((a : ℝ) ^ 2 - n ^ 2) / (4 * (4 * n ^ 2 - 1)) ≤ a ^ 2 / (2 * n ^ 2) :=
    div_le_div₀ (by positivity) (by nlinarith) (by positivity) (by nlinarith)
  have h5 : 0 ≤ ((a : ℝ) ^ 2 - n ^ 2) / (4 * (4 * n ^ 2 - 1)) :=
    div_nonneg (by nlinarith) (by nlinarith)
  have e : ((n : ℝ) ^ 2 / a + a / n ^ 2) * a / 2 = n ^ 2 / 2 + a ^ 2 / (2 * n ^ 2) := by field_simp
  rw [e, abs_le]
  constructor <;> nlinarith

/-- `|y_t - a/2| ≤ 1/2 + t²/(2a)`. -/
lemma ly_dev {a : ℕ} {t : ℝ} (ha : 1 ≤ a) (h : t ^ 2 ≤ ((a : ℝ) - 1 / 2) ^ 2) :
    |ly a t - a / 2| ≤ 1 / 2 + t ^ 2 / (2 * a) := by
  have h1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  refine dev_of_sq (ly_nonneg _ _) (by linarith) ?_
  rw [ly_sq h]
  have e : (1 / 2 + t ^ 2 / (2 * a)) * a / 2 = a / 4 + t ^ 2 / 4 := by field_simp; ring
  rw [e, abs_le]
  constructor <;> nlinarith [sq_nonneg t]

end SquareRootGrowth
