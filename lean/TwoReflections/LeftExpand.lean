/-
"Two Reflections at Fixed Common Spin", the left problem: rational functions of the row to second order.

`Exp2 F a b` says `F u = a + b / u + O(1 / u²)`. The coefficients of the first-order system are products of such functions (`coef_same`, `coef_side`,
`coef_mid`). By the symmetry that exchanges the two pairs, they serve for both equations.
-/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic

namespace TwoReflections.Expand

/-- `F u = a + b / u + O(1 / u²)`. -/
def Exp2 (F : ℝ → ℝ) (a b : ℝ) : Prop := ∃ C u₀ : ℝ, 0 ≤ C ∧ 1 ≤ u₀ ∧ ∀ u, u₀ ≤ u → |F u - a - b / u| ≤ C / u ^ 2

lemma Exp2.congr {F G : ℝ → ℝ} {a b a' b' : ℝ} (h : Exp2 F a b) (e : ∀ u, F u = G u) (ha : a = a') (hb : b = b') : Exp2 G a' b' := by
  subst ha hb; rwa [← funext e]

lemma exp2_const (a : ℝ) : Exp2 (fun _ => a) a 0 := ⟨0, 1, le_rfl, le_rfl, fun u _ => by simp⟩

lemma Exp2.mul {F G : ℝ → ℝ} {a b a' b' : ℝ} (h : Exp2 F a b) (h' : Exp2 G a' b') : Exp2 (fun u => F u * G u) (a * a') (a * b' + b * a') := by
  obtain ⟨C, u₀, h0, h1, h2⟩ := h
  obtain ⟨C', u₀', h0', h1', h2'⟩ := h'
  refine ⟨C * (|a'| + |b'| + C') + (|a| + |b|) * C' + |b| * |b'|, max u₀ u₀', by positivity, h1.trans (le_max_left _ _), fun u hu => ?_⟩
  have hu1 : 1 ≤ u := h1.trans ((le_max_left _ _).trans hu)
  have hu0 : 0 < u := by linarith
  have q := h2 u ((le_max_left _ _).trans hu)
  have q' := h2' u ((le_max_right _ _).trans hu)
  have i1 : 1 / u ≤ 1 := by rw [div_le_one hu0]; exact hu1
  have i2 : 1 / u ^ 2 ≤ 1 := by rw [div_le_one (by positivity)]; nlinarith
  have e : F u * G u - a * a' - (a * b' + b * a') / u = (F u - a - b / u) * (a' + b' / u + (G u - a' - b' / u)) + (a + b / u) * (G u - a' - b' / u) + b * b' / u ^ 2 := by
    field_simp; ring
  have b1 : ∀ x y : ℝ, |x + y / u| ≤ |x| + |y| := fun x y => by
    refine (abs_add_le _ _).trans ?_
    rw [abs_div, abs_of_pos hu0]
    have : |y| / u ≤ |y| := div_le_self (abs_nonneg _) hu1
    linarith
  have b2 : |a' + b' / u + (G u - a' - b' / u)| ≤ |a'| + |b'| + C' := by
    refine (abs_add_le _ _).trans ?_
    have : C' / u ^ 2 ≤ C' := div_le_self h0' (by nlinarith)
    linarith [b1 a' b']
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_div, abs_mul, abs_of_pos (by positivity : 0 < u ^ 2)]
  have c1 := mul_le_mul q b2 (abs_nonneg _) (by positivity : 0 ≤ C / u ^ 2)
  have c2 := mul_le_mul (b1 a b) q' (abs_nonneg _) (by positivity)
  calc _ ≤ C / u ^ 2 * (|a'| + |b'| + C') + (|a| + |b|) * (C' / u ^ 2) + |b| * |b'| / u ^ 2 := by linarith
    _ = _ := by ring

/-- A quotient of two linear functions. -/
lemma exp2_lin (α β : ℝ) : Exp2 (fun u => (u + α) / (u + β)) 1 (α - β) := by
  refine ⟨2 * (|α - β| * |β|), max 1 (2 * |β|), by positivity, le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2 * |β| ≤ u := (le_max_right _ _).trans hu
  have h3 : u / 2 ≤ u + β := by linarith [neg_abs_le β]
  have h4 : 0 < u + β := by linarith
  have e : (u + α) / (u + β) - 1 - (α - β) / u = -((α - β) * β) / (u * (u + β)) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_mul, abs_of_pos (by positivity : 0 < u * (u + β)), div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : u ^ 2 ≤ 2 * (u * (u + β)) := by nlinarith
  have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ |α - β| * |β|)
  linarith

/-- The reciprocal of a linear function. -/
lemma exp2_inv (β : ℝ) : Exp2 (fun u => 1 / (u + β)) 0 1 := by
  refine ⟨2 * |β|, max 1 (2 * |β|), by positivity, le_max_left _ _, fun u hu => ?_⟩
  have hu1 : 1 ≤ u := (le_max_left _ _).trans hu
  have hu2 : 2 * |β| ≤ u := (le_max_right _ _).trans hu
  have h3 : u / 2 ≤ u + β := by linarith [neg_abs_le β]
  have h4 : 0 < u + β := by linarith
  have e : 1 / (u + β) - 0 - 1 / u = -β / (u * (u + β)) := by field_simp; ring
  rw [e, abs_div, abs_neg, abs_of_pos (by positivity : 0 < u * (u + β)), div_le_div_iff₀ (by positivity) (by positivity)]
  have h5 : u ^ 2 ≤ 2 * (u * (u + β)) := by nlinarith
  have := mul_le_mul_of_nonneg_left h5 (abs_nonneg β)
  linarith

lemma exp2_pow {F : ℝ → ℝ} {b : ℝ} (h : Exp2 F 1 b) (n : ℕ) : Exp2 (fun u => F u ^ n) 1 (n * b) := by
  induction n with
  | zero => exact (exp2_const 1).congr (fun u => by simp) rfl (by simp)
  | succ n ih => exact (ih.mul h).congr (fun u => by rw [pow_succ]) (by simp) (by push_cast; ring)

lemma exp2_zpow (α β : ℝ) (κ : ℤ) : Exp2 (fun u => ((u + α) / (u + β)) ^ κ) 1 (κ * (α - β)) := by
  rcases Int.eq_nat_or_neg κ with ⟨n, rfl | rfl⟩
  · exact (exp2_pow (exp2_lin α β) n).congr (fun u => by rw [zpow_natCast]) rfl (by push_cast; ring)
  · refine (exp2_pow (exp2_lin β α) n).congr (fun u => ?_) rfl (by push_cast; ring)
    rw [zpow_neg, zpow_natCast, ← inv_pow, inv_div]

/-- The coefficient of the value two rows below on the same diagonal. -/
lemma coef_same (J δ m n : ℝ) (κ : ℤ) (hκ : (κ : ℝ) = J + 2 + m + n) :
    Exp2 (fun u => (u + (δ + 1)) / (u + (δ + 2 + 2 * m)) * ((u + (-δ - 2 * n)) / (u + (J + 1))) * ((u + -J) / (u + (J + 2))) * ((u + 2) / (u + 0)) ^ κ) 1 (-(J + δ)) :=
  ((((exp2_lin _ _).mul (exp2_lin _ _)).mul (exp2_lin _ _)).mul (exp2_zpow 2 0 κ)).congr (fun _ => rfl) (by ring) (by rw [hκ]; ring)

/-- The coefficient of the value two rows below on the next diagonal but one. -/
lemma coef_side (J δ m : ℝ) (κ : ℤ) :
    Exp2 (fun u => (u + (δ - 2 * m)) / (u + (δ + 2 + 2 * m)) * ((u + -J) / (u + (J + 1))) * (1 / (u + (J + 2))) * ((u + 2) / (u + 0)) ^ κ) 0 1 :=
  ((((exp2_lin _ _).mul (exp2_lin _ _)).mul (exp2_inv _)).mul (exp2_zpow 2 0 κ)).congr (fun _ => rfl) (by ring) (by ring)

/-- The coefficient of the value in the middle row. -/
lemma coef_mid (J δ m : ℝ) (κ : ℤ) :
    Exp2 (fun u => (u + (δ + 1)) / (u + (δ + 2 + 2 * m)) * (1 / (u + (J + 2))) * ((u + 2) / (u + 1)) ^ κ * 2) 0 2 :=
  ((((exp2_lin _ _).mul (exp2_inv _)).mul (exp2_zpow 2 1 κ)).mul (exp2_const 2)).congr (fun _ => rfl) (by ring) (by ring)

end TwoReflections.Expand
