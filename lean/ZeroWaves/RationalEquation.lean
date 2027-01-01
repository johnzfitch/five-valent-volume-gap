/-
The separated products solve the equation on the strip, and their form in the variables `ε = 1 / cosh s` and `c = cos t`.
-/
import ZeroWaves.RationalRaised
import ZeroWaves.RationalKernel

namespace ZeroWaves

open Polynomial

/-- The half angles: with `a = tanh (s / 2)`, `b = tan (t / 2)`. -/
lemma half_s {s : ℝ} (hs : 0 < s) : 0 < Real.tanh (s / 2) ∧ Real.tanh (s / 2) < 1 ∧
    1 / Real.cosh s = (1 - Real.tanh (s / 2) ^ 2) / (1 + Real.tanh (s / 2) ^ 2) ∧ 1 / Real.sinh s = (1 - Real.tanh (s / 2) ^ 2) / (2 * Real.tanh (s / 2)) := by
  have h1 : 0 < Real.sinh (s / 2) := Real.sinh_pos_iff.mpr (by linarith)
  have h2 := Real.cosh_pos (s / 2)
  have h3 := Real.cosh_sq (s / 2)
  have e1 : Real.cosh s = Real.cosh (s / 2) ^ 2 + Real.sinh (s / 2) ^ 2 := by rw [← Real.cosh_two_mul]; congr 1; ring
  have e2 : Real.sinh s = 2 * Real.sinh (s / 2) * Real.cosh (s / 2) := by rw [← Real.sinh_two_mul]; congr 1; ring
  refine ⟨by rw [Real.tanh_eq_sinh_div_cosh]; positivity, Real.tanh_lt_one _, ?_, ?_⟩
  · rw [e1, Real.tanh_eq_sinh_div_cosh]; field_simp; linear_combination -h3
  · rw [e2, Real.tanh_eq_sinh_div_cosh]; field_simp; linear_combination -h3

lemma half_t {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : 0 < Real.tan (t / 2) ∧
    Real.cos t = (1 - Real.tan (t / 2) ^ 2) / (1 + Real.tan (t / 2) ^ 2) ∧ 1 / Real.sin t = (1 + Real.tan (t / 2) ^ 2) / (2 * Real.tan (t / 2)) := by
  have h2 : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have h3 : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have h4 := Real.sin_sq_add_cos_sq (t / 2)
  have e1 : Real.cos t = Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2 := by rw [← Real.cos_two_mul']; congr 1; ring
  have e2 : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by rw [← Real.sin_two_mul]; congr 1; ring
  refine ⟨by rw [Real.tan_eq_sin_div_cos]; positivity, ?_, ?_⟩
  · rw [e1, Real.tan_eq_sin_div_cos]; field_simp
    linear_combination (Real.cos (t / 2) ^ 2 - Real.sin (t / 2) ^ 2) * h4
  · rw [e2, Real.tan_eq_sin_div_cos]; field_simp; linear_combination -h4

lemma exp_alpha {s : ℝ} (hs : 0 < s) : Real.exp (alpha s) = 1 / Real.tanh (s / 2) := by
  rw [alpha, Real.exp_neg, Real.exp_log (half_s hs).1, one_div]

lemma exp_beta {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : Real.exp (beta t) = Real.tan (t / 2) := by
  rw [beta, Real.exp_log (half_t h0 h1).1]

lemma tanh_of_exp {x e : ℝ} (h : Real.exp x = e) : Real.tanh x = (e ^ 2 - 1) / (e ^ 2 + 1) ∧ 1 / Real.cosh x = 2 * e / (e ^ 2 + 1) := by
  have h0 : 0 < e := h ▸ Real.exp_pos x
  have h1 : Real.exp (-x) = 1 / e := by rw [Real.exp_neg, h, one_div]
  constructor
  · rw [Real.tanh_eq, h, h1]; field_simp
  · rw [Real.cosh_eq, h, h1]; field_simp

/-- The two hyperbolic tangents, and the base of the powers. -/
lemma strip_vars (dn : ℕ) {s t : ℝ} (hs : 0 < s) (h0 : 0 < t) (h1 : t < Real.pi) :
    Real.tanh (alpha s + beta t) = ue (1 / Real.cosh s) (Real.cos t) ∧ Real.tanh (alpha s - beta t) = we (1 / Real.cosh s) (Real.cos t) ∧
      (1 / Real.cosh (alpha s + beta t)) * (if Even dn then 1 / Real.cosh (alpha s - beta t) else Real.exp (-(alpha s - beta t))) =
        be dn (1 / Real.cosh s) (Real.cos t) := by
  obtain ⟨ha, ha1, ha2, _⟩ := half_s hs
  obtain ⟨hb, hb1, _⟩ := half_t h0 h1
  have hx : Real.exp (alpha s + beta t) = Real.tan (t / 2) / Real.tanh (s / 2) := by rw [Real.exp_add, exp_alpha hs, exp_beta h0 h1]; ring
  have hy : Real.exp (alpha s - beta t) = 1 / (Real.tanh (s / 2) * Real.tan (t / 2)) := by
    rw [Real.exp_sub, exp_alpha hs, exp_beta h0 h1]; field_simp
  have hy' : Real.exp (-(alpha s - beta t)) = Real.tanh (s / 2) * Real.tan (t / 2) := by rw [Real.exp_neg, hy, one_div, inv_inv]
  obtain ⟨x1, x2⟩ := tanh_of_exp hx
  obtain ⟨y1, y2⟩ := tanh_of_exp hy
  rw [x1, x2, y1, y2, hy', ha2, hb1]
  set a := Real.tanh (s / 2)
  set b := Real.tan (t / 2)
  have e1 : 1 - (1 - a ^ 2) / (1 + a ^ 2) * ((1 - b ^ 2) / (1 + b ^ 2)) = 2 * (a ^ 2 + b ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp; ring
  have e2 : 1 + (1 - a ^ 2) / (1 + a ^ 2) * ((1 - b ^ 2) / (1 + b ^ 2)) = 2 * (1 + a ^ 2 * b ^ 2) / ((1 + a ^ 2) * (1 + b ^ 2)) := by field_simp; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [ue, e1]; field_simp; ring
  · rw [we, e2]; field_simp; ring
  · unfold be b1; rw [e1, e2]
    split_ifs <;> field_simp <;> ring

lemma be_pos (dn : ℕ) {ε c : ℝ} (hε : |ε| < 1) (hc : |c| < 1) : 0 < be dn ε c := by
  obtain ⟨h1, h2⟩ := one_sub_pos hε hc.le
  have h3 := abs_lt.mp hε
  have h4 := abs_lt.mp hc
  have h5 : 0 < 1 - ε := by linarith
  have h6 : 0 < 1 + ε := by linarith
  have h7 : 0 < 1 - c := by linarith
  have h8 : 0 < 1 - c ^ 2 := by nlinarith
  unfold be b1; split_ifs <;> positivity

/-- The separated product in the variables `ε` and `c`. -/
lemma product_eq (m dn j : ℕ) {s t : ℝ} (hs : 0 < s) (h0 : 0 < t) (h1 : t < Real.pi) (hε : |1 / Real.cosh s| < 1) (hc : |Real.cos t| < 1) :
    uFactor m j (alpha s + beta t) * vFactor dn j (alpha s - beta t) = √(be dn (1 / Real.cosh s) (Real.cos t)) *
      (be dn (1 / Real.cosh s) (Real.cos t) ^ j * (aeval (ue (1 / Real.cosh s) (Real.cos t)) (aP m j) * aeval (we (1 / Real.cosh s) (Real.cos t)) (cP dn j))) := by
  obtain ⟨e1, e2, e3⟩ := strip_vars dn hs h0 h1
  have hp := be_pos dn hε hc
  have hcx := Real.cosh_pos (alpha s + beta t)
  have hcy := Real.cosh_pos (alpha s - beta t)
  have e4 : sechPow j (alpha s + beta t) * (if Even dn then sechPow j (alpha s - beta t) else Real.exp (-((j : ℝ) + 1 / 2) * (alpha s - beta t))) =
      √(be dn (1 / Real.cosh s) (Real.cos t)) * be dn (1 / Real.cosh s) (Real.cos t) ^ j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add hp, add_comm (1 / 2 : ℝ), ← e3]
    split_ifs
    · rw [Real.mul_rpow (by positivity) (by positivity)]; rfl
    · rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul, sechPow]; congr 2; ring
  rw [uFactor_eq, vFactor_eq]
  simp only [e1, e2]
  linear_combination (aeval (ue (1 / Real.cosh s) (Real.cos t)) (aP m j) * aeval (we (1 / Real.cosh s) (Real.cos t)) (cP dn j)) * e4

/-! ### The equation -/

lemma alpha_deriv {s : ℝ} (hs : 0 < s) : HasDerivAt alpha (-(1 / Real.sinh s)) s := by
  obtain ⟨h1, h2, _, h3⟩ := half_s hs
  have h' : HasDerivAt (fun s => Real.tanh (s / 2)) ((1 - Real.tanh (s / 2) ^ 2) * (1 / 2)) s :=
    HasDerivAt.comp (h₂ := Real.tanh) (h := fun s : ℝ => s / 2) s (tanh_deriv (s / 2)) (show HasDerivAt (fun s : ℝ => s / 2) (1 / 2) s from (hasDerivAt_id s).div_const 2)
  have h := h'.log h1.ne'
  refine h.neg.congr_deriv ?_
  rw [h3]; field_simp

lemma beta_deriv {t : ℝ} (h0 : 0 < t) (h1 : t < Real.pi) : HasDerivAt beta (1 / Real.sin t) t := by
  obtain ⟨h2, _, h3⟩ := half_t h0 h1
  have hc : Real.cos (t / 2) ≠ 0 := (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
  have h' : HasDerivAt (fun t => Real.tan (t / 2)) (1 / Real.cos (t / 2) ^ 2 * (1 / 2)) t :=
    HasDerivAt.comp (h₂ := Real.tan) (h := fun t : ℝ => t / 2) t (Real.hasDerivAt_tan hc) (show HasDerivAt (fun t : ℝ => t / 2) (1 / 2) t from (hasDerivAt_id t).div_const 2)
  have h := h'.log h2.ne'
  refine h.congr_deriv ?_
  rw [h3, one_div, Real.inv_one_add_tan_sq hc |>.symm, inv_inv]; field_simp

/-- One separated product solves the equation. -/
lemma product_solves {κ m n : ℝ} {u v : ℝ → ℝ} (hu : Sol κ m u) (hv : Sol κ n v) : ∃ w : ℝ → ℝ → ℝ,
    (∀ s t, 0 < t → t < Real.pi → HasDerivAt (fun t => u (alpha s + beta t) * v (alpha s - beta t)) (w s t) t) ∧
    ∀ s t, 0 < s → 0 < t → t < Real.pi →
      HasDerivAt (fun s => w s t) (-(HalfStrip.potential m n 0 0 (s, t) * (u (alpha s + beta t) * v (alpha s - beta t))) / 2) s := by
  obtain ⟨u1, hu1, hu2⟩ := hu
  obtain ⟨v1, hv1, hv2⟩ := hv
  refine ⟨fun s t => (u1 (alpha s + beta t) * v (alpha s - beta t) - u (alpha s + beta t) * v1 (alpha s - beta t)) * (1 / Real.sin t), ?_, ?_⟩
  · intro s t h0 h1
    have hb := beta_deriv h0 h1
    refine (((hu1 _).comp t (hb.const_add (alpha s))).mul ((hv1 _).comp t (hb.const_sub (alpha s)))).congr_deriv ?_
    simp only [Function.comp_apply]; ring
  · intro s t hs h0 h1
    have ha := alpha_deriv hs
    have hx := ha.add_const (beta t)
    have hy := ha.sub_const (beta t)
    refine ((((hu2 _).comp s hx).mul ((hv1 _).comp s hy)).sub (((hu1 _).comp s hx).mul ((hv2 _).comp s hy))).mul_const (1 / Real.sin t) |>.congr_deriv ?_
    simp only [Function.comp_apply]
    obtain ⟨e1, e2, _⟩ := strip_vars 0 hs h0 h1
    rw [e1, e2]
    have hS : Real.sinh s ≠ 0 := (Real.sinh_pos_iff.mpr hs).ne'
    have hs1 : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi h0 h1).ne'
    have hC : 1 < Real.cosh s := Real.one_lt_cosh.mpr hs.ne'
    have hc1 := Real.cos_le_one t
    have hc2 := Real.neg_one_le_cos t
    have hd1 : Real.cosh s - Real.cos t ≠ 0 := by intro h; linarith
    have hd2 : Real.cosh s + Real.cos t ≠ 0 := by intro h; linarith
    have hC0 : Real.cosh s ≠ 0 := by positivity
    have q1 := Real.cosh_sq s
    have q2 := Real.sin_sq_add_cos_sq t
    have f1 : 1 - ue (1 / Real.cosh s) (Real.cos t) ^ 2 = Real.sinh s ^ 2 * Real.sin t ^ 2 / (Real.cosh s - Real.cos t) ^ 2 := by
      have : 1 - 1 / Real.cosh s * Real.cos t = (Real.cosh s - Real.cos t) / Real.cosh s := by field_simp
      rw [ue, this, show Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 by linarith, show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith]
      field_simp; ring
    have f2 : 1 - we (1 / Real.cosh s) (Real.cos t) ^ 2 = Real.sinh s ^ 2 * Real.sin t ^ 2 / (Real.cosh s + Real.cos t) ^ 2 := by
      have : 1 + 1 / Real.cosh s * Real.cos t = (Real.cosh s + Real.cos t) / Real.cosh s := by field_simp
      rw [we, this, show Real.sinh s ^ 2 = Real.cosh s ^ 2 - 1 by linarith, show Real.sin t ^ 2 = 1 - Real.cos t ^ 2 by linarith]
      field_simp; ring
    rw [f1, f2]
    simp only [HalfStrip.potential]
    field_simp
    ring

/-- Combinations of separated products solve the equation. -/
lemma comb_equation {m dn : ℕ} (hj : ∀ j < m, Even dn → 2 * j < dn) {P : ℝ → ℝ → ℝ} {c : ℕ → ℝ}
    (hP : ∀ s t, P s t = ∑ j ∈ Finset.range m, c j * (uFactor m j (alpha s + beta t) * vFactor dn j (alpha s - beta t))) {s t : ℝ} (hs : 0 < s)
    (h0 : 0 < t) (h1 : t < Real.pi) : HalfStrip.stripL m (dn / 2) 0 0 (fun p => P p.1 p.2) (s, t) = 0 := by
  have hw : ∀ j, ∃ w : ℝ → ℝ → ℝ, j < m → (∀ s t, 0 < t → t < Real.pi →
      HasDerivAt (fun t => uFactor m j (alpha s + beta t) * vFactor dn j (alpha s - beta t)) (w s t) t) ∧
      ∀ s t, 0 < s → 0 < t → t < Real.pi →
        HasDerivAt (fun s => w s t) (-(HalfStrip.potential m (dn / 2) 0 0 (s, t) * (uFactor m j (alpha s + beta t) * vFactor dn j (alpha s - beta t))) / 2) s := by
    intro j
    by_cases h : j < m
    · obtain ⟨w, hw⟩ := product_solves (sol_u h) (sol_v (hj j h)); exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose w hw using hw
  have d1 : ∀ s, deriv (fun t => P s t) t = ∑ j ∈ Finset.range m, c j * w j s t := by
    intro s
    simp only [hP]
    exact (HasDerivAt.fun_sum fun j hj' => ((hw j (Finset.mem_range.mp hj')).1 s t h0 h1).const_mul (c j)).deriv
  have d2 := (HasDerivAt.fun_sum fun j hj' => ((hw j (Finset.mem_range.mp hj')).2 s t hs h0 h1).const_mul (c j)).deriv
  simp only [HalfStrip.stripL, d1]
  rw [d2, hP, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ => by ring

/-- The source solutions solve the equation if `m ≤ n` for integral `n`. (For `n = 0` the function `vFactor` is a bound state for `n = 1`, and the
equation fails.) -/
lemma IsSource.equation_of_le {m dn R : ℕ} (hi : Even dn → 2 * m ≤ dn) {P : ℝ → ℝ → ℝ} (hP : IsSource m dn R P) {s t : ℝ} (hs : 0 < s)
    (ht : 0 < t) (ht' : t < Real.pi) : HalfStrip.stripL m (dn / 2) 0 0 (fun p => P p.1 p.2) (s, t) = 0 := by
  obtain ⟨⟨c, hc⟩, _⟩ := hP
  exact comb_equation (fun j hj he => by have := hi he; omega) hc hs ht ht'

end ZeroWaves
