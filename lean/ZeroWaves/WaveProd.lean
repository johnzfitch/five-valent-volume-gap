/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the products `e^{-zω/2} ∑ e_j ξ^j · e^{-z'ω̄/2} ∑ c_j ξ̄^j` with `z = -κ`, `z' = κ̄`, continued to complex
energies: derivatives in `y` and `t`, bounds, and the leading term for large `y`.
-/
import ZeroWaves.WaveEnd

namespace ZeroWaves.Prod

open Finset Complex PhaseRule.Connection ZeroWaves.Coeff ZeroWaves.Series

/-- The point `y + it`, and its conjugate. -/
noncomputable def pt (y t : ℝ) : ℂ := y + t * I
noncomputable def pc (y t : ℝ) : ℂ := y - t * I

theorem norm_exp_pt (y t : ℝ) : ‖exp (-pt y t)‖ = Real.exp (-y) := by rw [norm_exp, pt]; simp
theorem norm_exp_pc (y t : ℝ) : ‖exp (-pc y t)‖ = Real.exp (-y) := by rw [norm_exp, pc]; simp

/-- The phase factor. -/
noncomputable def ph (R : ℕ) (ζ : ℂ) (y t : ℝ) : ℂ := exp (I * (R / 2 * t + ζ * y / R))

/-- The product. -/
noncomputable def TT (R : ℕ) (ζ : ℂ) (e c : ℕ → ℂ) (y t : ℝ) : ℂ := fn (zm R ζ) e (pt y t) * fn (zp R ζ) c (pc y t)

theorem TT_eq (R : ℕ) (ζ : ℂ) (e c : ℕ → ℂ) (y t : ℝ) : TT R ζ e c y t = ph R ζ y t * (psum e (exp (-pt y t)) * psum c (exp (-pc y t))) := by
  have h : exp (-(zm R ζ / 2) * pt y t) * exp (-(zp R ζ / 2) * pc y t) = ph R ζ y t := by
    rw [← exp_add, ph]; congr 1
    rw [zm, zp, pt, pc]
    linear_combination (0 : ℂ) * I_sq
  rw [TT, fn, fn, ← h]; ring

theorem norm_ph (R : ℕ) (ζ : ℂ) (y t : ℝ) : ‖ph R ζ y t‖ = Real.exp (-(ζ.im * y / R)) := by
  rw [ph, norm_exp]; congr 1
  have : I * ((R : ℂ) / 2 * t + ζ * y / R) = ((R / 2 * t : ℝ) : ℂ) * I + ((y / R : ℝ) : ℂ) * (ζ * I) := by push_cast; ring
  rw [this, add_re, re_ofReal_mul, re_ofReal_mul, I_re, mul_I_re]; ring

section
variable {R : ℕ} {ζ : ℂ} {e c : ℕ → ℂ} {S y : ℝ}

theorem hy_fn (he : Conv e S) (z : ℂ) (hy : Real.exp (-y) < S) (t : ℝ) : HasDerivAt (fun y : ℝ => fn z e (pt y t)) (-fn z (wt z e) (pt y t)) y := by
  have h1 : HasDerivAt (fun y : ℝ => pt y t) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal.add_const _
  exact ((hasDerivAt_fn he z (by rwa [norm_exp_pt])).comp y h1).congr_deriv (mul_one _)

theorem hy_fc (he : Conv e S) (z : ℂ) (hy : Real.exp (-y) < S) (t : ℝ) : HasDerivAt (fun y : ℝ => fn z e (pc y t)) (-fn z (wt z e) (pc y t)) y := by
  have h1 : HasDerivAt (fun y : ℝ => pc y t) 1 y := (hasDerivAt_id (y : ℂ)).comp_ofReal.sub_const _
  exact ((hasDerivAt_fn he z (by rwa [norm_exp_pc])).comp y h1).congr_deriv (mul_one _)

theorem ht_fn (he : Conv e S) (z : ℂ) (hy : Real.exp (-y) < S) (t : ℝ) : HasDerivAt (fun t : ℝ => fn z e (pt y t)) (-fn z (wt z e) (pt y t) * I) t := by
  have h1 : HasDerivAt (fun t : ℝ => pt y t) I t :=
    (((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_add (y : ℂ)).congr_deriv (one_mul _)
  exact (hasDerivAt_fn he z (by rwa [norm_exp_pt])).comp t h1

theorem ht_fc (he : Conv e S) (z : ℂ) (hy : Real.exp (-y) < S) (t : ℝ) : HasDerivAt (fun t : ℝ => fn z e (pc y t)) (-fn z (wt z e) (pc y t) * -I) t := by
  have h1 : HasDerivAt (fun t : ℝ => pc y t) (-I) t :=
    (((hasDerivAt_id (t : ℂ)).comp_ofReal.mul_const I).const_sub (y : ℂ)).congr_deriv (by rw [one_mul])
  exact (hasDerivAt_fn he z (by rwa [norm_exp_pc])).comp t h1

/-- The derivative in `y`. -/
theorem TT_y (he : Conv e S) (hc : Conv c S) (hy : Real.exp (-y) < S) (t : ℝ) :
    HasDerivAt (fun y : ℝ => TT R ζ e c y t) (-(TT R ζ (wt (zm R ζ) e) c y t + TT R ζ e (wt (zp R ζ) c) y t)) y := by
  refine ((hy_fn he (zm R ζ) hy t).mul (hy_fc hc (zp R ζ) hy t)).congr_deriv ?_
  simp only [TT]; ring

/-- The derivative in `t`. -/
theorem TT_t (he : Conv e S) (hc : Conv c S) (hy : Real.exp (-y) < S) (t : ℝ) :
    HasDerivAt (fun t : ℝ => TT R ζ e c y t) (-I * (TT R ζ (wt (zm R ζ) e) c y t - TT R ζ e (wt (zp R ζ) c) y t)) t := by
  refine ((ht_fn he (zm R ζ) hy t).mul (ht_fc hc (zp R ζ) hy t)).congr_deriv ?_
  simp only [TT]; ring

end

/-- The bounds of a product, with its leading term. -/
theorem TT_bound {K d : ℝ} (hK : 0 < K) (hd : d < 1) : ∃ D, 0 ≤ D ∧ ∀ (R : ℕ) (ζ : ℂ) (e c : ℕ → ℂ) (A B y t : ℝ), 0 ≤ A → 0 ≤ B →
    (∀ j, ‖e j‖ ≤ A * K ^ j) → (∀ j, ‖c j‖ ≤ B * K ^ j) → Real.exp (-y) * K ≤ d →
    ‖TT R ζ e c y t‖ ≤ D * A * B * Real.exp (-(ζ.im * y / R)) ∧
      ‖TT R ζ e c y t - ph R ζ y t * (e 0 * c 0)‖ ≤ D * A * B * Real.exp (-(ζ.im * y / R)) * Real.exp (-y) := by
  have hd' : 0 < 1 - d := by linarith
  set D₀ := K / (1 - d) with hD₀
  have hD₀' : 0 < D₀ := by positivity
  refine ⟨(1 + 1 / (1 - d)) ^ 2 + D₀ * (1 + 1 / (1 - d)) + D₀, by positivity, fun R ζ e c A B y t hA hB he hc hy => ?_⟩
  have hd0 : 0 ≤ d := le_trans (by positivity) hy
  have h1 := psum_bound hA hK he hd (ξ := exp (-pt y t)) (by rwa [norm_exp_pt])
  have h2 := psum_bound hB hK hc hd (ξ := exp (-pc y t)) (by rwa [norm_exp_pc])
  rw [norm_exp_pt] at h1
  rw [norm_exp_pc] at h2
  have e0 := he 0
  have c0 := hc 0
  rw [pow_zero, mul_one] at e0 c0
  set P := psum e (exp (-pt y t))
  set Q := psum c (exp (-pc y t))
  have hE := Real.exp_pos (-y)
  have h1' : ‖P - e 0‖ ≤ A * (D₀ * Real.exp (-y)) := h1.trans (le_of_eq (by rw [hD₀]; ring))
  have h2' : ‖Q - c 0‖ ≤ B * (D₀ * Real.exp (-y)) := h2.trans (le_of_eq (by rw [hD₀]; ring))
  have h3 : D₀ * Real.exp (-y) ≤ 1 / (1 - d) := by
    rw [hD₀, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hd'.le
  have hP : ‖P‖ ≤ A * (1 + 1 / (1 - d)) := by
    have := norm_add_le (P - e 0) (e 0)
    rw [sub_add_cancel] at this
    nlinarith [mul_le_mul_of_nonneg_left h3 hA]
  have hQ : ‖Q‖ ≤ B * (1 + 1 / (1 - d)) := by
    have := norm_add_le (Q - c 0) (c 0)
    rw [sub_add_cancel] at this
    nlinarith [mul_le_mul_of_nonneg_left h3 hB]
  have hF := Real.exp_pos (-(ζ.im * y / R))
  have hG : 0 < 1 / (1 - d) := by positivity
  constructor
  · rw [TT_eq, norm_mul, norm_ph, norm_mul]
    calc _ ≤ Real.exp (-(ζ.im * y / R)) * (A * (1 + 1 / (1 - d)) * (B * (1 + 1 / (1 - d)))) := by gcongr
      _ = (1 + 1 / (1 - d)) ^ 2 * (A * B * Real.exp (-(ζ.im * y / R))) := by ring
      _ ≤ ((1 + 1 / (1 - d)) ^ 2 + D₀ * (1 + 1 / (1 - d)) + D₀) * (A * B * Real.exp (-(ζ.im * y / R))) := by
          gcongr
          have : 0 ≤ D₀ * (1 + 1 / (1 - d)) := by positivity
          linarith
      _ = _ := by ring
  · rw [TT_eq, ← mul_sub, norm_mul, norm_ph]
    have h4 : ‖P * Q - e 0 * c 0‖ ≤ A * (D₀ * Real.exp (-y)) * (B * (1 + 1 / (1 - d))) + A * (B * (D₀ * Real.exp (-y))) := by
      rw [show P * Q - e 0 * c 0 = (P - e 0) * Q + e 0 * (Q - c 0) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      gcongr
    calc _ ≤ Real.exp (-(ζ.im * y / R)) * (A * (D₀ * Real.exp (-y)) * (B * (1 + 1 / (1 - d))) + A * (B * (D₀ * Real.exp (-y)))) := by gcongr
      _ = (D₀ * (1 + 1 / (1 - d)) + D₀) * (A * B * Real.exp (-(ζ.im * y / R)) * Real.exp (-y)) := by ring
      _ ≤ ((1 + 1 / (1 - d)) ^ 2 + D₀ * (1 + 1 / (1 - d)) + D₀) * (A * B * Real.exp (-(ζ.im * y / R)) * Real.exp (-y)) := by
          gcongr
          have : 0 ≤ (1 + 1 / (1 - d)) ^ 2 := by positivity
          linarith
      _ = _ := by ring

/-- A quadratic remainder from a bound of the second derivative. -/
theorem quad {f f' f'' : ℝ → ℂ} {M t s₀ : ℝ} (hM : 0 ≤ M) (h1 : ∀ s, |s| < s₀ → HasDerivAt f (f' (t + s)) (t + s))
    (h2 : ∀ s, |s| < s₀ → HasDerivAt f' (f'' (t + s)) (t + s)) (h3 : ∀ s, |s| < s₀ → ‖f'' (t + s)‖ ≤ M) {s : ℝ} (hs : |s| < s₀) :
    ‖f (t + s) - f t - s * f' t‖ ≤ M * s ^ 2 := by
  have hin : ∀ x ∈ Set.uIcc t (t + s), |x - t| ≤ |s| := fun x hx => by
    have := Set.abs_sub_left_of_mem_uIcc hx
    simpa using this
  have hc : Convex ℝ (Set.uIcc t (t + s)) := convex_uIcc _ _
  have a1 : ∀ x ∈ Set.uIcc t (t + s), ‖f' x - f' t‖ ≤ M * |s| := fun x hx => by
    have := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f') (f' := f'') (C := M)
      (fun z hz => by have := h2 (z - t) ((hin z hz).trans_lt hs); rw [add_sub_cancel] at this; exact this.hasDerivWithinAt)
      (fun z hz => by have := h3 (z - t) ((hin z hz).trans_lt hs); rwa [add_sub_cancel] at this) Set.left_mem_uIcc hx
    exact this.trans (by rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hin x hx) hM)
  have a2 := hc.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun x : ℝ => f x - x * f' t) (f' := fun x => f' x - f' t) (C := M * |s|)
    (fun z hz => by
      have h4 := h1 (z - t) ((hin z hz).trans_lt hs)
      rw [add_sub_cancel] at h4
      have h5 : HasDerivAt (fun x : ℝ => (x : ℂ) * f' t) (1 * f' t) z := (hasDerivAt_id (z : ℂ)).comp_ofReal.mul_const _
      rw [one_mul] at h5
      exact (h4.sub h5).hasDerivWithinAt) a1 Set.left_mem_uIcc Set.right_mem_uIcc
  rw [show f (t + s) - f t - s * f' t = f (t + s) - (t + s : ℝ) * f' t - (f t - t * f' t) by push_cast; ring]
  refine a2.trans (le_of_eq ?_)
  rw [add_sub_cancel_left, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self]; ring

end ZeroWaves.Prod
