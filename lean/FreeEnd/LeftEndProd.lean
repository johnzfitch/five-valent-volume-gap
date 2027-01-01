/-
The left end, part 11: the products `σ^{2j+1} p(tanh x) q(tanh y)` in the coordinates `(s, t)`: `tanh x = (1 - X Y)/(X - Y)`,
`tanh y = (1 + X Y)/(X + Y)`, `X = cosh s`, `Y = cos t`. The operators `sin t ∂_t` and `sinh s ∂_s` act on the polynomials, and the eigenvalue
equations of `p` and `q` give `P_{st} = c P`, `c = -V₀/2`.
-/
import FreeEnd.LeftEndPoly
import FreeEnd.LeftEndCore

namespace FreeEnd.LeftEnd

open Polynomial Set HalfStrip

/-- The open strip. -/
def Om : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioo 0 Real.pi

theorem om_facts {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om) : 0 < Real.sinh s ∧ 0 < Real.sin t ∧ 1 < Real.cosh s ∧ -1 < Real.cos t ∧ Real.cos t < 1 := by
  have hs : 0 < s := h.1
  have ht := Real.sin_pos_of_mem_Ioo h.2
  have h1 := Real.sin_sq_add_cos_sq t
  exact ⟨Real.sinh_pos_iff.2 hs, ht, Real.one_lt_cosh.2 hs.ne', by nlinarith, by nlinarith⟩

/-- `tanh x`. -/
noncomputable def tX (p : ℝ × ℝ) : ℝ := (1 - Real.cosh p.1 * Real.cos p.2) / (Real.cosh p.1 - Real.cos p.2)

/-- `tanh y`. -/
noncomputable def tY (p : ℝ × ℝ) : ℝ := (1 + Real.cosh p.1 * Real.cos p.2) / (Real.cosh p.1 + Real.cos p.2)

/-- The square of `σ`: `sech x sech y` for a closed wall, `e^{-y} sech x` for a free wall. -/
noncomputable def ww (cl : Bool) (p : ℝ × ℝ) : ℝ :=
  if cl then (Real.sinh p.1 * Real.sin p.2) ^ 2 / ((Real.cosh p.1 - Real.cos p.2) * (Real.cosh p.1 + Real.cos p.2))
  else (Real.cosh p.1 - 1) * (1 - Real.cos p.2) / (Real.cosh p.1 - Real.cos p.2)

/-- `c = -V₀ / 2`. -/
noncomputable def cc (m n : ℝ) (p : ℝ × ℝ) : ℝ := Real.sinh p.1 * Real.sin p.2 *
  ((m ^ 2 - 1 / 4) / (Real.cosh p.1 - Real.cos p.2) ^ 2 - (n ^ 2 - 1 / 4) / (Real.cosh p.1 + Real.cos p.2) ^ 2)

theorem cc_eq (m n : ℝ) (p : ℝ × ℝ) : cc m n p = -(1 / 2) * potential m n 0 0 p := by simp only [cc, potential]; ring

noncomputable def ax (j : ℕ) : ℝ[X] := -(C ((j : ℝ) + 1 / 2) * X)

noncomputable def ay (cl : Bool) (j : ℕ) : ℝ[X] := if cl then -(C ((j : ℝ) + 1 / 2) * X) else -C ((j : ℝ) + 1 / 2)

/-- The products. -/
noncomputable def zz' (cl : Bool) (j : ℕ) (p q : ℝ[X]) (r : ℝ × ℝ) : ℝ := √(ww cl r) ^ (2 * j + 1) * p.eval (tX r) * q.eval (tY r)

section

variable {s t : ℝ} (h : ((s, t) : ℝ × ℝ) ∈ Om)
include h

theorem ww_pos (cl : Bool) : 0 < ww cl (s, t) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : 0 < Real.cosh s - Real.cos t := by linarith
  have a2 : 0 < Real.cosh s + Real.cos t := by linarith
  have a3 : 0 < Real.cosh s - 1 := by linarith
  have a4 : 0 < 1 - Real.cos t := by linarith
  cases cl <;> simp only [ww] <;> [simp only [Bool.false_eq_true, ite_false]; simp only [ite_true]] <;> positivity

theorem tX_t : HasDerivAt (fun t => tX (s, t)) ((1 - tX (s, t) ^ 2) / Real.sin t) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s - Real.cos t ≠ 0 := by linarith
  have := (((Real.hasDerivAt_cos t).const_mul (Real.cosh s)).const_sub 1).div ((Real.hasDerivAt_cos t).const_sub (Real.cosh s)) a1
  refine this.congr_deriv ?_
  simp only [tX]
  field_simp
  rw [Real.sin_sq]; ring

theorem tX_s : HasDerivAt (fun s => tX (s, t)) (-(1 - tX (s, t) ^ 2) / Real.sinh s) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s - Real.cos t ≠ 0 := by linarith
  have := (((Real.hasDerivAt_cosh s).mul_const (Real.cos t)).const_sub 1).div ((Real.hasDerivAt_cosh s).sub_const (Real.cos t)) a1
  refine this.congr_deriv ?_
  simp only [tX]
  field_simp
  rw [Real.sinh_sq]; ring

theorem tY_t : HasDerivAt (fun t => tY (s, t)) (-(1 - tY (s, t) ^ 2) / Real.sin t) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s + Real.cos t ≠ 0 := by linarith
  have := (((Real.hasDerivAt_cos t).const_mul (Real.cosh s)).const_add 1).div ((Real.hasDerivAt_cos t).const_add (Real.cosh s)) a1
  refine this.congr_deriv ?_
  simp only [tY]
  field_simp
  rw [Real.sin_sq]; ring

theorem tY_s : HasDerivAt (fun s => tY (s, t)) (-(1 - tY (s, t) ^ 2) / Real.sinh s) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s + Real.cos t ≠ 0 := by linarith
  have := (((Real.hasDerivAt_cosh s).mul_const (Real.cos t)).const_add 1).div ((Real.hasDerivAt_cosh s).add_const (Real.cos t)) a1
  refine this.congr_deriv ?_
  simp only [tY]
  field_simp
  rw [Real.sinh_sq]; ring

/-- `-∂_y log σ²`. -/
noncomputable def bY (cl : Bool) (p : ℝ × ℝ) : ℝ := if cl then tY p else 1

theorem ww_t (cl : Bool) : HasDerivAt (fun t => ww cl (s, t)) ((bY cl (s, t) - tX (s, t)) / Real.sin t * ww cl (s, t)) t := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s - Real.cos t ≠ 0 := by linarith
  have a2 : Real.cosh s + Real.cos t ≠ 0 := by linarith
  cases cl
  · simp only [ww, bY, Bool.false_eq_true, ite_false]
    refine ((((Real.hasDerivAt_cos t).const_sub 1).const_mul (Real.cosh s - 1)).div ((Real.hasDerivAt_cos t).const_sub (Real.cosh s)) a1).congr_deriv ?_
    simp only [tX]
    field_simp
    rw [Real.sin_sq]; ring
  · simp only [ww, bY, ite_true]
    refine ((((Real.hasDerivAt_sin t).const_mul (Real.sinh s)).pow 2).div (((Real.hasDerivAt_cos t).const_sub (Real.cosh s)).mul
      ((Real.hasDerivAt_cos t).const_add (Real.cosh s))) (mul_ne_zero a1 a2)).congr_deriv ?_
    simp only [tX, tY, Pi.pow_apply, Pi.mul_apply]
    field_simp
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    linear_combination (-2 * Real.sinh s * Real.sin t * Real.cos t) * Real.sin_sq_add_cos_sq t

theorem ww_s (cl : Bool) : HasDerivAt (fun s => ww cl (s, t)) ((bY cl (s, t) + tX (s, t)) / Real.sinh s * ww cl (s, t)) s := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s - Real.cos t ≠ 0 := by linarith
  have a2 : Real.cosh s + Real.cos t ≠ 0 := by linarith
  cases cl
  · simp only [ww, bY, Bool.false_eq_true, ite_false]
    refine ((((Real.hasDerivAt_cosh s).sub_const 1).mul_const (1 - Real.cos t)).div ((Real.hasDerivAt_cosh s).sub_const (Real.cos t)) a1).congr_deriv ?_
    simp only [tX]
    field_simp
    rw [Real.sinh_sq]; ring
  · simp only [ww, bY, ite_true]
    refine ((((Real.hasDerivAt_sinh s).mul_const (Real.sin t)).pow 2).div (((Real.hasDerivAt_cosh s).sub_const (Real.cos t)).mul
      ((Real.hasDerivAt_cosh s).add_const (Real.cos t))) (mul_ne_zero a1 a2)).congr_deriv ?_
    simp only [tX, tY, Pi.pow_apply, Pi.mul_apply]
    field_simp
    simp only [Nat.cast_ofNat, show 2 - 1 = 1 from rfl, pow_one]
    linear_combination (2 * Real.sinh s * Real.sin t * Real.cosh s) * Real.cosh_sq_sub_sinh_sq s

omit h in
theorem pow_sqrt_deriv {w : ℝ → ℝ} {l x : ℝ} (hw : HasDerivAt w (l * w x) x) (h0 : 0 < w x) (j : ℕ) :
    HasDerivAt (fun x => √(w x) ^ (2 * j + 1)) (((j : ℝ) + 1 / 2) * l * √(w x) ^ (2 * j + 1)) x := by
  have h1 := (hw.sqrt h0.ne').pow (2 * j + 1)
  refine h1.congr_deriv ?_
  have h2 : 0 < √(w x) := Real.sqrt_pos.2 h0
  have h3 : w x = √(w x) * √(w x) := (Real.mul_self_sqrt h0.le).symm
  generalize √(w x) = r at h2 h3 ⊢
  rw [h3]
  simp only [Nat.add_sub_cancel]
  field_simp
  push_cast; ring

theorem zz_t (cl : Bool) (j : ℕ) (p q : ℝ[X]) :
    HasDerivAt (fun t => zz' cl j p q (s, t)) ((zz' cl j (dd (ax j) p) q (s, t) - zz' cl j p (dd (ay cl j) q) (s, t)) / Real.sin t) t := by
  have h2 := (om_facts h).2.1.ne'
  have d1 := pow_sqrt_deriv (ww_t h cl) (ww_pos h cl) j
  have d2 := (p.hasDerivAt (tX (s, t))).comp t (tX_t h)
  have d3 := (q.hasDerivAt (tY (s, t))).comp t (tY_t h)
  refine ((d1.mul d2).mul d3).congr_deriv ?_
  simp only [zz', dd, ax, ay, bY, Function.comp_apply, Pi.mul_apply]
  cases cl <;> simp <;> field_simp <;> ring

theorem zz_s (cl : Bool) (j : ℕ) (p q : ℝ[X]) :
    HasDerivAt (fun s => zz' cl j p q (s, t)) (-(zz' cl j (dd (ax j) p) q (s, t) + zz' cl j p (dd (ay cl j) q) (s, t)) / Real.sinh s) s := by
  have h2 := (om_facts h).1.ne'
  have d1 := pow_sqrt_deriv (ww_s h cl) (ww_pos h cl) j
  have d2 := (p.hasDerivAt (tX (s, t))).comp s (tX_s h)
  have d3 := (q.hasDerivAt (tY (s, t))).comp s (tY_s h)
  refine ((d1.mul d2).mul d3).congr_deriv ?_
  simp only [zz', dd, ax, ay, bY, Function.comp_apply, Pi.mul_apply]
  cases cl <;> simp <;> field_simp <;> ring

/-- **The equation.** -/
theorem zz_st (cl : Bool) (j : ℕ) {p q : ℝ[X]} {m n : ℝ} (hp : Eig (ax j) (j + 1 / 2) m p) (hq : Eig (ay cl j) (j + 1 / 2) n q) :
    HasDerivAt (fun s => (zz' cl j (dd (ax j) p) q (s, t) - zz' cl j p (dd (ay cl j) q) (s, t)) / Real.sin t) (cc m n (s, t) * zz' cl j p q (s, t)) s := by
  refine (((zz_s h cl j (dd (ax j) p) q).sub (zz_s h cl j p (dd (ay cl j) q))).div_const (Real.sin t)).congr_deriv ?_
  obtain ⟨h1, h2, h3, h4, h5⟩ := om_facts h
  have a1 : Real.cosh s - Real.cos t ≠ 0 := by linarith
  have a2 : Real.cosh s + Real.cos t ≠ 0 := by linarith
  rw [hp, hq]
  have e1 : 1 - tX (s, t) ^ 2 = (Real.sinh s * Real.sin t) ^ 2 / (Real.cosh s - Real.cos t) ^ 2 := by
    simp only [tX]; rw [mul_pow, Real.sin_sq, Real.sinh_sq]; field_simp; ring
  have e2 : 1 - tY (s, t) ^ 2 = (Real.sinh s * Real.sin t) ^ 2 / (Real.cosh s + Real.cos t) ^ 2 := by
    simp only [tY]; rw [mul_pow, Real.sin_sq, Real.sinh_sq]; field_simp; ring
  simp only [zz', eval_mul, eval_sub, eval_C, eval_one, eval_pow, eval_X, e1, e2, cc]
  field_simp
  ring

end

end FreeEnd.LeftEnd
