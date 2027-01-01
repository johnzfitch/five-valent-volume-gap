/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 3: the series at `z = 0` and at `z = -1` represent the same solutions; the comparison is
made at the points `w = ± iπ/2`, where `z = -1/2`.
-/
import LevelCrossing.Local

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser

/-- the points `± iπ/2` -/
noncomputable def pt (σ : ℝ) : ℂ := (σ * (Real.pi / 2) : ℝ) * I

noncomputable def rh : ℝ := √2 / 2
theorem rh_pos : 0 < rh := by unfold rh; positivity
theorem rh_sq : (rh : ℂ) ^ 2 = 1 / 2 := by
  have : rh ^ 2 = 1 / 2 := by rw [rh, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  exact_mod_cast congrArg (fun x : ℝ => (x : ℂ)) this |>.trans (by push_cast; rfl)

variable {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
include hσ

theorem sinh_pt : sinh (pt σ / 2) = σ * rh * I := by
  have : pt σ / 2 = ((σ * (Real.pi / 4) : ℝ) : ℂ) * I := by rw [pt]; push_cast; ring
  rw [this, sinh_mul_I, ← ofReal_sin]
  rcases hσ with rfl | rfl
  · rw [one_mul, Real.sin_pi_div_four]; simp [rh]
  · rw [neg_one_mul, Real.sin_neg, Real.sin_pi_div_four]; simp [rh]

theorem cosh_pt : cosh (pt σ / 2) = rh := by
  have : pt σ / 2 = ((σ * (Real.pi / 4) : ℝ) : ℂ) * I := by rw [pt]; push_cast; ring
  rw [this, cosh_mul_I, ← ofReal_cos]
  rcases hσ with rfl | rfl
  · rw [one_mul, Real.cos_pi_div_four]; simp [rh]
  · rw [neg_one_mul, Real.cos_neg, Real.cos_pi_div_four]; simp [rh]

theorem sq_one : (σ : ℂ) ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num

theorem sinh_pt_sq : sinh (pt σ / 2) ^ 2 = -1 / 2 := by
  rw [sinh_pt hσ, mul_pow, mul_pow, sq_one hσ, rh_sq, I_sq]; ring
theorem cosh_pt_sq : cosh (pt σ / 2) ^ 2 = 1 / 2 := by rw [cosh_pt hσ, rh_sq]

theorem pt_mem : pt σ ∈ G := by
  change sinh (pt σ / 2) ∈ slitPlane
  rw [sinh_pt hσ, mem_slitPlane_iff]
  right
  have := rh_pos.ne'
  rcases hσ with rfl | rfl <;> simpa

theorem lg_pt : lg (pt σ) = pt σ := by
  have h1 : Real.log rh = -(Real.log 2 / 2) := by
    rw [rh, Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num)]; ring
  have h2 : log (σ * rh * I) = -(Real.log 2 / 2 : ℝ) + pt σ := by
    rw [show (σ : ℂ) * rh * I = (rh : ℂ) * (σ * I) by ring, log_ofReal_mul rh_pos (by rcases hσ with rfl | rfl <;> simp), h1, pt]
    rcases hσ with rfl | rfl
    · simp [log_I]
    · rw [show ((-1 : ℝ) : ℂ) * I = -I by simp, log_neg_I]; push_cast; ring
  rw [lg, sinh_pt hσ, h2]; ring

variable {a D H : ℂ}

/-- the value at `z = -1/2` of the singular solution without the logarithm, and the derivative in `z` -/
noncomputable def X0 (a D H : ℂ) : ℂ := 2 + psum (vc a D H) (-1 / 2)
noncomputable def X1 (a D H : ℂ) : ℂ := 4 + psum (dco (vc a D H)) (-1 / 2) + 2 * a * psum (uc a D H) (-1 / 2)

omit hσ in
/-- The coefficients of the two solutions at `z = 0` in terms of the two solutions at `z = -1`. -/
structure Cross (a D H A B C F : ℂ) : Prop where
  h1 : psum (uc a D H) (-1 / 2) = A * psum (wc 0 a D H) (1 / 2) + B * psum (wc 1 a D H) (1 / 2)
  h2 : psum (dco (uc a D H)) (-1 / 2) = A * psum (dco (wc 0 a D H)) (1 / 2) + B * (psum (wc 1 a D H) (1 / 2) + psum (dco (wc 1 a D H)) (1 / 2))
  h3 : X0 a D H = C * psum (wc 0 a D H) (1 / 2) + F * psum (wc 1 a D H) (1 / 2)
  h4 : X1 a D H = C * psum (dco (wc 0 a D H)) (1 / 2) + F * (psum (wc 1 a D H) (1 / 2) + psum (dco (wc 1 a D H)) (1 / 2))

variable {A B C F : ℂ} (h : Cross a D H A B C F)
include h

theorem match_U : fU a D H (pt σ) = A * fe a D H (pt σ) + 2 * rh * B * fo a D H (pt σ) ∧
    fU1 a D H (pt σ) = A * fe1 a D H (pt σ) + 2 * rh * B * fo1 a D H (pt σ) := by
  have h5 := rh_sq
  simp only [fU, fU1, fe, fe1, fo, fo1, sinh_pt_sq hσ, cosh_pt hσ, rh_sq, h.h1, h.h2]
  constructor
  · linear_combination -2 * B * psum (wc 1 a D H) (1 / 2) * h5
  · linear_combination (-2 * B * psum (dco (wc 1 a D H)) (1 / 2) * sinh (pt σ / 2) * rh) * h5

theorem match_V : fV a D H (pt σ) = (C - 2 * a * pt σ * A) * fe a D H (pt σ) + 2 * rh * (F - 2 * a * pt σ * B) * fo a D H (pt σ) ∧
    fV1 a D H (pt σ) = (C - 2 * a * pt σ * A) * fe1 a D H (pt σ) + 2 * rh * (F - 2 * a * pt σ * B) * fo1 a D H (pt σ) := by
  obtain ⟨u1, u2⟩ := match_U hσ h
  have h0 := sinh_ne (pt_mem hσ)
  have e1 : cosh (pt σ / 2) / sinh (pt σ / 2) ^ 3 = 4 * (sinh (pt σ / 2) * cosh (pt σ / 2)) := by
    rw [div_eq_iff (pow_ne_zero 3 h0)]
    linear_combination (-4 * cosh (pt σ / 2) * (sinh (pt σ / 2) ^ 2 - 1 / 2)) * sinh_pt_sq hσ
  have e2 : cosh (pt σ / 2) / sinh (pt σ / 2) = -2 * (sinh (pt σ / 2) * cosh (pt σ / 2)) := by
    rw [div_eq_iff h0]
    linear_combination (2 * cosh (pt σ / 2)) * sinh_pt_sq hσ
  have h3 := h.h3
  have h4 := h.h4
  have h1 := h.h1
  rw [X0] at h3
  rw [X1] at h4
  rw [fV, fV1, lg_pt hσ, e1, e2, u1, u2]
  have h5 := rh_sq
  simp only [fe, fe1, fo, fo1, sinh_pt_sq hσ, cosh_pt hσ, rh_sq]
  constructor
  · linear_combination h3 - 2 * F * psum (wc 1 a D H) (1 / 2) * h5
  · linear_combination (sinh (pt σ / 2) * rh) * h4 - (sinh (pt σ / 2) * rh * 2 * a) * h1 -
      (2 * F * psum (dco (wc 1 a D H)) (1 / 2) * sinh (pt σ / 2) * rh) * h5 +
      (4 * a * B * psum (wc 1 a D H) (1 / 2) * sinh (pt σ / 2) * rh) * h5

end LevelCrossing.Loc
