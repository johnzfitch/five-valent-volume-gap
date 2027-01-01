/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the logarithm of the kernel on the right half-plane, its derivatives in the
point `w` and in the angle `θ`, and its period.
-/
import HearingSpins.PermKernel

namespace HearingSpins.Perm

open Complex Filter Topology Set PhaseRule PhaseRule.Connection

/-- Up to constants the logarithms of `cosh w - 1`, `cosh w + 1`, `sinh w`. -/
noncomputable def lm (w : ℂ) : ℂ := w + 2 * log (1 - exp (-w))
noncomputable def lp (w : ℂ) : ℂ := w + 2 * log (1 + exp (-w))
noncomputable def ls (w : ℂ) : ℂ := w + log (1 - exp (-w) ^ 2)

theorem slit {z : ℂ} (h : ‖z‖ < 1) : 1 - z ∈ slitPlane ∧ 1 + z ∈ slitPlane := by
  have h1 := (abs_le.1 (abs_re_le_norm z))
  exact ⟨Or.inl (by rw [sub_re, one_re]; linarith), Or.inl (by rw [add_re, one_re]; linarith)⟩

theorem ne_of {w : ℂ} (hw : w ∈ RH) : exp w - 1 ≠ 0 ∧ exp w + 1 ≠ 0 ∧ exp w ^ 2 - 1 ≠ 0 := by
  have h1 : 1 < ‖exp w‖ := by rw [norm_exp]; exact Real.one_lt_exp_iff.2 hw
  have h2 : exp w - 1 ≠ 0 := fun h => by rw [sub_eq_zero.1 h] at h1; simp at h1
  have h3 : exp w + 1 ≠ 0 := fun h => by rw [eq_neg_of_add_eq_zero_left h] at h1; simp at h1
  exact ⟨h2, h3, by rw [show exp w ^ 2 - 1 = (exp w - 1) * (exp w + 1) by ring]; exact mul_ne_zero h2 h3⟩

section
variable {w : ℂ} (hw : w ∈ RH)
include hw

theorem lm_deriv : HasDerivAt lm (ch (exp w)) w := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  have h4 := (slit (norm_expneg_lt hw)).1
  have h := (hasDerivAt_id w).add ((((hasDerivAt_neg w).cexp.const_sub 1).clog h4).const_mul 2)
  refine h.congr_deriv ?_
  have h5 := slitPlane_ne_zero h4
  have h0 := exp_ne_zero w
  have h6 : exp w * (1 - exp (-w)) = exp w - 1 := by rw [mul_sub, ← exp_add]; simp
  have h7 : 1 - exp (-w) = (exp w - 1) / exp w := by rw [← h6]; field_simp
  rw [h7, exp_neg]; unfold ch; field_simp; ring

theorem lp_deriv : HasDerivAt lp (th (exp w)) w := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  have h4 := (slit (norm_expneg_lt hw)).2
  have h := (hasDerivAt_id w).add ((((hasDerivAt_neg w).cexp.const_add 1).clog h4).const_mul 2)
  refine h.congr_deriv ?_
  have h0 := exp_ne_zero w
  have h7 : 1 + exp (-w) = (exp w + 1) / exp w := by rw [exp_neg]; field_simp
  rw [h7, exp_neg]; unfold th; field_simp; ring

theorem ls_deriv : HasDerivAt ls (ct (exp w ^ 2)) w := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  have h4 : 1 - exp (-w) ^ 2 ∈ slitPlane := (slit (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) (norm_expneg_lt hw) two_ne_zero)).1
  have h := (hasDerivAt_id w).add ((((hasDerivAt_neg w).cexp.fun_pow 2).const_sub 1).clog h4)
  refine h.congr_deriv ?_
  have h0 := exp_ne_zero w
  have h7 : 1 - exp (-w) ^ 2 = (exp w ^ 2 - 1) / exp w ^ 2 := by rw [exp_neg]; field_simp
  rw [h7, exp_neg]; unfold ct
  simp only [show 2 - 1 = 1 from rfl, pow_one]
  field_simp; push_cast; ring

omit hw in
theorem cosh_d (w : ℂ) : HasDerivAt cosh (sh (exp w)) w := by
  refine (hasDerivAt_cosh w).congr_deriv ?_
  unfold sh; rw [sinh, exp_neg]

theorem ch_d : HasDerivAt (fun w => ch (exp w)) (ch' (exp w)) w := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  refine (((hasDerivAt_exp w).add_const 1).div ((hasDerivAt_exp w).sub_const 1) h1).congr_deriv ?_
  unfold ch'; field_simp; ring

theorem th_d : HasDerivAt (fun w => th (exp w)) (th' (exp w)) w := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  refine (((hasDerivAt_exp w).sub_const 1).div ((hasDerivAt_exp w).add_const 1) h2).congr_deriv ?_
  unfold th'; field_simp; ring

omit hw in
theorem sh_d (w : ℂ) : HasDerivAt (fun w => sh (exp w)) (sh' (exp w)) w := by
  have h0 := exp_ne_zero w
  refine (((hasDerivAt_exp w).sub ((hasDerivAt_exp w).inv h0)).div_const 2).congr_deriv ?_
  unfold sh'; field_simp; ring

theorem ct_d : HasDerivAt (fun w => ct (exp w ^ 2)) (2 * ch' (exp w ^ 2)) w := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  refine ((((hasDerivAt_exp w).fun_pow 2).add_const 1).div (((hasDerivAt_exp w).fun_pow 2).sub_const 1) h3).congr_deriv ?_
  unfold ch'; field_simp; ring

omit hw in
theorem shifts (w : ℂ) : lm (w + per) = lm w + per ∧ lp (w + per) = lp w + per ∧ ls (w + per) = ls w + per ∧ cosh (w + per) = cosh w := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold lm; rw [exp_neg_per]; ring
  · unfold lp; rw [exp_neg_per]; ring
  · unfold ls; rw [exp_neg_per]; ring
  · rw [cosh, cosh, exp_per, exp_neg_per]

end

/-! ### The kernel -/

/-- The middle point `w + iθ/2`. -/
noncomputable def md (w : ℂ) (θ : ℝ) : ℂ := w + (θ / 2 : ℝ) * I

theorem exp_md (w : ℂ) (θ : ℝ) : exp w * exp (w + θ * I) = exp (md w θ) ^ 2 := by
  rw [← exp_add, ← exp_nat_mul]; unfold md; congr 1; push_cast; ring

noncomputable def Lam (a b s t : ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  (-s / 2 - a) * lm w + (-s / 2 - b) * lp w + t * cosh w + a * lm (w + θ * I) + b * lp (w + θ * I) - t * cosh (w + θ * I) + ls (w + θ * I) +
    (s - 1) * ls (md w θ)

/-- `la`, `la'`, `l2`, `nu`, `nu'` along the path. -/
noncomputable def pa (F : ℂ → ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ := F (exp w) (exp (w + θ * I))

variable {a b s t : ℂ}

theorem Lam_per (w : ℂ) (θ : ℝ) : Lam a b s t (w + per) θ = Lam a b s t w θ := by
  have e1 : w + per + θ * I = w + θ * I + per := by ring
  have e2 : md (w + per) θ = md w θ + per := by unfold md; ring
  unfold Lam
  rw [e1, e2, (shifts w).1, (shifts w).2.1, (shifts w).2.2.2, (shifts (w + θ * I)).1, (shifts (w + θ * I)).2.1, (shifts (w + θ * I)).2.2.1,
    (shifts (w + θ * I)).2.2.2, (shifts (md w θ)).2.2.1]
  ring

section
variable {w : ℂ} (hw : w ∈ RH) (θ : ℝ)
include hw

theorem md_mem : md w θ ∈ RH := line_mem hw _

theorem Lam_w : HasDerivAt (fun w => Lam a b s t w θ) (pa (la a b s t) w θ) w := by
  have hp := line_mem hw θ
  have hm := md_mem hw θ
  have k1 := (lm_deriv hp).comp_add_const w (θ * I)
  have k2 := (lp_deriv hp).comp_add_const w (θ * I)
  have k3 := (cosh_d (w + θ * I)).comp_add_const w (θ * I)
  have k4 := (ls_deriv hp).comp_add_const w (θ * I)
  have k5 := (ls_deriv hm).comp_add_const w ((θ / 2 : ℝ) * I)
  have h := ((((((((lm_deriv hw).const_mul (-s / 2 - a)).fun_add ((lp_deriv hw).const_mul (-s / 2 - b))).fun_add ((cosh_d w).const_mul t)).fun_add
    (k1.const_mul a)).fun_add (k2.const_mul b)).fun_sub (k3.const_mul t)).fun_add k4).fun_add (k5.const_mul (s - 1))
  refine h.congr_deriv ?_
  unfold pa la; rw [exp_md]

theorem la_w : HasDerivAt (fun w => pa (la a b s t) w θ) (pa (la' a b s t) w θ) w := by
  have hp := line_mem hw θ
  have hm := md_mem hw θ
  have k1 := (ch_d hp).comp_add_const w (θ * I)
  have k2 := (th_d hp).comp_add_const w (θ * I)
  have k3 := (sh_d (w + θ * I)).comp_add_const w (θ * I)
  have k4 := (ct_d hp).comp_add_const w (θ * I)
  have k5 := (ct_d hm).comp_add_const w ((θ / 2 : ℝ) * I)
  have h := ((((((((ch_d hw).const_mul (-s / 2 - a)).fun_add ((th_d hw).const_mul (-s / 2 - b))).fun_add ((sh_d w).const_mul t)).fun_add
    (k1.const_mul a)).fun_add (k2.const_mul b)).fun_sub (k3.const_mul t)).fun_add k4).fun_add (k5.const_mul (s - 1))
  have e : (fun w => pa (la a b s t) w θ) = fun w => (-s / 2 - a) * ch (exp w) + (-s / 2 - b) * th (exp w) + t * sh (exp w) + a * ch (exp (w + θ * I)) +
      b * th (exp (w + θ * I)) - t * sh (exp (w + θ * I)) + ct (exp (w + θ * I) ^ 2) + (s - 1) * ct (exp (md w θ) ^ 2) := by
    funext w; unfold pa la; rw [exp_md]
  rw [e]
  refine h.congr_deriv ?_
  unfold pa la'; rw [exp_md]

theorem Lam_th : HasDerivAt (fun θ : ℝ => Lam a b s t w θ) (I * pa (l2 a b s t) w θ) θ := by
  have hp := line_mem hw θ
  have hm := md_mem hw θ
  have d1 := line_deriv w θ
  have d2 : HasDerivAt (fun θ : ℝ => md w θ) (I / 2) θ := by
    have := (((hasDerivAt_id θ).div_const 2).ofReal_comp.mul_const I).const_add w
    refine this.congr_deriv ?_
    push_cast; ring
  have k1 := HasDerivAt.comp θ (lm_deriv hp) d1
  have k2 := HasDerivAt.comp θ (lp_deriv hp) d1
  have k3 := HasDerivAt.comp θ (cosh_d (w + θ * I)) d1
  have k4 := HasDerivAt.comp θ (ls_deriv hp) d1
  have k5 := HasDerivAt.comp θ (ls_deriv hm) d2
  have h := (((((k1.const_mul a).const_add ((-s / 2 - a) * lm w + (-s / 2 - b) * lp w + t * cosh w)).fun_add (k2.const_mul b)).fun_sub
    (k3.const_mul t)).fun_add k4).fun_add (k5.const_mul (s - 1))
  refine h.congr_deriv ?_
  unfold pa l2; rw [exp_md]; ring

theorem nu_th : HasDerivAt (fun θ : ℝ => pa (nu a b s t) w θ) (I * pa (nu' a b s t) w θ) θ := by
  obtain ⟨p1, p2, p3⟩ := ne_of (line_mem hw θ)
  obtain ⟨w1, w2, w3⟩ := ne_of hw
  have h5 := (ne_of (md_mem hw θ)).2.2
  rw [← exp_md] at h5
  have hy := exp_ne_zero (w + θ * I)
  have hx := exp_ne_zero w
  have d := (line_deriv w θ).cexp
  unfold pa
  set x := exp w
  set y := exp (w + θ * I) with hyd
  have D : HasDerivAt (fun y => nu a b s t x y) (nu' a b s t x y / y) y := by
    have i := hasDerivAt_id' y
    have c1 := ((hasDerivAt_const y (-2 * a)).div ((i.sub_const 1).mul_const (x - 1)) (mul_ne_zero p1 w1))
    have c2 := ((hasDerivAt_const y (2 * b)).div ((i.add_const 1).mul_const (x + 1)) (mul_ne_zero p2 w2))
    have c3 := (((i.const_mul x).inv (mul_ne_zero hx hy)).const_add 1).const_mul (t / 2)
    have c4 := ((i.const_add x).const_mul 2).div (((i.fun_pow 2).sub_const 1).mul_const (x ^ 2 - 1)) (mul_ne_zero p3 w3)
    have c5 := (hasDerivAt_const y (2 * (s - 1) * x)).div (((i.const_mul x).sub_const 1).mul_const (x ^ 2 - 1)) (mul_ne_zero h5 w3)
    refine ((((c1.add c2).sub c3).sub c4).sub c5).congr_deriv ?_
    have e1 : ∀ A B C D E A' B' C' D' E' : ℂ, A = A' → B = -B' → C = -C' → D = -D' → E = -E' → A + B - C - D - E = A' - B' + C' + D' + E' := by
      rintro _ _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl; ring
    have e2 : nu' a b s t x y / y = 2 * a * y / ((y - 1) ^ 2 * (x - 1)) / y - 2 * b * y / ((y + 1) ^ 2 * (x + 1)) / y + t / 2 * (x * y)⁻¹ / y +
        2 * y * (y ^ 2 + 2 * x * y + 1) / ((y ^ 2 - 1) ^ 2 * (x ^ 2 - 1)) / y + 2 * (s - 1) * x * (x * y) / ((x * y - 1) ^ 2 * (x ^ 2 - 1)) / y := by
      unfold nu'; ring
    rw [e2]
    refine e1 _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ <;> field_simp <;> ring
  have := HasDerivAt.comp θ (h₂ := fun y => nu a b s t x y) (by rw [← hyd]; exact D) d
  refine this.congr_deriv ?_
  field_simp

end

end HearingSpins.Perm
