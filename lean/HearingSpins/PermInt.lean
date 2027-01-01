/-
For Proposition 4.1 of "Hearing the Four Outer Spins" (`phase/inverse.tex`): the integral transform maps the solutions for `(u, v, k)` to solutions for
`(u, k, v)`, with the same `E`, and commutes with the translation by `2πi`.
-/
import HearingSpins.PermLog
import HearingSpins.PermWeight

namespace HearingSpins.Perm

open Complex Filter Topology Set MeasureTheory PhaseRule PhaseRule.Connection

theorem qL_eq (u v k ρ : ℝ) (E : ℂ) {w : ℂ} (hw : w ∈ RH) :
    qL ((u + v) / 2) ((u - v) / 2) (2 * k) ρ E w = qx u v k (ρ / 4) (exp w) + E := by
  obtain ⟨h1, h2, h3⟩ := ne_of hw
  have h0 := exp_ne_zero w
  have e : cosh w = (exp w + (exp w)⁻¹) / 2 := by rw [cosh, exp_neg]
  have e1 : cosh w - 1 = (exp w - 1) ^ 2 / (2 * exp w) := by rw [e]; field_simp; ring
  have e2 : cosh w + 1 = (exp w + 1) ^ 2 / (2 * exp w) := by rw [e]; field_simp; ring
  unfold qL coeff qx
  rw [e1, e2, e]
  push_cast
  field_simp
  ring

/-! ### Continuity in both variables -/

theorem jc_w {F : ℂ → ℂ} (h : ContinuousOn F RH) : JC fun w _ => F w := h.comp continuousOn_fst fun _ hq => hq.1
theorem jc_p {F : ℂ → ℂ} (h : ContinuousOn F RH) : JC fun w θ => F (w + θ * I) :=
  ContinuousOn.comp (f := fun q : ℂ × ℝ => q.1 + q.2 * I) h (by fun_prop) fun _ hq => line_mem hq.1 _
theorem jc_m {F : ℂ → ℂ} (h : ContinuousOn F RH) : JC fun w θ => F (md w θ) :=
  ContinuousOn.comp (f := fun q : ℂ × ℝ => md q.1 q.2) h (by unfold md; fun_prop) fun _ hq => line_mem hq.1 _
theorem JC.add {F G : ℂ → ℝ → ℂ} (h : JC F) (h' : JC G) : JC fun w θ => F w θ + G w θ := ContinuousOn.fun_add h h'
theorem JC.sub {F G : ℂ → ℝ → ℂ} (h : JC F) (h' : JC G) : JC fun w θ => F w θ - G w θ := ContinuousOn.fun_sub h h'
theorem JC.mul {F G : ℂ → ℝ → ℂ} (h : JC F) (h' : JC G) : JC fun w θ => F w θ * G w θ := ContinuousOn.fun_mul h h'
theorem JC.cmul {F : ℂ → ℝ → ℂ} (h : JC F) (c : ℂ) : JC fun w θ => c * F w θ := ContinuousOn.fun_mul continuousOn_const h

theorem con {F F' : ℂ → ℂ} (h : ∀ w ∈ RH, HasDerivAt F (F' w) w) : ContinuousOn F RH := fun w hw => (h w hw).continuousAt.continuousWithinAt

theorem cont' : ContinuousOn (fun w => ch' (exp w)) RH ∧ ContinuousOn (fun w => th' (exp w)) RH ∧ ContinuousOn (fun w => sh' (exp w)) RH ∧
    ContinuousOn (fun w => 2 * ch' (exp w ^ 2)) RH := by
  unfold ch' th' sh'
  refine ⟨ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => pow_ne_zero _ (ne_of hw).1,
    ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => pow_ne_zero _ (ne_of hw).2.1, ?_,
    continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun w hw => pow_ne_zero _ (ne_of hw).2.2)⟩
  exact ((by fun_prop : ContinuousOn exp RH).add ((by fun_prop : ContinuousOn exp RH).inv₀ fun w _ => exp_ne_zero w)).div_const 2

variable {a b s t : ℂ}

theorem Lam_jc : JC (Lam a b s t) := by
  have h1 := con fun w hw => lm_deriv hw
  have h2 := con fun w hw => lp_deriv hw
  have h3 := con fun w (_ : w ∈ RH) => cosh_d w
  have h4 := con fun w hw => ls_deriv hw
  exact (((((((jc_w h1).cmul _).add ((jc_w h2).cmul _)).add ((jc_w h3).cmul _)).add ((jc_p h1).cmul _)).add ((jc_p h2).cmul _)).sub ((jc_p h3).cmul _)).add
    (jc_p h4) |>.add ((jc_m h4).cmul _)

theorem la_jc : JC (pa (la a b s t)) := by
  have h1 := con fun w hw => ch_d hw
  have h2 := con fun w hw => th_d hw
  have h3 := con fun w (_ : w ∈ RH) => sh_d w
  have h4 := con fun w hw => ct_d hw
  have h := (((((((jc_w h1).cmul (-s / 2 - a)).add ((jc_w h2).cmul (-s / 2 - b))).add ((jc_w h3).cmul t)).add ((jc_p h1).cmul a)).add ((jc_p h2).cmul b)).sub
    ((jc_p h3).cmul t)).add (jc_p h4) |>.add ((jc_m h4).cmul (s - 1))
  refine ContinuousOn.congr h fun q _ => ?_
  beta_reduce
  unfold pa la; rw [exp_md]

theorem la'_jc : JC (pa (la' a b s t)) := by
  obtain ⟨h1, h2, h3, h4⟩ := cont'
  have h := (((((((jc_w h1).cmul (-s / 2 - a)).add ((jc_w h2).cmul (-s / 2 - b))).add ((jc_w h3).cmul t)).add ((jc_p h1).cmul a)).add ((jc_p h2).cmul b)).sub
    ((jc_p h3).cmul t)).add (jc_p h4) |>.add ((jc_m h4).cmul (s - 1))
  refine ContinuousOn.congr h fun q _ => ?_
  beta_reduce
  unfold pa la'; rw [exp_md]

/-! ### The integrand and its derivatives in `w` -/

noncomputable def G0 (a b s t : ℂ) (f : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ := exp (Lam a b s t w θ) * f (w + θ * I)
noncomputable def G1 (a b s t : ℂ) (f : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ := exp (Lam a b s t w θ) * (pa (la a b s t) w θ * f (w + θ * I) + deriv f (w + θ * I))
noncomputable def G2 (a b s t : ℂ) (f : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  exp (Lam a b s t w θ) * ((pa (la a b s t) w θ ^ 2 + pa (la' a b s t) w θ) * f (w + θ * I) + 2 * pa (la a b s t) w θ * deriv f (w + θ * I) +
    deriv (deriv f) (w + θ * I))

theorem G_jc {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) : JC (G0 a b s t f) ∧ JC (G1 a b s t f) ∧ JC (G2 a b s t f) := by
  have h0 := jc_p hf.continuousOn
  have h1 := jc_p (hf.deriv isOpen_RH).continuousOn
  have h2 := jc_p ((hf.deriv isOpen_RH).deriv isOpen_RH).continuousOn
  have e : JC fun w θ => exp (Lam a b s t w θ) := ContinuousOn.cexp Lam_jc
  have l : JC (pa (la a b s t)) := la_jc
  refine ⟨e.mul h0, e.mul ((l.mul h0).add h1), ?_⟩
  have h := e.mul ((((l.mul l).add (la'_jc (a := a) (b := b) (s := s) (t := t))).mul h0).add ((l.cmul 2).mul h1) |>.add h2)
  refine ContinuousOn.congr h fun q _ => ?_
  beta_reduce
  unfold G2; ring

theorem G0_w {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {w : ℂ} (hw : w ∈ RH) (θ : ℝ) : HasDerivAt (fun w => G0 a b s t f w θ) (G1 a b s t f w θ) w := by
  refine ((Lam_w hw θ).cexp.fun_mul ((hd1 hf (line_mem hw θ)).comp_add_const w (θ * I))).congr_deriv ?_
  unfold G1; ring

theorem G1_w {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {w : ℂ} (hw : w ∈ RH) (θ : ℝ) : HasDerivAt (fun w => G1 a b s t f w θ) (G2 a b s t f w θ) w := by
  have k0 := (hd1 hf (line_mem hw θ)).comp_add_const w (θ * I)
  have k1 := (hd2 hf (line_mem hw θ)).comp_add_const w (θ * I)
  refine ((Lam_w hw θ).cexp.fun_mul (((la_w hw θ).fun_mul k0).fun_add k1)).congr_deriv ?_
  unfold G2; ring

/-! ### The transform -/

/-- The function whose derivative in `θ` is the integrand of the equation, without the factor `4 sin(θ/2)^s`. -/
noncomputable def Ph (a b s t : ℂ) (f : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  exp w * exp ((θ / 2 : ℝ) * I) * pa (nu a b s t) w θ * exp (Lam a b s t w θ) * f (w + θ * I)

noncomputable def Ph' (a b s t : ℂ) (f : ℂ → ℂ) (w : ℂ) (θ : ℝ) : ℂ :=
  exp w * exp ((θ / 2 : ℝ) * I) * exp (Lam a b s t w θ) * I * ((pa (nu a b s t) w θ / 2 + pa (nu' a b s t) w θ + pa (nu a b s t) w θ * pa (l2 a b s t) w θ) *
    f (w + θ * I) + pa (nu a b s t) w θ * deriv f (w + θ * I))

theorem Ph_th {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) {w : ℂ} (hw : w ∈ RH) (θ : ℝ) : HasDerivAt (Ph a b s t f w) (Ph' a b s t f w θ) θ := by
  have d2 : HasDerivAt (fun θ : ℝ => ((θ / 2 : ℝ) : ℂ) * I) (I / 2) θ := by
    refine (((hasDerivAt_id θ).div_const 2).ofReal_comp.mul_const I).congr_deriv ?_
    push_cast; ring
  have k0 := HasDerivAt.comp θ (hd1 hf (line_mem hw θ)) (line_deriv w θ)
  refine ((((d2.cexp.const_mul (exp w)).fun_mul (nu_th hw θ)).fun_mul (Lam_th hw θ).cexp).fun_mul k0).congr_deriv ?_
  unfold Ph'; simp only [Function.comp_apply]; ring

end HearingSpins.Perm
