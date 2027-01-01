/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 3: the solutions of the ordinary equation in the variable `w`, `z = sinh² (w/2)`, from the
power series in `z` and `1 + z = cosh² (w/2)`.
-/
import LevelCrossing.Series
import PhaseRule.LinearTestSol

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser

/-- The coefficient of the ordinary equation for `m = 1`, `n = 1/2`, `λ = 3`, with complex `ρ`. -/
noncomputable def cf (E ρ w : ℂ) : ℂ := (3 * ρ * cosh w + ρ ^ 2 * cosh w ^ 2 / 2 + 3 / (cosh w - 1)) / 8 + E

noncomputable def pA (E ρ : ℂ) : ℂ := E + (6 * ρ + ρ ^ 2 - 1) / 16
noncomputable def pD (ρ : ℂ) : ℂ := 3 * ρ / 4 + ρ ^ 2 / 4
noncomputable def pH (ρ : ℂ) : ℂ := ρ ^ 2 / 4

/-- the domain of the logarithm of `sinh (w/2)` -/
def G : Set ℂ := {w | sinh (w / 2) ∈ slitPlane}

theorem isOpen_G : IsOpen G := isOpen_slitPlane.preimage (by fun_prop : Continuous fun w : ℂ => sinh (w / 2))
theorem sinh_ne {w : ℂ} (h : w ∈ G) : sinh (w / 2) ≠ 0 := slitPlane_ne_zero h

/-- `z^(3/4)` -/
noncomputable def pw (w : ℂ) : ℂ := exp (3 / 2 * log (sinh (w / 2)))
theorem pw_ne (w : ℂ) : pw w ≠ 0 := exp_ne_zero _

theorem hs (w : ℂ) : HasDerivAt (fun w : ℂ => sinh (w / 2)) (cosh (w / 2) / 2) w := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id' w).div_const 2).csinh
theorem hc (w : ℂ) : HasDerivAt (fun w : ℂ => cosh (w / 2)) (sinh (w / 2) / 2) w := by
  simpa [div_eq_mul_inv] using ((hasDerivAt_id' w).div_const 2).ccosh
theorem hs2 (w : ℂ) : HasDerivAt (fun w : ℂ => sinh (w / 2) ^ 2) (sinh (w / 2) * cosh (w / 2)) w := by
  convert (hs w).fun_pow 2 using 1; push_cast; ring
theorem hc2 (w : ℂ) : HasDerivAt (fun w : ℂ => cosh (w / 2) ^ 2) (sinh (w / 2) * cosh (w / 2)) w := by
  convert (hc w).fun_pow 2 using 1; push_cast; ring
theorem hlog {w : ℂ} (h : w ∈ G) : HasDerivAt (fun w : ℂ => log (sinh (w / 2))) (cosh (w / 2) / 2 / sinh (w / 2)) w := (hs w).clog h
theorem hpw {w : ℂ} (h : w ∈ G) : HasDerivAt pw (3 / 4 * (cosh (w / 2) / sinh (w / 2)) * pw w) w := by
  have h0 := sinh_ne h
  refine ((hlog h).const_mul (3 / 2)).cexp.congr_deriv ?_
  change pw w * _ = _
  field_simp; ring

theorem cosh_half (w : ℂ) : cosh w = 1 + 2 * sinh (w / 2) ^ 2 := by
  have h := cosh_two_mul (w / 2)
  rw [mul_div_cancel₀ w two_ne_zero, cosh_sq] at h
  linear_combination h
theorem cs (w : ℂ) : cosh (w / 2) ^ 2 = sinh (w / 2) ^ 2 + 1 := cosh_sq _

/-- The equation without the factor `z^(3/4)`. -/
theorem sol_of {E ρ : ℂ} {Ω : Set ℂ} (hΩ : IsOpen Ω) (hG : Ω ⊆ G) {y y1 y2 : ℂ → ℂ} (h1 : ∀ w ∈ Ω, HasDerivAt y (y1 w) w)
    (h2 : ∀ w ∈ Ω, HasDerivAt y1 (y2 w) w)
    (h : ∀ w ∈ Ω, y2 w + 3 / 2 * (cosh (w / 2) / sinh (w / 2)) * y1 w =
      (pA E ρ - 1 / 2 + pD ρ * sinh (w / 2) ^ 2 + pH ρ * sinh (w / 2) ^ 4) * y w) : Sol Ω (cf E ρ) fun w => pw w * y w := by
  refine Sol.of_hasDerivAt hΩ (f' := fun w => pw w * (3 / 4 * (cosh (w / 2) / sinh (w / 2)) * y w + y1 w)) (fun w hw => ?_) fun w hw => ?_
  · convert (hpw (hG hw)).mul (h1 w hw) using 1; ring
  · have h0 := sinh_ne (hG hw)
    convert (hpw (hG hw)).fun_mul ((((hc w).fun_div (hs w) h0).const_mul (3 / 4)).fun_mul (h1 w hw) |>.fun_add (h2 w hw)) using 1
    have h3 : cosh w - 1 = 2 * sinh (w / 2) ^ 2 := by rw [cosh_half]; ring
    have h4 := cs w
    have h5 : y2 w = (pA E ρ - 1 / 2 + pD ρ * sinh (w / 2) ^ 2 + pH ρ * sinh (w / 2) ^ 4) * y w - 3 / 2 * (cosh (w / 2) / sinh (w / 2)) * y1 w := by
      linear_combination h w hw
    rw [h5, cf, h3, cosh_half, pA, pD, pH]
    field_simp
    ring_nf
    simp only [show cosh (w * (1 / 2)) ^ 2 = sinh (w * (1 / 2)) ^ 2 + 1 from cosh_sq _]
    ring

variable {a D H : ℂ} {R : ℝ}

theorem psS {b : ℕ → ℂ} (hb : Conv b R) {w : ℂ} (hw : ‖sinh (w / 2) ^ 2‖ < R) :
    HasDerivAt (fun w : ℂ => psum b (sinh (w / 2) ^ 2)) (psum (dco b) (sinh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2))) w :=
  HasDerivAt.comp (h₂ := psum b) w (hb.hasDerivAt hw) (hs2 w)
theorem psC {b : ℕ → ℂ} (hb : Conv b R) {w : ℂ} (hw : ‖cosh (w / 2) ^ 2‖ < R) :
    HasDerivAt (fun w : ℂ => psum b (cosh (w / 2) ^ 2)) (psum (dco b) (cosh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2))) w :=
  HasDerivAt.comp (h₂ := psum b) w (hb.hasDerivAt hw) (hc2 w)

/-- the regular solution at `z = 0` -/
noncomputable def fU (a D H w : ℂ) : ℂ := psum (uc a D H) (sinh (w / 2) ^ 2)
noncomputable def fU1 (a D H w : ℂ) : ℂ := psum (dco (uc a D H)) (sinh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2))
/-- the logarithm of `2 z`, divided by two -/
noncomputable def lg (w : ℂ) : ℂ := log (sinh (w / 2)) + (Real.log 2 / 2 : ℝ)
/-- the singular solution at `z = 0` -/
noncomputable def fV (a D H w : ℂ) : ℂ := -1 / sinh (w / 2) ^ 2 + psum (vc a D H) (sinh (w / 2) ^ 2) - 2 * a * lg w * fU a D H w
noncomputable def fV1 (a D H w : ℂ) : ℂ := cosh (w / 2) / sinh (w / 2) ^ 3 + psum (dco (vc a D H)) (sinh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2)) -
  a * (cosh (w / 2) / sinh (w / 2)) * fU a D H w - 2 * a * lg w * fU1 a D H w
/-- the two solutions at `z = -1` -/
noncomputable def fe (a D H w : ℂ) : ℂ := psum (wc 0 a D H) (cosh (w / 2) ^ 2)
noncomputable def fe1 (a D H w : ℂ) : ℂ := psum (dco (wc 0 a D H)) (cosh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2))
noncomputable def fo (a D H w : ℂ) : ℂ := cosh (w / 2) * psum (wc 1 a D H) (cosh (w / 2) ^ 2)
noncomputable def fo1 (a D H w : ℂ) : ℂ := sinh (w / 2) / 2 * psum (wc 1 a D H) (cosh (w / 2) ^ 2) +
  cosh (w / 2) * (psum (dco (wc 1 a D H)) (cosh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2)))

theorem hasDerivAt_sc (w : ℂ) : HasDerivAt (fun w : ℂ => sinh (w / 2) * cosh (w / 2)) ((cosh (w / 2) ^ 2 + sinh (w / 2) ^ 2) / 2) w := by
  convert (hs w).fun_mul (hc w) using 1; ring

section U
variable (hu : Conv (uc a D H) R) {w : ℂ} (hw : ‖sinh (w / 2) ^ 2‖ < R)
include hu hw

theorem hfU : HasDerivAt (fU a D H) (fU1 a D H w) w := psS hu hw

theorem hfU1 : HasDerivAt (fU1 a D H) (psum (dco (dco (uc a D H))) (sinh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2)) ^ 2 +
    psum (dco (uc a D H)) (sinh (w / 2) ^ 2) * ((cosh (w / 2) ^ 2 + sinh (w / 2) ^ 2) / 2)) w := by
  exact ((psS hu.dco hw).fun_mul (hasDerivAt_sc w)).congr_deriv (by ring)
end U

theorem hlg {w : ℂ} (h : w ∈ G) : HasDerivAt lg (cosh (w / 2) / 2 / sinh (w / 2)) w := (hlog h).add_const _

section V
variable (hu : Conv (uc a D H) R) (hv : Conv (vc a D H) R) {w : ℂ} (h : w ∈ G) (hw : ‖sinh (w / 2) ^ 2‖ < R)
include hu hv h hw

theorem hfV : HasDerivAt (fV a D H) (fV1 a D H w) w := by
  have h0 := sinh_ne h
  have k1 := (hs2 w).fun_inv (pow_ne_zero 2 h0)
  have k2 := psS hv hw
  have k3 := ((hlg h).const_mul (2 * a)).fun_mul (hfU hu hw)
  convert ((k1.fun_neg).fun_add k2).fun_sub k3 using 1
  · funext x; simp only [fV]; ring
  · rw [fV1]; field_simp; ring

theorem hfV1 : HasDerivAt (fV1 a D H) (1 / 2 / sinh (w / 2) ^ 2 - 3 / 2 * cosh (w / 2) ^ 2 / sinh (w / 2) ^ 4 +
    psum (dco (dco (vc a D H))) (sinh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2)) ^ 2 +
    psum (dco (vc a D H)) (sinh (w / 2) ^ 2) * ((cosh (w / 2) ^ 2 + sinh (w / 2) ^ 2) / 2) -
    a * ((1 / 2 - cosh (w / 2) ^ 2 / sinh (w / 2) ^ 2 / 2) * fU a D H w + cosh (w / 2) / sinh (w / 2) * fU1 a D H w) -
    (a * (cosh (w / 2) / sinh (w / 2)) * fU1 a D H w + 2 * a * lg w *
      (psum (dco (dco (uc a D H))) (sinh (w / 2) ^ 2) * (sinh (w / 2) * cosh (w / 2)) ^ 2 +
        psum (dco (uc a D H)) (sinh (w / 2) ^ 2) * ((cosh (w / 2) ^ 2 + sinh (w / 2) ^ 2) / 2)))) w := by
  have h0 := sinh_ne h
  have k1 := (hc w).fun_div ((hs w).fun_pow 3) (pow_ne_zero 3 h0)
  have k2 := (psS hv.dco hw).fun_mul (hasDerivAt_sc w)
  have k3 := (((hc w).fun_div (hs w) h0).const_mul a).fun_mul (hfU hu hw)
  have k4 := ((hlg h).const_mul (2 * a)).fun_mul (hfU1 hu hw)
  refine (((k1.fun_add k2).fun_sub k3).fun_sub k4).congr_deriv ?_
  push_cast
  field_simp
  ring
end V

theorem sol_U {E ρ : ℂ} (hu : Conv (uc (pA E ρ) (pD ρ) (pH ρ)) R) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hG : Ω ⊆ G) (hR : ∀ w ∈ Ω, ‖sinh (w / 2) ^ 2‖ < R) :
    Sol Ω (cf E ρ) fun w => pw w * fU (pA E ρ) (pD ρ) (pH ρ) w := by
  refine sol_of hΩ hG (fun w hw => hfU hu (hR w hw)) (fun w hw => hfU1 hu (hR w hw)) fun w hw => ?_
  have h0 := sinh_ne (hG hw)
  have h1 := uc_ode _ _ _ hu (hR w hw)
  have h2 := cs w
  rw [fU, fU1]
  field_simp
  simp only [h2]
  linear_combination 2 * h1

theorem sol_V {E ρ : ℂ} (hu : Conv (uc (pA E ρ) (pD ρ) (pH ρ)) R) (hv : Conv (vc (pA E ρ) (pD ρ) (pH ρ)) R) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hG : Ω ⊆ G)
    (hR : ∀ w ∈ Ω, ‖sinh (w / 2) ^ 2‖ < R) : Sol Ω (cf E ρ) fun w => pw w * fV (pA E ρ) (pD ρ) (pH ρ) w := by
  refine sol_of hΩ hG (fun w hw => hfV hu hv (hG hw) (hR w hw)) (fun w hw => hfV1 hu hv (hG hw) (hR w hw)) fun w hw => ?_
  have h0 := sinh_ne (hG hw)
  have h1 := uc_ode _ _ _ hu (hR w hw)
  have h3 := vc_ode _ _ _ hv hu (hR w hw)
  have h2 := cs w
  rw [fV, fV1, fU, fU1]
  set s := sinh (w / 2)
  set c := cosh (w / 2)
  set a := pA E ρ
  set d := pD ρ
  set h := pH ρ
  rw [← sub_eq_zero, ← mul_right_inj' (pow_ne_zero 4 h0), mul_zero]
  field_simp
  simp only [h2]
  linear_combination 2 * s ^ 2 * h3 - 4 * a * lg w * s ^ 4 * h1

theorem sol_e {E ρ : ℂ} (hu : Conv (wc 0 (pA E ρ) (pD ρ) (pH ρ)) R) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hG : Ω ⊆ G) (hR : ∀ w ∈ Ω, ‖cosh (w / 2) ^ 2‖ < R) :
    Sol Ω (cf E ρ) fun w => pw w * fe (pA E ρ) (pD ρ) (pH ρ) w := by
  refine sol_of (y1 := fe1 (pA E ρ) (pD ρ) (pH ρ)) hΩ hG (fun w hw => psC hu (hR w hw))
    (fun w hw => (psC hu.dco (hR w hw)).fun_mul (hasDerivAt_sc w)) fun w hw => ?_
  have h0 := sinh_ne (hG hw)
  have h1 := wc_ode _ _ _ (Or.inl rfl) hu (hR w hw)
  have h2 : sinh (w / 2) ^ 2 = cosh (w / 2) ^ 2 - 1 := by rw [cs]; ring
  rw [fe, fe1]
  field_simp
  simp only [show sinh (w / 2) ^ 4 = (cosh (w / 2) ^ 2 - 1) ^ 2 by rw [← h2]; ring, h2]
  linear_combination 2 * h1

theorem hfo {w : ℂ} (hu : Conv (wc 1 a D H) R) (hR : ‖cosh (w / 2) ^ 2‖ < R) : HasDerivAt (fo a D H) (fo1 a D H w) w :=
  (hc w).fun_mul (psC hu hR)
theorem hfe {w : ℂ} (hu : Conv (wc 0 a D H) R) (hR : ‖cosh (w / 2) ^ 2‖ < R) : HasDerivAt (fe a D H) (fe1 a D H w) w :=
  psC hu hR

theorem sol_o {E ρ : ℂ} (hu : Conv (wc 1 (pA E ρ) (pD ρ) (pH ρ)) R) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hG : Ω ⊆ G) (hR : ∀ w ∈ Ω, ‖cosh (w / 2) ^ 2‖ < R) :
    Sol Ω (cf E ρ) fun w => pw w * fo (pA E ρ) (pD ρ) (pH ρ) w := by
  refine sol_of (y1 := fo1 (pA E ρ) (pD ρ) (pH ρ)) hΩ hG (fun w hw => hfo hu (hR w hw))
    (fun w hw => (((hs w).div_const 2).fun_mul (psC hu (hR w hw))).fun_add
      ((hc w).fun_mul ((psC hu.dco (hR w hw)).fun_mul (hasDerivAt_sc w)))) fun w hw => ?_
  have h0 := sinh_ne (hG hw)
  have h1 := wc_ode _ _ _ (Or.inr rfl) hu (hR w hw)
  have h2 : sinh (w / 2) ^ 2 = cosh (w / 2) ^ 2 - 1 := by rw [cs]; ring
  rw [fo, fo1]
  field_simp
  simp only [show sinh (w / 2) ^ 4 = (cosh (w / 2) ^ 2 - 1) ^ 2 by rw [← h2]; ring, h2]
  linear_combination 4 * cosh (w / 2) * h1

end LevelCrossing.Loc
