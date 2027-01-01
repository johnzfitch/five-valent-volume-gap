/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 4, "The positive ray": a solution on the positive ray by Taylor steps from `z` to `5z/4`.
-/
import LevelCrossing.Pair

namespace LevelCrossing.Loc

open PhaseRule PhaseRule.Connection PhaseRule.LinearTest Complex Ser

/-- the point of the ray with `sinh² (x/2) = z` -/
noncomputable def xz (z : ℝ) : ℝ := 2 * Real.arsinh √z

theorem xz_pos {z : ℝ} (hz : 0 < z) : 0 < xz z := mul_pos two_pos (Real.arsinh_pos_iff.2 (Real.sqrt_pos.2 hz))
theorem xz_mono {z z' : ℝ} (h : z ≤ z') : xz z ≤ xz z' :=
  mul_le_mul_of_nonneg_left (Real.arsinh_le_arsinh.2 (Real.sqrt_le_sqrt h)) two_pos.le
theorem sinh_xz {z : ℝ} : sinh ((xz z : ℂ) / 2) = ((√z : ℝ) : ℂ) := by
  have : ((xz z : ℂ) / 2) = ((Real.arsinh √z : ℝ) : ℂ) := by rw [xz]; push_cast; ring
  rw [this, ← ofReal_sinh, Real.sinh_arsinh]
theorem sinh_xz_sq {z : ℝ} (hz : 0 ≤ z) : sinh ((xz z : ℂ) / 2) ^ 2 = z := by
  rw [sinh_xz, ← ofReal_pow, Real.sq_sqrt hz]

theorem real_G {x : ℝ} (hx : 0 < x) : (x : ℂ) ∈ G := by
  have h : 0 < Real.sinh (x / 2) := Real.sinh_pos_iff.2 (by linarith)
  have e : sinh ((x : ℂ) / 2) = (Real.sinh (x / 2) : ℝ) := by push_cast; rfl
  change sinh ((x : ℂ) / 2) ∈ slitPlane
  rw [e]; exact ofReal_mem_slitPlane.2 h

/-- The Cauchy data of a solution at the point `z`, without the factor `z^(3/4)`: `y₀` is the value and `y₁` is `z` times the derivative in `z`. -/
def Dat (f : ℂ → ℂ) (z : ℝ) (p : ℂ × ℂ) : Prop :=
  f (xz z) = pw (xz z) * p.1 ∧ deriv f (xz z) =
    pw (xz z) * (3 / 4 * (cosh ((xz z : ℂ) / 2) / sinh ((xz z : ℂ) / 2)) * p.1 + p.2 / z * (sinh ((xz z : ℂ) / 2) * cosh ((xz z : ℂ) / 2)))

/-- the coefficients of the Taylor series -/
noncomputable def tq (a D H : ℂ) (z : ℝ) (p : ℂ × ℂ) : ℕ → ℂ :=
  tc ((z / (1 + z) : ℝ) : ℂ) ((z / (1 + z) : ℝ) * (1 / 2 - a - D * z - H * z ^ 2)) (-((z / (1 + z) : ℝ) * z * (D + 2 * H * z)))
    (-((z / (1 + z) : ℝ) * z ^ 2 * H)) p.1 p.2

/-- One step. -/
noncomputable def nxt (a D H : ℂ) (z : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (psum (tq a D H z p) (1 / 4), 5 * (1 / 4 * psum (dco (tq a D H z p)) (1 / 4)))

theorem t_mem {z : ℝ} (hz : 0 < z) : 0 ≤ z / (1 + z) ∧ z / (1 + z) ≤ 1 := ⟨by positivity, by rw [div_le_one (by positivity)]; linarith⟩

theorem conv_tq (a D H : ℂ) {z : ℝ} (hz : 0 < z) (p : ℂ × ℂ) : Conv (tq a D H z p) (1 / 3) := conv_tc (t_mem hz).1 (t_mem hz).2 _ _ _ _ _

/-- The Taylor series is a solution near the point `z`. -/
theorem sol_tq {E ρ : ℂ} {z : ℝ} (hz : 0 < z) (p : ℂ × ℂ) {Ω : Set ℂ} (hΩ : IsOpen Ω) (hG : Ω ⊆ G)
    (hR : ∀ w ∈ Ω, ‖(sinh (w / 2) ^ 2 - z) / z‖ < 1 / 3) :
    Sol Ω (cf E ρ) fun w => pw w * psum (tq (pA E ρ) (pD ρ) (pH ρ) z p) ((sinh (w / 2) ^ 2 - z) / z) := by
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hz1 : (1 + z : ℂ) ≠ 0 := by have : 1 + z ≠ 0 := by positivity
                                   exact_mod_cast this
  have hc := conv_tq (pA E ρ) (pD ρ) (pH ρ) hz p
  set b := tq (pA E ρ) (pD ρ) (pH ρ) z p with hb
  have hx : ∀ w : ℂ, HasDerivAt (fun w : ℂ => (sinh (w / 2) ^ 2 - z) / z) (sinh (w / 2) * cosh (w / 2) / z) w := fun w =>
    ((hs2 w).sub_const _).div_const _
  have h1 : ∀ w ∈ Ω, HasDerivAt (fun w : ℂ => psum b ((sinh (w / 2) ^ 2 - z) / z)) (psum (dco b) ((sinh (w / 2) ^ 2 - z) / z) *
      (sinh (w / 2) * cosh (w / 2) / z)) w := fun w hw => HasDerivAt.comp (h₂ := psum b) w (hc.hasDerivAt (hR w hw)) (hx w)
  have h2 : ∀ w ∈ Ω, HasDerivAt (fun w : ℂ => psum (dco b) ((sinh (w / 2) ^ 2 - z) / z)) (psum (dco (dco b)) ((sinh (w / 2) ^ 2 - z) / z) *
      (sinh (w / 2) * cosh (w / 2) / z)) w := fun w hw => HasDerivAt.comp (h₂ := psum (dco b)) w (hc.dco.hasDerivAt (hR w hw)) (hx w)
  refine sol_of hΩ hG h1 (fun w hw => (h2 w hw).fun_mul ((hasDerivAt_sc w).div_const _)) fun w hw => ?_
  have h0 := sinh_ne (hG hw)
  have ho := tc_ode _ _ _ _ _ _ (show Conv (tc _ _ _ _ _ _) (1 / 3) from hc) (hR w hw)
  change (1 + _) * (1 + _ * _) * psum (dco (dco b)) _ + _ * psum (dco b) _ + _ * psum b _ = 0 at ho
  have h3 := cs w
  set s := sinh (w / 2)
  set u := (s ^ 2 - z) / z with hu
  have hs3 : s ^ 2 = z * (1 + u) := by rw [hu]; field_simp; ring
  have hs4 : s ^ 4 = z ^ 2 * (1 + u) ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, hs3]; ring
  generalize psum (dco (dco b)) u = y2 at ho ⊢
  generalize psum (dco b) u = y1 at ho ⊢
  generalize psum b u = y0 at ho ⊢
  clear_value u s
  push_cast at ho
  field_simp at ho ⊢
  simp only [h3, hs4, hs3]
  linear_combination (z : ℂ) * ho

/-- **The Taylor step.** -/
theorem dat_step {E ρ : ℂ} {f : ℂ → ℂ} (hf : Sol P0 (cf E ρ) f) {z : ℝ} (hz : 0 < z) {p : ℂ × ℂ} (h : Dat f z p) :
    Dat f (5 / 4 * z) (nxt (pA E ρ) (pD ρ) (pH ρ) z p) := by
  have hz0 : (z : ℂ) ≠ 0 := by exact_mod_cast hz.ne'
  have hc := conv_tq (pA E ρ) (pD ρ) (pH ρ) hz p
  set b := tq (pA E ρ) (pD ρ) (pH ρ) z p with hb
  have hx0 := xz_pos hz
  have hx1 : xz z ≤ xz (5 / 4 * z) := xz_mono (by linarith)
  set O : Set ℂ := {w | w ∈ P0 ∧ w ∈ G ∧ ‖(sinh (w / 2) ^ 2 - z) / z‖ < 1 / 3} with hO
  have hOo : IsOpen O := isOpen_P0.inter (isOpen_G.inter (isOpen_lt (f := fun w : ℂ => ‖(sinh (w / 2) ^ 2 - z) / z‖) (by fun_prop) continuous_const))
  -- the segment lies in the open set
  have hseg : (fun x : ℝ => (x : ℂ)) '' Set.Icc (xz z) (xz (5 / 4 * z)) ⊆ O := by
    rintro _ ⟨x, ⟨h1, h2⟩, rfl⟩
    have hx := hx0.trans_le h1
    refine ⟨by simpa [P0], real_G hx, ?_⟩
    have e : sinh ((x : ℂ) / 2) = (Real.sinh (x / 2) : ℝ) := by push_cast; rfl
    have e1 : ∀ {z : ℝ}, 0 ≤ z → Real.sinh (xz z / 2) ^ 2 = z := fun {z} hz => by
      rw [xz, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh, Real.sq_sqrt hz]
    have l1 : z ≤ Real.sinh (x / 2) ^ 2 := by
      rw [← e1 hz.le]
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by linarith)) (Real.sinh_le_sinh.2 (by linarith)) 2
    have l2 : Real.sinh (x / 2) ^ 2 ≤ 5 / 4 * z := by
      rw [← e1 (show 0 ≤ 5 / 4 * z by positivity)]
      exact pow_le_pow_left₀ (Real.sinh_nonneg_iff.2 (by linarith)) (Real.sinh_le_sinh.2 (by linarith)) 2
    rw [e, show (((Real.sinh (x / 2) : ℝ) : ℂ) ^ 2 - z) / z = (((Real.sinh (x / 2) ^ 2 - z) / z : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (by linarith) hz.le), div_lt_iff₀ hz]
    linarith
  obtain ⟨δ, hδ, hth⟩ := (isCompact_Icc.image continuous_ofReal).exists_thickening_subset_open hOo hseg
  set Ω := Metric.thickening δ ((fun x : ℝ => (x : ℂ)) '' Set.Icc (xz z) (xz (5 / 4 * z))) with hΩ
  have hconv : Convex ℝ Ω := by
    refine Convex.thickening ?_ δ
    exact (convex_Icc (xz z) (xz (5 / 4 * z))).linear_image ofRealCLM.toLinearMap
  have hself : (fun x : ℝ => (x : ℂ)) '' Set.Icc (xz z) (xz (5 / 4 * z)) ⊆ Ω := Metric.self_subset_thickening hδ _
  have m0 : ((xz z : ℝ) : ℂ) ∈ Ω := hself ⟨_, ⟨le_rfl, hx1⟩, rfl⟩
  have m1 : ((xz (5 / 4 * z) : ℝ) : ℂ) ∈ Ω := hself ⟨_, ⟨hx1, le_rfl⟩, rfl⟩
  have hdg : ∀ w ∈ Ω, HasDerivAt (fun w => pw w * psum b ((sinh (w / 2) ^ 2 - z) / z)) (pw w * (3 / 4 * (cosh (w / 2) / sinh (w / 2)) *
      psum b ((sinh (w / 2) ^ 2 - z) / z) + psum (dco b) ((sinh (w / 2) ^ 2 - z) / z) / z * (sinh (w / 2) * cosh (w / 2)))) w := fun w hw =>
    ((hpw (hth hw).2.1).fun_mul (HasDerivAt.comp (h₂ := psum b) w (hc.hasDerivAt (hth hw).2.2) (((hs2 w).sub_const _).div_const _))).congr_deriv (by
      simp only [Function.comp]; ring)
  have e0 : (sinh ((xz z : ℂ) / 2) ^ 2 - z) / z = 0 := by rw [sinh_xz_sq hz.le, sub_self, zero_div]
  have b0 : b 0 = p.1 := rfl
  have b1 : dco b 0 = p.2 := by simp [dco, hb, tq, tc, ts]
  have key : Set.EqOn f (fun w => pw w * psum b ((sinh (w / 2) ^ 2 - z) / z)) Ω := by
    refine Sol.eqOn (hf.mono fun w hw => (hth hw).1) (sol_tq hz p Metric.isOpen_thickening (fun w hw => (hth hw).2.1) fun w hw => (hth hw).2.2)
      Metric.isOpen_thickening hconv.isPreconnected ((cf_P0 E ρ).mono fun w hw => (hth hw).1) m0 ?_ ?_
    · rw [h.1, e0, psum_zero, b0]
    · rw [(hdg _ m0).deriv, h.2, e0, psum_zero, psum_zero, b0, b1]
  have e2 : (sinh ((xz (5 / 4 * z) : ℂ) / 2) ^ 2 - z) / z = 1 / 4 := by
    rw [sinh_xz_sq (by positivity)]; push_cast; field_simp; ring
  constructor
  · rw [key m1]; simp only [e2]; rfl
  · rw [deriv_eqOn Metric.isOpen_thickening key m1, (hdg _ m1).deriv, e2, nxt, ← hb]
    push_cast
    field_simp

/-- the data at `z = 1/2` -/
noncomputable def iU (a D H : ℂ) : ℂ × ℂ := (psum (uc a D H) (1 / 2), 1 / 2 * psum (dco (uc a D H)) (1 / 2))
noncomputable def iV (a D H : ℂ) : ℂ × ℂ :=
  (-2 + psum (vc a D H) (1 / 2), 2 + 1 / 2 * psum (dco (vc a D H)) (1 / 2) - a * psum (uc a D H) (1 / 2))

/-- the data at `z = (5/4)^n / 2` -/
noncomputable def zn (n : ℕ) : ℝ := (5 / 4) ^ n / 2
theorem zn_pos (n : ℕ) : 0 < zn n := by unfold zn; positivity
noncomputable def ch (a D H : ℂ) (p : ℂ × ℂ) : ℕ → ℂ × ℂ
  | 0 => p
  | n + 1 => nxt a D H (zn n) (ch a D H p n)

theorem dat_ch {E ρ : ℂ} {f : ℂ → ℂ} (hf : Sol P0 (cf E ρ) f) {p : ℂ × ℂ} (h : Dat f (1 / 2) p) (n : ℕ) :
    Dat f (zn n) (ch (pA E ρ) (pD ρ) (pH ρ) p n) := by
  induction n with
  | zero => simpa [zn, ch] using h
  | succ n ih =>
    have := dat_step hf (zn_pos n) ih
    rwa [show 5 / 4 * zn n = zn (n + 1) by unfold zn; ring] at this

theorem xz_half : xz (1 / 2) < 7 / 5 := by
  have h : √(1 / 2 : ℝ) < Real.sinh (7 / 10) := by
    refine Real.sqrt_lt_sqrt (by norm_num) ?_ |>.trans_eq (Real.sqrt_sq (Real.sinh_nonneg_iff.2 (by norm_num)))
    have h1 : 7 / 10 < Real.sinh (7 / 10) := Real.self_lt_sinh_iff.2 (by norm_num)
    have h2 := Real.quadratic_le_exp_of_nonneg (x := 7 / 10) (by norm_num)
    have h3 := Real.exp_bound' (x := 7 / 10) (by norm_num) (by norm_num) (n := 5) (by norm_num)
    have h4 := Real.sum_le_exp_of_nonneg (x := (7 / 10 : ℝ)) (by norm_num) 5
    norm_num [Finset.sum_range_succ, Nat.factorial] at h3 h4
    have h5 : Real.exp (-(7 / 10)) ≤ 1 / 2.01 := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (by norm_num) (le_trans (by norm_num) h4)
    have h6 : 0.74 ≤ Real.sinh (7 / 10) := by rw [Real.sinh_eq]; norm_num at h4 h5 ⊢; linarith
    nlinarith
  have := Real.arsinh_lt_arsinh.2 h
  rw [Real.arsinh_sinh] at this
  rw [xz]; linarith

theorem half_mem : ((xz (1 / 2) : ℝ) : ℂ) ∈ Bx (7 / 5) 0 (1 / 10) :=
  ⟨by simpa using xz_pos (by norm_num : (0 : ℝ) < 1 / 2), by simpa using xz_half, by simp, by simp⟩

theorem lg_half : lg (xz (1 / 2)) = 0 := by
  rw [lg, sinh_xz, ← ofReal_log (Real.sqrt_nonneg _), Real.log_sqrt (by norm_num), one_div, Real.log_inv]
  push_cast; ring

/-- The data of `U` and `V` at `z = 1/2`. -/
theorem dat_init {E ρ : ℂ} (ha : ‖pA E ρ‖ ≤ 1) (hD : ‖pD ρ‖ ≤ 1) (hH : ‖pH ρ‖ ≤ 1) {U V : ℂ → ℂ}
    (eU : Set.EqOn U (fun w => pw w * fU (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10)))
    (eV : Set.EqOn V (fun w => pw w * fV (pA E ρ) (pD ρ) (pH ρ) w) (Bx (7 / 5) 0 (1 / 10))) :
    Dat U (1 / 2) (iU (pA E ρ) (pD ρ) (pH ρ)) ∧ Dat V (1 / 2) (iV (pA E ρ) (pD ρ) (pH ρ)) := by
  have cu := conv_uc ha hD hH
  have cv := conv_vc ha hD hH
  have hm := half_mem
  have hGm := (real_G (xz_pos (by norm_num : (0 : ℝ) < 1 / 2)))
  have hsq : sinh ((xz (1 / 2) : ℂ) / 2) ^ 2 = 1 / 2 := by rw [sinh_xz_sq (by norm_num)]; push_cast; rfl
  have hR : ‖sinh ((xz (1 / 2) : ℂ) / 2) ^ 2‖ < 5 / 6 := by rw [hsq]; norm_num
  have h0 := sinh_ne hGm
  have hp := hpw hGm
  have hc3 : ∀ c : ℂ, c / sinh ((xz (1 / 2) : ℂ) / 2) ^ 3 = 4 * (sinh ((xz (1 / 2) : ℂ) / 2) * c) := fun c => by
    rw [div_eq_iff (pow_ne_zero 3 h0)]
    linear_combination (-4 * c * (sinh ((xz (1 / 2) : ℂ) / 2) ^ 2 + 1 / 2)) * hsq
  have hc1 : cosh ((xz (1 / 2) : ℂ) / 2) / sinh ((xz (1 / 2) : ℂ) / 2) = 2 * (sinh ((xz (1 / 2) : ℂ) / 2) * cosh ((xz (1 / 2) : ℂ) / 2)) := by
    rw [div_eq_iff h0]; linear_combination (-2 * cosh ((xz (1 / 2) : ℂ) / 2)) * hsq
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [eU hm]; simp only [fU, hsq, iU]
  · rw [deriv_eqOn (isOpen_Bx _ _ _) eU hm, (hp.fun_mul (hfU cu hR)).deriv]
    simp only [fU, fU1, hsq, iU]; push_cast; ring
  · rw [eV hm]; simp only [fV, hsq, iV, lg_half]; ring
  · rw [deriv_eqOn (isOpen_Bx _ _ _) eV hm, (hp.fun_mul (hfV cu cv hGm hR)).deriv]
    simp only [fV, fV1, fU, hsq, iV, lg_half, hc3]
    push_cast
    linear_combination (-pw (xz (1 / 2)) * pA E ρ * psum (uc (pA E ρ) (pD ρ) (pH ρ)) (1 / 2)) * hc1

end LevelCrossing.Loc
