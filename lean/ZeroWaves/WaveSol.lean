/-
"Which Wave at Zero?" (`masses.tex`), Section 2: for energies different from zero, `Re x / σ` is a real multiple of `Im (f ḡ)`, where `f`, `g` are the explicit
solutions for `-κ` and `κ`, normalised by the coefficients at the physical end.
-/
import ZeroWaves.WaveGood

namespace ZeroWaves.Sl

open Complex Set Filter Topology ZeroWaves.Coeff ZeroWaves.Series ZeroWaves.Ser ZeroWaves.Ident ZeroWaves.Phase PhaseRule.Connection
open scoped ComplexConjugate

/-- The explicit solutions on the physical region. -/
noncomputable def so : End → ℂ → ℂ → ℂ
  | .left m dn, z, w => fl m (dn / 2) dn z w
  | .right lam, z, w => ks (lam / 2) z (-w)

/-- The physical region. -/
def Dom (E : End) : Set ℂ := {w | w.re ∈ E.rad}

theorem dom_conv (E : End) : Convex ℝ (Dom E) := by
  cases E with
  | left m dn => exact convex_halfSpace_re_gt 0
  | right lam => simpa [Dom, End.rad] using convex_univ

theorem dom_open (E : End) : IsOpen (Dom E) := (Fun.rad_open E).preimage continuous_re

theorem so_diff (E : End) {z : ℂ} (hz : z.im ≠ 0) : DifferentiableOn ℂ (so E z) (Dom E) := by
  cases E with
  | left m dn => exact (fl_spec m (dn / 2) dn hz).1.1
  | right lam => exact fun w _ => ((hasDerivAt_ks (lam / 2) z (-w)).differentiableAt.comp (f := fun w : ℂ => -w) w (by fun_prop)).differentiableWithinAt

theorem small_open : IsOpen {w : ℂ | ‖exp (-w)‖ < 1 / 100} := isOpen_lt (by fun_prop) continuous_const

theorem so_eq (E : End) {z : ℂ} (hz : z.im ≠ 0) {w : ℂ} (hw : ‖exp (-w)‖ < 1 / 100) : so E z w = fn z (cc (pa E) z) w := by
  rw [(Ident.ident E hz).2.1 w (hw.trans (by norm_num))]
  cases E with
  | left m dn =>
    refine (fl_spec m (dn / 2) dn hz).2 (show (2 : ℝ) < w.re from ?_)
    rw [norm_exp, neg_re] at hw
    have h1 : Real.exp (-2) > 1 / 100 := by
      have h2 : Real.exp 2 < 100 := by
        have := Real.exp_one_lt_d9
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith [Real.exp_pos 1]
      rw [Real.exp_neg, gt_iff_lt, one_div]; exact inv_strictAnti₀ (Real.exp_pos 2) h2
    linarith [Real.exp_lt_exp.1 (hw.trans h1)]
  | right lam => rfl

theorem mem_small : (5 : ℂ) ∈ {w : ℂ | ‖exp (-w)‖ < 1 / 100} := by
  show ‖exp (-5)‖ < 1 / 100
  have h : (-5 : ℂ) = ((-5 : ℝ) : ℂ) := by norm_num
  rw [h, norm_exp_ofReal, Real.exp_neg, one_div]
  refine inv_strictAnti₀ (by norm_num) ?_
  have := Real.exp_one_gt_d9
  calc (100 : ℝ) < 2.7 ^ 5 := by norm_num
    _ ≤ Real.exp 1 ^ 5 := by gcongr; linarith
    _ = Real.exp 5 := by rw [← Real.exp_nat_mul]; norm_num

/-- A series that agrees with the solution up to a factor agrees with it on the whole region. -/
theorem extend (E : End) {z : ℂ} (hz : z.im ≠ 0) {e : ℕ → ℂ} {s : ℂ} (he : ∀ y ∈ E.rad, ∃ S, Real.exp (-y) < S ∧ Conv e S) (h : ∀ j, e j = s * cc (pa E) z j) :
    EqOn (fn z e) (fun w => s * so E z w) (Dom E) := by
  have h1 : DifferentiableOn ℂ (fn z e) (Dom E) := fun w hw => by
    obtain ⟨S, h2, h3⟩ := he w.re hw
    exact (hasDerivAt_fn h3 z (by rwa [norm_exp, neg_re])).differentiableAt.differentiableWithinAt
  have h5 : (5 : ℂ) ∈ Dom E := Fun.rad_pos (by norm_num)
  refine (h1.analyticOnNhd (dom_open E)).eqOn_of_preconnected_of_eventuallyEq (((so_diff E hz).const_mul s).analyticOnNhd (dom_open E)) (dom_conv E).isPreconnected h5 ?_
  filter_upwards [small_open.mem_nhds mem_small] with w hw
  have : e = fun j => s * cc (pa E) z j := funext h
  rw [so_eq E hz hw, this, fn, fn, psum, psum]
  simp only [mul_assoc, tsum_mul_left]; ring

theorem kap_eq (R : ℕ) (σ : ℝ) : zm R σ = -kap R σ ∧ zp R σ = conj (kap R σ) := by
  constructor
  · rw [zm, kap]
  · rw [conj_kap, kap_neg, zp]

theorem conj_fn {a : ℕ → ℂ} (ha : ∀ j, conj (a j) = a j) (z w : ℂ) : fn (conj z) (cc a (conj z)) (conj w) = conj (fn z (cc a z) w) := by
  have hcc : ∀ j, cc a (conj z) j = conj (cc a z j) := fun j => by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      cases j with
      | zero => rw [cc_zero, cc_zero, map_one]
      | succ j =>
        rw [cc_succ, cc_succ, map_div₀, map_sum, den, den, map_mul, map_add, conj_natCast]
        congr 1
        exact Finset.sum_congr rfl fun i hi => by rw [map_mul, ha, ih i (Finset.mem_range.1 hi)]
  rw [fn, fn, map_mul, ← exp_conj, psum, psum, conj_tsum]
  congr 1
  · congr 1; rw [map_mul, map_neg, map_div₀, conj_ofNat]
  · exact tsum_congr fun n => by rw [hcc, map_mul, map_pow, ← exp_conj, map_neg]

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

/-- `Re x / σ` with the explicit solutions. -/
theorem KK_so (P : Good.Ph E R θ) {σ : ℝ} (hσ : σ ≠ 0) {y : ℝ} (hy : y ∈ E.rad) (t : ℝ) :
    Fam.KK (pa E) R θ Fam.l0 y t σ = (exp (θ σ * I) * (so E (-kap R σ) (Prod.pt y t) * conj (so E (kap R σ) (Prod.pt y t)))).re := by
  have Q := P.good
  have hk := im_kap Q.pos hσ
  have hw : Prod.pt y t ∈ Dom E := by show (Prod.pt y t).re ∈ E.rad; simpa [Prod.pt] using hy
  have hw' : conj (Prod.pt y t) ∈ Dom E := by show (conj (Prod.pt y t)).re ∈ E.rad; simpa [Prod.pt] using hy
  have hσ' : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ
  have e1 : fn (zm R σ) (ee (pa E) R σ) (Prod.pt y t) = σ * so E (-kap R σ) (Prod.pt y t) := by
    rw [(kap_eq R σ).1]
    refine extend E (by rw [neg_im]; exact neg_ne_zero.2 hk) (fun y hy => ?_) (fun j => ?_) hw
    · obtain ⟨S, h1, h2, -⟩ := H.conv_lv Q.pos (Fun.ok_rad hy) (ofReal_mem_St σ)
      exact ⟨S, h1, h2 0⟩
    · rw [← (kap_eq R σ).1]; exact ee_eq j (Or.inl hσ')
  have e2 : fn (zp R σ) (cc (pa E) (zp R σ)) (Prod.pc y t) = conj (so E (kap R σ) (Prod.pt y t)) := by
    have hc : Prod.pc y t = conj (Prod.pt y t) := by simp [Prod.pc, Prod.pt]; ring
    rw [(kap_eq R σ).2, hc, conj_fn (conj_pa E)]
    congr 1
    have := extend E hk (e := cc (pa E) (kap R σ)) (s := 1) (fun y hy => ?_) (fun j => (one_mul _).symm) hw
    · simpa using this
    · obtain ⟨S, h1, -, h2⟩ := H.conv_lv Q.pos (Fun.ok_rad hy) (ofReal_mem_St (-σ))
      have h3 := h2 0
      simp only [H.lv] at h3
      rw [(kap_eq R (-σ)).2, conj_kap, ofReal_neg, neg_neg] at h3
      exact ⟨S, h1, h3⟩
  have g := Q.gate y (Fun.ok_rad hy) t
  rw [Fam.KK, Cauchy.Lo_of_ne (fun ζ => H.HH (pa E) R (Fam.cx θ) Fam.l0 ζ y t) hσ g]
  have x1 : H.HH (pa E) R (Fam.cx θ) Fam.l0 σ y t = ((σ : ℝ) : ℂ) * (exp (θ σ * I) * (so E (-kap R σ) (Prod.pt y t) * conj (so E (kap R σ) (Prod.pt y t)))) := by
    have : H.HH (pa E) R (Fam.cx θ) Fam.l0 σ y t = exp (θ σ * I) * Prod.TT R σ (ee (pa E) R σ) (cc (pa E) (zp R σ)) y t := by
      simp [H.HH, Fam.l0, H.T1, H.lv, Fam.cx, mul_comm]
    rw [this, Prod.TT, e1, e2]; ring
  rw [x1, re_ofReal_mul, mul_div_cancel_left₀ _ hσ]

/-- The phase makes the coefficient purely imaginary. -/
theorem phase_im (P : Good.Ph E R θ) {σ : ℝ} (hσ : σ ≠ 0) : (exp (θ σ * I) * (E.amp (-kap R σ) * conj (E.amp (kap R σ)))).re = 0 := by
  have hk := im_kap P.good.pos hσ
  have a1 := (amp_an E hk).2
  have a2 := (amp_an E (show (-kap R σ).im ≠ 0 by rw [neg_im]; exact neg_ne_zero.2 hk)).2
  set A := E.amp (kap R σ) with hA
  set B := E.amp (-kap R σ) with hB
  have a1' : conj A ≠ 0 := (map_ne_zero _).2 a1
  have a2' : conj B ≠ 0 := (map_ne_zero _).2 a2
  set C := exp (θ σ * I) * (B * conj A) with hC
  have h1 : C ^ 2 = -((normSq A * normSq B : ℝ) : ℂ) := by
    have e1 : exp (θ σ * I) ^ 2 = -(A / B / conj (A / B)) := by
      rw [show -(A / B / conj (A / B)) = E.phaseFactor R σ from rfl, ← P.phase σ hσ, ← exp_nat_mul]; congr 1; push_cast; ring
    rw [hC, mul_pow, e1, map_div₀, ofReal_mul, ← mul_conj, ← mul_conj]
    field_simp
  have h2 : 0 < normSq A * normSq B := mul_pos (normSq_pos.2 a1) (normSq_pos.2 a2)
  have r1 := congrArg re h1
  have r2 := congrArg im h1
  rw [← ofReal_neg, ofReal_re, pow_two, mul_re] at r1
  rw [← ofReal_neg, ofReal_im, pow_two, mul_im] at r2
  have h3 : C.re * C.im = 0 := by linarith
  rcases mul_eq_zero.1 h3 with h | h
  · exact h
  · rw [h] at r1; nlinarith [mul_self_nonneg C.re]

/-- **`K` is a multiple of `Im (f ḡ)`.** -/
theorem KK_im (P : Good.Ph E R θ) {σ : ℝ} (hσ : σ ≠ 0) : ∃ l : ℝ, ∀ y ∈ E.rad, ∀ t, Fam.KK (pa E) R θ Fam.l0 y t σ =
    l * (so E (-kap R σ) (Prod.pt y t) / E.amp (-kap R σ) * conj (so E (kap R σ) (Prod.pt y t) / E.amp (kap R σ))).im := by
  have hk := im_kap P.good.pos hσ
  have a1 := (amp_an E hk).2
  have a2 := (amp_an E (show (-kap R σ).im ≠ 0 by rw [neg_im]; exact neg_ne_zero.2 hk)).2
  have a1' : conj (E.amp (kap R σ)) ≠ 0 := (map_ne_zero _).2 a1
  set C := exp (θ σ * I) * (E.amp (-kap R σ) * conj (E.amp (kap R σ))) with hC
  have h0 : C.re = 0 := phase_im P hσ
  refine ⟨-C.im, fun y hy t => ?_⟩
  rw [KK_so P hσ hy t]
  set D := so E (-kap R σ) (Prod.pt y t) / E.amp (-kap R σ) * conj (so E (kap R σ) (Prod.pt y t) / E.amp (kap R σ)) with hD
  have : exp (θ σ * I) * (so E (-kap R σ) (Prod.pt y t) * conj (so E (kap R σ) (Prod.pt y t))) = C * D := by
    rw [hC, hD, map_div₀]; field_simp
  rw [this, mul_re, h0]; ring

end ZeroWaves.Sl
