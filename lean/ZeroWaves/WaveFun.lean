/-
"Which Wave at Zero?" (`masses.tex`), Section 2: the standing waves. The pair `F = √(2/π) (K(y,-t) - K(y,t)) / 2`, `G = √(2/π) (K(y,t) + K(y,-t)) / 2` with
`K = Re x / σ` is smooth, solves the equation, is analytic in the energy, and is close to the free wave at `y = ∞`.
-/
import ZeroWaves.WaveGate
import ZeroWaves.WaveSmooth

namespace ZeroWaves.Fun

open Complex Set Filter Topology ZeroWaves.H ZeroWaves.Lift ZeroWaves.Fam ZeroWaves.Coeff ZeroWaves.Ser ZeroWaves.Series MeasureTheory
open scoped ContDiff

theorem ok_rad {E : End} {y : ℝ} (hy : y ∈ E.rad) : Ok (pa E) y := by
  obtain ⟨K, h1, h2⟩ := exists_Gd hy
  have hK := h1.pos
  obtain ⟨K', h3, h4⟩ := exists_between (show K < Real.exp y by rwa [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos y), mul_one] at h2)
  obtain ⟨M, hM, h5⟩ := pa_bound h1
  exact ⟨K', hK.trans h3, ⟨K, hK, h3, M, hM, h5⟩, by rwa [Real.exp_neg, inv_mul_lt_iff₀ (Real.exp_pos y), mul_one]⟩

theorem rad_open (E : End) : IsOpen E.rad := by cases E; exacts [isOpen_Ioi, isOpen_univ]

theorem rad_up {E : End} {y y' : ℝ} (hy : y ∈ E.rad) (h : y ≤ y') : y' ∈ E.rad := by
  cases E with
  | left m dn => exact lt_of_lt_of_le hy h
  | right lam => trivial

theorem rad_pos {E : End} {y : ℝ} (hy : 0 < y) : y ∈ E.rad := by cases E; exacts [hy, trivial]

/-- `√(2/π)`. -/
noncomputable def cst : ℝ := √(2 / Real.pi)

/-- The two components. -/
noncomputable def Fs (a : ℕ → ℂ) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (σ : ℝ) (p : ℝ × ℝ) : ℝ := cst * ((KK a R θ l p.1 (-p.2) σ - KK a R θ l p.1 p.2 σ) / 2)
noncomputable def Gs (a : ℕ → ℂ) (R : ℕ) (θ : ℝ → ℝ) (l : List (ℂ × ℕ × ℕ)) (σ : ℝ) (p : ℝ × ℝ) : ℝ := cst * ((KK a R θ l p.1 p.2 σ + KK a R θ l p.1 (-p.2) σ) / 2)

/-- The hypotheses on the phase. -/
structure Good (E : End) (R : ℕ) (θ : ℝ → ℝ) : Prop where
  pos : 0 < R
  hol : IsHol θ
  gate : Fam.Gate (pa E) R θ

/-! ### The free wave -/

theorem HH0 (R : ℕ) (θ : ℝ → ℝ) (y t s : ℝ) : HH 0 R (cx θ) l0 s y t = ((s * 1 : ℝ) : ℂ) * exp ((θ s + R / 2 * t + s / R * y : ℝ) * I) := by
  have h1 : ∀ z : ℂ, cc 0 z = fun j => if j = 0 then 1 else 0 := fun z => funext fun j => by
    cases j with
    | zero => simp [cc_zero]
    | succ j => simp [cc_succ]
  have h2 : ee 0 R (s : ℂ) = fun j => if j = 0 then (s : ℂ) else 0 := funext fun j => by
    cases j with
    | zero => simp [ee_zero]
    | succ j => rw [ee_succ]; simp
  have h3 : ∀ (c ξ : ℂ), PhaseRule.Connection.psum (fun j => if j = 0 then c else 0) ξ = c := fun c ξ => by
    unfold PhaseRule.Connection.psum
    rw [tsum_eq_single 0 fun n hn => by simp [hn]]; simp
  simp only [HH, l0, T1, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, lv, Prod.TT_eq, h1, h2, h3, Prod.ph, cx, ofReal_re, add_zero, one_mul, mul_one]
  rw [← mul_assoc, ← exp_add, mul_comm]
  congr 2
  push_cast; ring

theorem KK0 (R : ℕ) (θ : ℝ → ℝ) (hθ : DifferentiableAt ℝ θ 0) (y t s : ℝ) : KK 0 R θ l0 y t s = Real.cos (θ s + R / 2 * t + s / R * y) := by
  have h : ∀ s : ℝ, (HH 0 R (cx θ) l0 s y t).re = s * Real.cos (θ s + R / 2 * t + s / R * y) := fun s => by
    rw [HH0, re_ofReal_mul, exp_ofReal_mul_I_re, mul_one]
  by_cases hs : s = 0
  · subst hs
    rw [KK, Cauchy.Lo_zero]
    simp only [h]
    have h1 : DifferentiableAt ℝ (fun s : ℝ => Real.cos (θ s + R / 2 * t + s / R * y)) 0 := by fun_prop
    have h2 := (hasDerivAt_id (0 : ℝ)).mul h1.hasDerivAt
    simp only [id, one_mul, zero_mul, add_zero] at h2
    exact h2.deriv
  · rw [KK, Cauchy.Lo_of_ne _ hs (by have := h 0; rwa [zero_mul, ofReal_zero] at this), h]
    field_simp

theorem Fs0 (R : ℕ) (θ : ℝ → ℝ) (hθ : DifferentiableAt ℝ θ 0) (σ : ℝ) : Fs 0 R θ l0 σ = (freeWave R σ (θ σ)).1 := by
  funext p
  rw [Fs, KK0 R θ hθ, KK0 R θ hθ, freeWave, cst, show θ σ + R / 2 * -p.2 + σ / R * p.1 = (σ / R * p.1 + θ σ) - R / 2 * p.2 by ring,
    show θ σ + R / 2 * p.2 + σ / R * p.1 = (σ / R * p.1 + θ σ) + R / 2 * p.2 by ring]
  dsimp only
  generalize σ / R * p.1 + θ σ = A
  rw [Real.cos_sub, Real.cos_add]
  ring

theorem Gs0 (R : ℕ) (θ : ℝ → ℝ) (hθ : DifferentiableAt ℝ θ 0) (σ : ℝ) : Gs 0 R θ l0 σ = (freeWave R σ (θ σ)).2 := by
  funext p
  rw [Gs, KK0 R θ hθ, KK0 R θ hθ, freeWave, cst, show θ σ + R / 2 * -p.2 + σ / R * p.1 = (σ / R * p.1 + θ σ) - R / 2 * p.2 by ring,
    show θ σ + R / 2 * p.2 + σ / R * p.1 = (σ / R * p.1 + θ σ) + R / 2 * p.2 by ring]
  dsimp only
  generalize σ / R * p.1 + θ σ = A
  rw [Real.cos_sub, Real.cos_add]
  ring

/-! ### The derivatives -/

variable {E : End} {R : ℕ} {θ : ℝ → ℝ} (H : Good E R θ)
include H

theorem kt {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun t => KK (pa E) R θ l y t σ) (KK (pa E) R θ (Dt l) y t σ) t := by
  simpa only [iteratedDeriv_zero] using KK_t H.pos H.hol H.gate hl (ok_rad hy) t σ 0

theorem ky {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun y => KK (pa E) R θ l y t σ) (KK (pa E) R θ (Dy l) y t σ) y := by
  simpa only [iteratedDeriv_zero] using KK_y H.pos H.hol H.gate hl (ok_rad hy) t σ 0

theorem kt' {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun t => KK (pa E) R θ l y (-t) σ) (-KK (pa E) R θ (Dt l) y (-t) σ) t :=
  ((kt H hl hy (-t) σ).comp t (hasDerivAt_neg t)).congr_deriv (by ring)

theorem Fs_t {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun t => Fs (pa E) R θ l σ (y, t)) (-Gs (pa E) R θ (Dt l) σ (y, t)) t := by
  refine ((((kt' H hl hy t σ).sub (kt H hl hy t σ)).div_const 2).const_mul cst).congr_deriv ?_
  rw [Gs]; ring

theorem Gs_t {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun t => Gs (pa E) R θ l σ (y, t)) (-Fs (pa E) R θ (Dt l) σ (y, t)) t := by
  refine ((((kt H hl hy t σ).add (kt' H hl hy t σ)).div_const 2).const_mul cst).congr_deriv ?_
  rw [Fs]; ring

theorem Fs_y {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun y => Fs (pa E) R θ l σ (y, t)) (Fs (pa E) R θ (Dy l) σ (y, t)) y :=
  (((ky H hl hy (-t) σ).sub (ky H hl hy t σ)).div_const 2).const_mul cst

theorem Gs_y {l} (hl : Rch l) {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : HasDerivAt (fun y => Gs (pa E) R θ l σ (y, t)) (Gs (pa E) R θ (Dy l) σ (y, t)) y :=
  (((ky H hl hy t σ).add (ky H hl hy (-t) σ)).div_const 2).const_mul cst

/-- Bounds, uniform for the energies of a bounded interval. -/
theorem kb {l} (hl : Rch l) {y₁ : ℝ} (hy : y₁ ∈ E.rad) (S : ℝ) : ∃ C, 0 ≤ C ∧ ∀ y ≥ y₁, ∀ t, ∀ σ ∈ Icc (-S) S, |KK (pa E) R θ l y t σ| ≤ C * Real.exp (|y| / 4) := by
  obtain ⟨C, hC, h⟩ := Fam.bounds H.pos H.hol H.gate hl (ok_rad hy) 0 S
  exact ⟨C, hC, fun y hy t σ hσ => by simpa only [iteratedDeriv_zero] using (h y hy t σ hσ).1⟩

/-- **Smoothness.** -/
theorem K_smooth {l} (hl : Rch l) (σ : ℝ) : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => KK (pa E) R θ l p.1 p.2 σ) (E.rad ×ˢ univ) := by
  refine Smooth.smooth (ι := {l // Rch l}) (f := fun l y t => KK (pa E) R θ l y t σ) (dy := fun l => ⟨Dy l, .y l.2⟩) (dt := fun l => ⟨Dt l, .t l.2⟩) (rad_open E)
    (fun l y hy t => ky H l.2 hy t σ) (fun l y hy t => kt H l.2 hy t σ) (fun l y hy => ?_) ⟨l, hl⟩
  obtain ⟨ε, hε, h1⟩ := Metric.isOpen_iff.1 (rad_open E) y hy
  have h2 : y - ε / 2 ∈ E.rad := h1 (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
  obtain ⟨C, hC, h3⟩ := kb H l.2 h2 |σ|
  refine ⟨ε / 2, by positivity, C * Real.exp ((|y| + ε / 2) / 4), fun y' hy' t => ?_⟩
  rw [Metric.mem_ball, Real.dist_eq] at hy'
  have h4 := abs_lt.1 hy'
  refine (h3 y' (by linarith) t σ ⟨neg_abs_le σ, le_abs_self σ⟩).trans ?_
  have h5 : |y'| ≤ |y| + ε / 2 := by have := abs_sub_abs_le_abs_sub y' y; linarith
  gcongr

theorem Fs_smooth {l} (hl : Rch l) (σ : ℝ) : ContDiffOn ℝ ∞ (Fs (pa E) R θ l σ) (E.rad ×ˢ univ) := by
  have h := (K_smooth H hl σ).comp (g := fun p : ℝ × ℝ => KK (pa E) R θ l p.1 p.2 σ) (f := fun p : ℝ × ℝ => (p.1, -p.2)) (s := E.rad ×ˢ univ)
    (by fun_prop) (fun p hp => ⟨hp.1, trivial⟩)
  exact contDiffOn_const.mul ((h.sub (K_smooth H hl σ)).div_const 2)

theorem Gs_smooth {l} (hl : Rch l) (σ : ℝ) : ContDiffOn ℝ ∞ (Gs (pa E) R θ l σ) (E.rad ×ˢ univ) := by
  have h := (K_smooth H hl σ).comp (g := fun p : ℝ × ℝ => KK (pa E) R θ l p.1 p.2 σ) (f := fun p : ℝ × ℝ => (p.1, -p.2)) (s := E.rad ×ˢ univ)
    (by fun_prop) (fun p hp => ⟨hp.1, trivial⟩)
  exact contDiffOn_const.mul (((K_smooth H hl σ).add h).div_const 2)

/-! ### The equation -/

/-- The equation for `x` at real energies. -/
theorem HH_pde {y : ℝ} (hy : y ∈ E.rad) (t s : ℝ) :
    2 * HH (pa E) R (cx θ) (Dy (Dt l0)) s y t = -(((s + E.pot (y, t) : ℝ) : ℂ)) * HH (pa E) R (cx θ) l0 s y t := by
  have hs : (s : ℂ) ∈ St := ofReal_mem_St s
  have hs' : |(s : ℂ).im| ≤ 1 / 4 := by simp
  obtain ⟨S, h1, h2, h3⟩ := conv_lv H.pos (ok_rad hy) hs
  obtain ⟨K, hK, hK'⟩ := exists_Gd hy
  have ha := pa_conv hK
  have hS : Real.exp (-y) < min S K⁻¹ := lt_min h1 (by rwa [← one_div, lt_div_iff₀ hK.pos])
  have ha' := UL.conv_mono ha (min_le_right S _)
  have h20 := UL.conv_mono (h2 0) (min_le_left S K⁻¹)
  have h30 := UL.conv_mono (h3 0) (min_le_left S K⁻¹)
  have z0 : PhaseRule.Connection.Conv (0 : ℕ → ℂ) (min S K⁻¹) := fun r _ _ => ⟨0, fun n => by simp⟩
  have fz : ∀ z w, fn z 0 w = 0 := fun z w => by simp [fn, PhaseRule.Connection.psum]
  have o1 : fn (zm R s) (lv (zm R s) (ee (pa E) R s) 2) (Prod.pt y t) =
      (zm R s ^ 2 / 4 + PhaseRule.Connection.psum (pa E) (exp (-Prod.pt y t))) * fn (zm R s) (ee (pa E) R s) (Prod.pt y t) := by
    have e1 := fn_ode (g := 0) ha' h20 z0 (pa_zero E) (zm R s) (fun j => by
      cases j with
      | zero => simp [den]
      | succ j => simpa [lv] using ee_rec H.pos hs' j) («ω» := Prod.pt y t) (by rwa [Prod.norm_exp_pt])
    have e2 := (hasDerivAt_fn (conv_wt h20 (zm R s)) (zm R s) («ω» := Prod.pt y t) (by rwa [Prod.norm_exp_pt])).neg
    have := e2.unique e1
    rw [neg_neg, fz, add_zero] at this
    exact this
  have o2 : fn (zp R s) (lv (zp R s) (cc (pa E) (zp R s)) 2) (Prod.pc y t) =
      (zp R s ^ 2 / 4 + PhaseRule.Connection.psum (pa E) (exp (-Prod.pc y t))) * fn (zp R s) (cc (pa E) (zp R s)) (Prod.pc y t) := by
    have e1 := fn_ode (g := 0) ha' h30 z0 (pa_zero E) (zp R s) (fun j => by
      cases j with
      | zero => simp [den]
      | succ j =>
        have hd : den (zp R s) (j + 1) ≠ 0 := by
          refine mul_ne_zero (by exact_mod_cast j.succ_ne_zero) fun h => ?_
          have h5 := congrArg re h
          have h6 : (0 : ℝ) < R := by exact_mod_cast H.pos
          rw [show ((j + 1 : ℕ) : ℂ) + zp R s = ((j + 1 + R / 2 : ℝ) : ℂ) + ((-(s / R) : ℝ) : ℂ) * I by rw [zp]; push_cast; ring, add_re, ofReal_re, re_ofReal_mul, I_re] at h5
          simp at h5; have : (0 : ℝ) ≤ j := j.cast_nonneg
          linarith
        simpa [lv] using cc_rec hd) («ω» := Prod.pc y t) (by rwa [Prod.norm_exp_pc])
    have e2 := (hasDerivAt_fn (conv_wt h30 (zp R s)) (zp R s) («ω» := Prod.pc y t) (by rwa [Prod.norm_exp_pc])).neg
    have := e2.unique e1
    rw [neg_neg, fz, add_zero] at this
    exact this
  have hp : PhaseRule.Connection.psum (pa E) (exp (-Prod.pt y t)) - PhaseRule.Connection.psum (pa E) (exp (-Prod.pc y t)) = (E.pot (y, t) / 2 : ℝ) * I := by
    have hc : exp (-Prod.pc y t) = (starRingEnd ℂ) (exp (-Prod.pt y t)) := by
      rw [← exp_conj, Prod.pc, Prod.pt]; congr 1; simp; ring
    rw [hc, psum_conj (conj_pa E), sub_conj, pot_eq E hy t, Prod.pt]; push_cast; ring
  have hz : zm R s ^ 2 / 4 - zp R s ^ 2 / 4 = s / 2 * I := by
    have h6 : (R : ℂ) ≠ 0 := by exact_mod_cast H.pos.ne'
    rw [zm, zp]; field_simp; ring
  have e : HH (pa E) R (cx θ) (Dy (Dt l0)) s y t = I * (T1 (pa E) R (cx θ) 2 0 s y t - T1 (pa E) R (cx θ) 0 2 s y t) := by
    simp [HH, Dy, Dt, l0]; ring
  have e0 : HH (pa E) R (cx θ) l0 s y t = T1 (pa E) R (cx θ) 0 0 s y t := by simp [HH, l0]
  rw [e, e0]
  simp only [T1, Prod.TT, o1, o2]
  simp only [lv]
  push_cast at hp ⊢
  set P := fn (zm R s) (ee (pa E) R s) (Prod.pt y t)
  set Q := fn (zp R s) (cc (pa E) (zp R s)) (Prod.pc y t)
  linear_combination 2 * I * exp (I * cx θ s) * P * Q * (hz + hp) + (s + E.pot (y, t)) * exp (I * cx θ s) * P * Q * I_sq

theorem KK_pde {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : 2 * KK (pa E) R θ (Dy (Dt l0)) y t σ = -(σ + E.pot (y, t)) * KK (pa E) R θ l0 y t σ := by
  have h1 : ∀ s : ℝ, s ≠ 0 → 2 * KK (pa E) R θ (Dy (Dt l0)) y t s = -(s + E.pot (y, t)) * KK (pa E) R θ l0 y t s := fun s hs => by
    rw [KK, KK, Cauchy.Lo_of_ne (fun ζ => HH (pa E) R (cx θ) (Dy (Dt l0)) ζ y t) hs (gate_all H.pos H.gate (.y (.t .base)) y (ok_rad hy) t),
      Cauchy.Lo_of_ne (fun ζ => HH (pa E) R (cx θ) l0 ζ y t) hs (gate_all H.pos H.gate .base y (ok_rad hy) t)]
    have := congrArg re (HH_pde H hy t s)
    rw [← ofReal_neg, re_ofReal_mul, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, re_ofReal_mul] at this
    rw [mul_div_assoc', this]; ring
  have c1 : Continuous fun s => 2 * KK (pa E) R θ (Dy (Dt l0)) y t s := continuous_iff_continuousAt.2 fun s =>
    continuousAt_const.mul (KK_an H.pos H.hol H.gate (.y (.t .base)) (ok_rad hy) t s).continuousAt
  have c2 : Continuous fun s => -(s + E.pot (y, t)) * KK (pa E) R θ l0 y t s := continuous_iff_continuousAt.2 fun s =>
    (by fun_prop : ContinuousAt (fun s : ℝ => -(s + E.pot (y, t))) s).mul (KK_an H.pos H.hol H.gate .base (ok_rad hy) t s).continuousAt
  exact congrFun (Continuous.ext_on (dense_compl_singleton (0 : ℝ)) c1 c2 fun s hs => h1 s hs) σ

omit H in
theorem pot_odd {y : ℝ} (hy : y ∈ E.rad) (t : ℝ) : E.pot (y, -t) = -E.pot (y, t) := by
  have hc : exp (-((y : ℂ) + (-t : ℝ) * I)) = (starRingEnd ℂ) (exp (-((y : ℂ) + t * I))) := by rw [← exp_conj]; congr 1; simp
  rw [pot_eq E hy, pot_eq E hy, hc, psum_conj (conj_pa E), conj_im]; ring

/-- **The equation.** -/
theorem equation {y : ℝ} (hy : y ∈ E.rad) (t σ : ℝ) : PrescribedMean.endOp E.pot (Fs (pa E) R θ l0 σ) (y, t) = σ * Gs (pa E) R θ l0 σ (y, t) ∧
    PrescribedMean.endOp E.pot (Gs (pa E) R θ l0 σ) (y, t) = σ * Fs (pa E) R θ l0 σ (y, t) := by
  have hn := (rad_open E).mem_nhds hy
  have e1 : (fun s => deriv (fun t => Fs (pa E) R θ l0 σ (s, t)) t) =ᶠ[𝓝 y] fun s => -Gs (pa E) R θ (Dt l0) σ (s, t) := by
    filter_upwards [hn] with s hs using (Fs_t H .base hs t σ).deriv
  have e2 : (fun s => deriv (fun t => Gs (pa E) R θ l0 σ (s, t)) t) =ᶠ[𝓝 y] fun s => -Fs (pa E) R θ (Dt l0) σ (s, t) := by
    filter_upwards [hn] with s hs using (Gs_t H .base hs t σ).deriv
  have k1 := KK_pde H hy t σ
  have k2 := KK_pde H hy (-t) σ
  rw [pot_odd hy] at k2
  constructor
  · rw [PrescribedMean.endOp, e1.deriv_eq, show deriv (fun s => -Gs (pa E) R θ (Dt l0) σ (s, t)) y = _ from (Gs_y H (.t .base) hy t σ).neg.deriv]
    simp only [Fs, Gs]
    linear_combination -(cst / 2) * k1 - (cst / 2) * k2
  · rw [PrescribedMean.endOp, e2.deriv_eq, show deriv (fun s => -Fs (pa E) R θ (Dt l0) σ (s, t)) y = _ from (Fs_y H (.t .base) hy t σ).neg.deriv]
    simp only [Fs, Gs]
    linear_combination (cst / 2) * k1 - (cst / 2) * k2

end ZeroWaves.Fun
