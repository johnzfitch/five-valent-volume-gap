/-
Theorem 8.1, part 11: `J h - β κ G₀` solves the adjoint equation with a source `O(e^{-(d + 3/4) y})`.
-/
import WaveTransform.RemainOrth

namespace WaveTransform.RSrc

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.Ser ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Wall ZeroWaves.OvC RKer RLim RProf RPot RCut
open scoped ContDiff

variable {E : End}

theorem prof_tst {h : X} {η : ℝ → ℝ} {c e Y : ℝ} (P : Prof h η c e) (hY : Y ∈ E.rad) : Tst E (fun y => η (y - Y)) (Y + c) (Y + e) :=
  ⟨P.smooth.comp (by fun_prop), by linarith [P.lt], rad_up hY (by linarith [P.pos]), fun y hy => P.zero _ fun h => hy ⟨by linarith [h.1], by linarith [h.2]⟩⟩

/-- The lift of a smooth profile and its image under the adjoint. -/
theorem lift_src (hI : E.Integral) {h : X} {η : ℝ → ℝ} {c e Y : ℝ} (P : Prof h η c e) (hY : Y ∈ E.rad) :
    ∃ L k : Cyl E.rad, L =ᵐ[volume.restrict (cyl E.rad)] (fun p => η (p.1 - Y) / √Real.pi) ∧ k =ᵐ[volume.restrict (cyl E.rad)] (fun p => E.pot p * (η (p.1 - Y) / √Real.pi)) ∧
      ∀ x ∈ E.graph, inner ℝ x.2 L = inner ℝ x.1 k := by
  have ht := prof_tst (E := E) P hY
  have h1 : ContinuousOn (fun p : ℝ × ℝ => η (p.1 - Y) / √Real.pi) (E.rad ×ˢ Icc 0 Real.pi) := by have := P.smooth.continuous; fun_prop
  have hz : ∀ p ∈ cyl E.rad, p.1 ∉ Icc (Y + c) (Y + e) → η (p.1 - Y) / √Real.pi = 0 := fun p _ hp => by
    rw [ht.zero _ fun h => hp (Ioo_subset_Icc_self h), zero_div]
  have m1 := memLp_box ht.mem h1 hz
  have m2 := memLp_box (E := E) (c := Y + c) (d := Y + e) ht.mem (f := fun p => E.pot p * (η (p.1 - Y) / √Real.pi)) ((pot_cont E).mul h1) (fun p hp hp' => by rw [hz p hp hp', mul_zero])
  refine ⟨m1.toLp _, m2.toLp _, m1.coeFn_toLp, m2.coeFn_toLp, ?_⟩
  have key := Test.adj_cos (R := 0) ht (by simp [hI]) (u := √Real.pi • m1.toLp _) (v := √Real.pi • m2.toLp _) ?_ ?_
  · intro x hx
    have := key x hx
    rw [inner_smul_right, inner_smul_right] at this
    exact mul_left_cancel₀ (by positivity : √Real.pi ≠ 0) this
  · filter_upwards [Lp.coeFn_smul (√Real.pi) (m1.toLp _), m1.coeFn_toLp] with p a1 a2
    rw [a1, Pi.smul_apply, a2, smul_eq_mul]
    have : √Real.pi ≠ 0 := by positivity
    simp; field_simp
  · filter_upwards [Lp.coeFn_smul (√Real.pi) (m2.toLp _), m2.coeFn_toLp] with p a1 a2
    rw [a1, Pi.smul_apply, a2, smul_eq_mul]
    have : √Real.pi ≠ 0 := by positivity
    simp; field_simp

/-- The factor of `κ G₀`, without `e^{-dY}`. -/
noncomputable def bet (A s : ℝ) (d : ℕ) : ℝ := A * s / (2 * d * (cst * √Real.pi))

theorem bet_sq {A s : ℝ} (hs : s ^ 2 = 1) (d : ℕ) : bet A s d ^ 2 = A ^ 2 / (8 * d ^ 2) := by
  have h1 : (cst * √Real.pi) ^ 2 = 2 := by
    rw [mul_pow, cst, Real.sq_sqrt (by positivity), Real.sq_sqrt Real.pi_pos.le]; field_simp
  rw [bet, div_pow, mul_pow, hs, mul_pow (2 * (d : ℝ)), h1, mul_pow]; ring

/-- The limit of the zero-energy wave. -/
def Asy (d : ℕ) (G : ℝ × ℝ → ℝ) (s : ℝ) : Prop := ∃ C₀, 0 ≤ C₀ ∧ ∀ p : ℝ × ℝ, 1 ≤ p.1 → |G p - s * cst * Real.cos (d * p.2)| ≤ C₀ * Real.exp (-(3 / 4 * p.1))

theorem source (hE : E.Adm) {d : ℕ} {A : ℝ} (L : Lead E d A) {θ : ℕ → ℝ → ℝ} (hP : ∀ R, E.Freq R → Good.Ph E R (θ R))
    (hU : IsWaveFamily E (fun R σ => (Fs (pa E) R (θ R) l0 σ, Gs (pa E) R (θ R) l0 σ)) θ) :
    ∃ s C : ℝ, s ^ 2 = 1 ∧ 0 ≤ C ∧ Asy d (Gs (pa E) (2 * d) (θ (2 * d)) l0 0) s ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y ≥ 1, ∃ J w ρ : Cyl E.rad,
      J =ᵐ[volume.restrict (cyl E.rad)] (fun p => η (p.1 - Y) / √Real.pi) ∧
      w =ᵐ[volume.restrict (cyl E.rad)] (fun p => kap d Y h p.1 * Gs (pa E) (2 * d) (θ (2 * d)) l0 0 p) ∧
      (∀ x ∈ E.graph, inner ℝ x.2 (J - (bet A s d * Real.exp (-(d * Y))) • w) = inner ℝ x.1 ρ) ∧
      ∀ᵐ p ∂volume.restrict (cyl E.rad), |ρ p| ≤ C * Real.exp (-((d + 3 / 4) * p.1)) * |η (p.1 - Y)| := by
  have hd : (0 : ℝ) < d := by exact_mod_cast L.pos
  obtain ⟨s, C, hs, hC, hG0, hG, -⟩ := RZero.facts L (hP _ L.freq) (hU.phase_analytic _ L.freq)
  obtain ⟨C', hC', hV⟩ := expand L
  have hR := L.freq
  have hint : E.Integral := (hR.2).1 ⟨d, by ring⟩
  have hsp : 0 < √Real.pi := by positivity
  have hcp : 0 < cst := by rw [cst]; positivity
  refine ⟨s, C' / √Real.pi + 2 * |bet A s d| * C, hs, by positivity, ⟨C, hC, hG0⟩, fun {h η c e} P Y hY => ?_⟩
  obtain ⟨J, k, J1, k1, hJ⟩ := lift_src hint P (rad_pos (E := E) (by linarith : 0 < Y))
  have hfac : Fac E (kap d Y h) (Y + c) (Y + e) := RCut.Prof.fac P hY
  have hcut : CutW.CutP E 0 (Fs (pa E) (2 * d) (θ (2 * d)) l0 0) (Gs (pa E) (2 * d) (θ (2 * d)) l0 0) := (hU.solution _ hR 0).cutoff
  obtain ⟨-, w, k', w1, k1', hw⟩ := cutP hcut hfac
  set b := bet A s d * Real.exp (-(d * Y)) with hb
  refine ⟨J, w, k - b • k', J1, w1, fun x hx => ?_, ?_⟩
  · rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hJ x hx, hw x hx]
  · filter_upwards [Lp.coeFn_sub k (b • k'), Lp.coeFn_smul b k', k1, k1'] with p a1 a2 a3 a4
    rw [a1, Pi.sub_apply, a2, Pi.smul_apply, a3, a4, smul_eq_mul, RCut.Prof.deriv_kap P]
    by_cases hp : p.1 ∈ Ioo (Y + c) (Y + e)
    · have hp1 : 1 ≤ p.1 := by linarith [hp.1, P.pos]
      have g1 := hG p hp1
      have g2 := hV p hp1
      set y := p.1
      set S := Real.sin (d * p.2)
      set T := dt (Gs (pa E) (2 * d) (θ (2 * d)) l0 0) p
      have eq : b * Real.exp (-(d * (y - Y))) = bet A s d * Real.exp (-(d * y)) := by rw [hb, mul_assoc, ← Real.exp_add]; congr 2; ring
      have cancel : bet A s d * (2 * (s * cst * d)) = A / √Real.pi := by
        rw [bet]
        have : A * s / (2 * d * (cst * √Real.pi)) * (2 * (s * cst * d)) = A * s ^ 2 / √Real.pi := by field_simp
        rw [this, hs, mul_one]
      have e1 : E.pot p * (η (y - Y) / √Real.pi) - b * (0 * (kap d Y h y * Fs (pa E) (2 * d) (θ (2 * d)) l0 0 p) + 2 * -qq d Y η y * T) =
          ((E.pot p - A * (Real.exp (-(d * y)) * S)) / √Real.pi + 2 * bet A s d * Real.exp (-(d * y)) * (T + s * cst * d * S)) * η (y - Y) := by
        have : b * (2 * -qq d Y η y * T) = -(2 * (b * Real.exp (-(d * (y - Y)))) * T * η (y - Y)) := by rw [qq]; ring
        rw [zero_mul, zero_add, this, eq]
        linear_combination (Real.exp (-(d * y)) * S * η (y - Y)) * (-cancel)
      rw [e1, abs_mul]
      refine mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans ?_) (abs_nonneg _)
      have x1 : Real.exp (-((d + 1) * y)) ≤ Real.exp (-((d + 3 / 4) * y)) := Real.exp_le_exp.2 (by nlinarith)
      have x2 : Real.exp (-(d * y)) * Real.exp (-(3 / 4 * y)) = Real.exp (-((d + 3 / 4) * y)) := by rw [← Real.exp_add]; congr 1; ring
      have t1 : |(E.pot p - A * (Real.exp (-(d * y)) * S)) / √Real.pi| ≤ C' / √Real.pi * Real.exp (-((d + 3 / 4) * y)) := by
        rw [abs_div, abs_of_pos hsp, div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right (g2.trans (mul_le_mul_of_nonneg_left x1 hC')) hsp.le
      have t2 : |2 * bet A s d * Real.exp (-(d * y)) * (T + s * cst * d * S)| ≤ 2 * |bet A s d| * C * Real.exp (-((d + 3 / 4) * y)) := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, Real.abs_exp, ← x2]
        have := mul_le_mul_of_nonneg_left g1 (by positivity : 0 ≤ 2 * |bet A s d| * Real.exp (-(d * y)))
        linarith
      linarith
    · have h0 : η (p.1 - Y) = 0 := (prof_tst (E := E) P (rad_pos (by linarith))).zero _ hp
      rw [P.qq_zero Y hp, h0]; simp

end WaveTransform.RSrc
