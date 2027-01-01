/-
Theorem 8.1, part 9: vectors with a radial majorant; the waves with a smooth radial factor that is constant near the edge and zero far away.
-/
import WaveTransform.RemainZero
import WaveTransform.RemainProf

namespace WaveTransform.RCut

open Set Filter Topology MeasureTheory PrescribedMean ZeroWaves ZeroWaves.Wall ZeroWaves.OvC RKer RLim RProf RPot
open scoped ContDiff

variable {E : End}

theorem radial {I : Set ℝ} {v : Cyl I} {f : ℝ → ℝ} (hf : Integrable fun y => f y ^ 2) (h : ∀ᵐ p ∂volume.restrict (cyl I), |v p| ≤ f p.1) : ‖v‖ ^ 2 ≤ Real.pi * ∫ y, f y ^ 2 := by
  have h1 : ‖v‖ ^ 2 = ∫ p in cyl I, v p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
  have i1 : Integrable (fun p : ℝ × ℝ => f p.1 ^ 2 * 1) (volume.restrict (cyl I)) := by
    rw [Defect.cyl_prod]
    exact (hf.mono_measure Measure.restrict_le_self).mul_prod (integrable_const 1)
  have h2 : ∫ p in cyl I, f p.1 ^ 2 * 1 = (∫ y in I, f y ^ 2) * Real.pi := by
    rw [Defect.cyl_prod, integral_prod_mul (fun y => f y ^ 2) fun _ => (1 : ℝ)]; simp [Real.pi_pos.le]
  rw [h1]
  have i0 : Integrable (fun p => v p ^ 2) (volume.restrict (cyl I)) := (Lp.memLp v).integrable_sq
  refine (integral_mono_ae i0 i1 ?_).trans ?_
  · filter_upwards [h] with p hp
    rw [mul_one, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
  · rw [h2, mul_comm]
    exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hf (ae_of_all _ fun y => sq_nonneg _)) Real.pi_pos.le

/-- A smooth radial factor. -/
structure Fac (E : End) (κ : ℝ → ℝ) (a b : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ κ
  mem : a ∈ E.rad
  near : ∀ y ≤ a, κ y = κ a
  far : ∀ y, b ≤ y → κ y = 0

theorem cutP {σ : ℝ} {F G : ℝ × ℝ → ℝ} (h : CutW.CutP E σ F G) {κ : ℝ → ℝ} {a b : ℝ} (hκ : Fac E κ a b) :
    (∃ q ∈ E.graph, q.1 =ᵐ[volume.restrict (cyl E.rad)] (fun p => κ p.1 * F p) ∧ q.2 =ᵐ[volume.restrict (cyl E.rad)] fun p => σ * (κ p.1 * G p) + 2 * deriv κ p.1 * dt F p) ∧
    ∃ u k : Cyl E.rad, u =ᵐ[volume.restrict (cyl E.rad)] (fun p => κ p.1 * G p) ∧
      k =ᵐ[volume.restrict (cyl E.rad)] (fun p => σ * (κ p.1 * F p) + 2 * deriv κ p.1 * dt G p) ∧ ∀ x ∈ E.graph, inner ℝ x.2 u = inner ℝ x.1 k := by
  obtain ⟨χ, hχ⟩ := exists_one a
  obtain ⟨⟨q, hq, q1, q2⟩, u, k, u1, k1, hu⟩ := h (fun y => κ y + (1 - κ a) * χ y) (hκ.smooth.add (contDiff_const.mul hχ.smooth))
    ⟨a, hκ.mem, max b (a + 1), fun y => ⟨fun hy => by rw [hκ.near y hy, hχ.one y hy]; ring, fun hy => by rw [hκ.far y ((le_max_left _ _).trans hy), hχ.zero y ((le_max_right _ _).trans hy)]; ring⟩⟩
  obtain ⟨⟨q', hq', q1', q2'⟩, u', k', u1', k1', hu'⟩ := h χ hχ.smooth ⟨a, hκ.mem, a + 1, fun y => ⟨hχ.one y, hχ.zero y⟩⟩
  have hd : ∀ y, deriv (fun y => κ y + (1 - κ a) * χ y) y = deriv κ y + (1 - κ a) * deriv χ y := fun y => by
    have h1 := (hκ.smooth.differentiable (by simp) y).hasDerivAt
    have h2 := (hχ.smooth.differentiable (by simp) y).hasDerivAt
    exact (h1.add (h2.const_mul _)).deriv
  have key : ∀ v v' : Cyl E.rad, ⇑(v - (1 - κ a) • v') =ᵐ[volume.restrict (cyl E.rad)] fun p => v p - (1 - κ a) * v' p := fun v v' => by
    filter_upwards [Lp.coeFn_sub v ((1 - κ a) • v'), Lp.coeFn_smul (1 - κ a) v'] with p h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, smul_eq_mul]
  refine ⟨⟨q - (1 - κ a) • q', E.graph.sub_mem hq (E.graph.smul_mem _ hq'), ?_, ?_⟩, u - (1 - κ a) • u', k - (1 - κ a) • k', ?_, ?_, fun x hx => ?_⟩
  · filter_upwards [key q.1 q'.1, q1, q1'] with p a1 a2 a3
    change (q.1 - (1 - κ a) • q'.1 : Cyl E.rad) p = _
    rw [a1, a2, a3]; ring
  · filter_upwards [key q.2 q'.2, q2, q2'] with p a1 a2 a3
    change (q.2 - (1 - κ a) • q'.2 : Cyl E.rad) p = _
    rw [a1, a2, a3, hd]; ring
  · filter_upwards [key u u', u1, u1'] with p a1 a2 a3
    rw [a1, a2, a3]; ring
  · filter_upwards [key k k', k1, k1'] with p a1 a2 a3
    rw [a1, a2, a3, hd]; ring
  · rw [inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right, hu x hx, hu' x hx]

theorem Prof.fac {h : X} {η : ℝ → ℝ} {c e d Y : ℝ} (P : Prof h η c e) (hY : 1 ≤ Y) : Fac E (kap d Y h) (Y + c) (Y + e) :=
  ⟨P.kap_smooth Y, Fun.rad_pos (by linarith [P.pos]), fun _ hy => P.kap_near Y hy, fun _ hy => P.kap_far Y hy⟩

theorem Prof.deriv_kap {h : X} {η : ℝ → ℝ} {c e d : ℝ} (P : Prof h η c e) (Y y : ℝ) : deriv (kap d Y h) y = -qq d Y η y := (P.kap_deriv Y y).deriv

theorem moment {d : ℝ} (hd : 0 < d) : ∃ C, 0 ≤ C ∧ ∀ {h : X} {η : ℝ → ℝ} {c e : ℝ}, Prof h η c e → ∀ Y ≥ 1, ∫ y, |qq d Y η y| * |y| ≤ C * Y * ‖h‖ := by
  have h1 := exp_memLp hd
  have h2 := lin_memLp hd
  refine ⟨‖h2.toLp _‖ + ‖h1.toLp _‖, by positivity, fun {h η c e} P Y hY => ?_⟩
  have e1 : ∫ y, |qq d Y η y| * |y| = ∫ x, |Real.exp (-(d * x)) * η x| * |x + Y| := by
    rw [← integral_sub_right_eq_self (fun x => |Real.exp (-(d * x)) * η x| * |x + Y|) Y]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    simp only [qq, sub_add_cancel]
  have e2 : ∫ x, |Real.exp (-(d * x)) * η x| * |x + Y| = ∫ x, |Real.exp (-(d * x)) * η x| * |x + Y| ∂mu := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [P.zero x fun h => hx (P.pos.trans h.1)]; simp
  have e3 : ∫ x, |Real.exp (-(d * x)) * η x| * |x + Y| ∂mu = (∫ x, (|x| * Real.exp (-(d * x))) * ‖h x‖ ∂mu) + Y * ∫ x, Real.exp (-(d * x)) * ‖h x‖ ∂mu := by
    have i1 : Integrable (fun x => |x| * Real.exp (-(d * x)) * ‖h x‖) mu := h2.integrable_mul (Lp.memLp h).norm
    have i2 : Integrable (fun x => Real.exp (-(d * x)) * ‖h x‖) mu := h1.integrable_mul (Lp.memLp h).norm
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul Y)]
    refine integral_congr_ae ?_
    filter_upwards [P.ae, ae_restrict_mem measurableSet_Ioi] with x hx h0
    have h0 : 0 < x := h0
    rw [hx, abs_mul, Real.abs_exp, abs_of_pos (by linarith : 0 < x + Y), abs_of_pos h0, Real.norm_eq_abs]; ring
  have hn : ‖(Lp.memLp h).norm.toLp _‖ = ‖h‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), Lp.norm_def]
  have c1 := (le_abs_self _).trans (cs h2 (Lp.memLp h).norm)
  have c2 := (le_abs_self _).trans (cs h1 (Lp.memLp h).norm)
  rw [hn] at c1 c2
  rw [e1, e2, e3]
  have c3 := mul_le_mul_of_nonneg_left c2 (by linarith : 0 ≤ Y)
  have c4 : ‖h2.toLp _‖ * ‖h‖ ≤ ‖h2.toLp _‖ * ‖h‖ * Y := le_mul_of_one_le_right (by positivity) hY
  linarith

end WaveTransform.RCut
