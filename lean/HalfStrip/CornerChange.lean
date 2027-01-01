/-
The corner with two zero traces, part 5: the coordinates `y = -log (s t)`, `x = log (t / s)` on the quadrant, and products as solutions of the
wave equation in the plane.
-/
import HalfStrip.CornerPlane
import HalfStrip.LocalHardy

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

/-- The open quadrant. -/
def quad : Set (ℝ × ℝ) := Ioi 0 ×ˢ Ioi 0

theorem measurableSet_quad : MeasurableSet quad := measurableSet_Ioi.prod measurableSet_Ioi

/-- The point `(s, t)` with the coordinates `(y, x)`. -/
noncomputable def pt (y x : ℝ) : ℝ × ℝ := (Real.exp (-(y + x) / 2), Real.exp ((x - y) / 2))

theorem pt_mem (y x : ℝ) : pt y x ∈ quad := ⟨Real.exp_pos _, Real.exp_pos _⟩

theorem pt_mul (y x : ℝ) : (pt y x).1 * (pt y x).2 = Real.exp (-y) := by rw [pt, ← Real.exp_add]; ring_nf

theorem pt_cw (y x : ℝ) : Real.exp (-y) * cw (pt y x) = 1 / 4 / Real.cosh x ^ 2 := by
  have h1 : (pt y x).1 ^ 2 + (pt y x).2 ^ 2 = Real.exp (-y) * (2 * Real.cosh x) := by
    rw [Real.cosh_eq, pt, ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_div_cancel₀ _ (two_ne_zero), mul_add, ← Real.exp_add, ← Real.exp_add, add_comm]
    congr 2 <;> · push_cast; ring
  rw [cw, pt_mul, h1]
  have := Real.exp_pos (-y); have := Real.cosh_pos x
  field_simp; norm_num

theorem measurable_pt : Measurable (Function.uncurry pt) := by unfold pt Function.uncurry; fun_prop

theorem lintegral_exp {c a : ℝ} (hc : 0 < c) (ha : a ≠ 0) (g : ℝ → ℝ≥0∞) :
    ∫⁻ u in Ioi 0, g u = ∫⁻ z, ENNReal.ofReal (|a| * (c * Real.exp (a * z))) * g (c * Real.exp (a * z)) := by
  have him : (fun z => c * Real.exp (a * z)) '' univ = Ioi 0 := by
    ext u
    simp only [image_univ, mem_range, mem_Ioi]
    refine ⟨fun ⟨z, hz⟩ => hz ▸ by positivity, fun hu => ⟨Real.log (u / c) / a, ?_⟩⟩
    rw [mul_div_cancel₀ _ ha, Real.exp_log (by positivity)]; field_simp
  have hd : ∀ z ∈ univ, HasDerivWithinAt (fun z => c * Real.exp (a * z)) (a * (c * Real.exp (a * z))) univ z := fun z _ => by
    have := (((hasDerivAt_id z).const_mul a).exp.const_mul c).hasDerivWithinAt (s := univ)
    refine this.congr_deriv ?_
    simp only [id]; ring
  have hinj : InjOn (fun z => c * Real.exp (a * z)) univ := fun z _ z' _ h =>
    mul_left_cancel₀ ha (Real.exp_injective (mul_left_cancel₀ hc.ne' h))
  rw [← him, lintegral_image_eq_lintegral_abs_deriv_mul MeasurableSet.univ hd hinj, Measure.restrict_univ]
  refine lintegral_congr fun z => ?_
  rw [abs_mul, abs_of_pos (by positivity : 0 < c * Real.exp (a * z))]

/-- The change of variables. -/
theorem lintegral_quad {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ p in quad, f p = ∫⁻ y, ∫⁻ x, ENNReal.ofReal (Real.exp (-y) / 2) * f (pt y x) := by
  have e1 : ∀ s ∈ Ioi (0 : ℝ), ∫⁻ t in Ioi 0, f (s, t) = ∫⁻ x, ENNReal.ofReal (s * Real.exp x) * f (s, s * Real.exp x) := fun s hs => by
    rw [lintegral_exp (c := s) (a := 1) hs one_ne_zero]; simp only [abs_one, one_mul]
  have m1 : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 * Real.exp z.2) * f (z.1, z.1 * Real.exp z.2) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (z.1 * Real.exp z.2)).mul (hf.comp (by fun_prop))
  have m2 : Measurable (Function.uncurry fun y x => ENNReal.ofReal (Real.exp (-y) / 2) * f (pt y x)) :=
    (by fun_prop : Measurable fun z : ℝ × ℝ => ENNReal.ofReal (Real.exp (-z.1) / 2)).mul (hf.comp measurable_pt)
  rw [quad, Measure.volume_eq_prod, setLIntegral_prod _ hf.aemeasurable, setLIntegral_congr_fun measurableSet_Ioi e1,
    lintegral_lintegral_swap m1.aemeasurable, lintegral_lintegral_swap m2.aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [lintegral_exp (c := Real.exp (-x / 2)) (a := -(1 / 2)) (Real.exp_pos _) (by norm_num)]
  refine lintegral_congr fun y => ?_
  have h1 : Real.exp (-x / 2) * Real.exp (-(1 / 2) * y) = Real.exp (-(y + x) / 2) := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(y + x) / 2) * Real.exp x = Real.exp ((x - y) / 2) := by rw [← Real.exp_add]; ring_nf
  rw [h1, h2, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have h3 := pt_mul y x
  simp only [pt] at h3 ⊢
  congr 2
  rw [mul_assoc, h3, abs_neg, abs_of_pos (by norm_num)]; ring

/-- Products are solutions of the wave equation in the plane. -/
theorem wave_prod (ν : ℝ) {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) {z₀ : ℝ} (ha0 : ∀ z ≤ z₀, a z = 0) (hb0 : ∀ z ≤ z₀, b z = 0)
    {Ma Mb : ℝ} (h1 : ∀ z, |a z| ≤ Ma) (h2 : ∀ z, |deriv a z| ≤ Ma) (h3 : ∀ z, |b z| ≤ Mb) (h4 : ∀ z, |deriv b z| ≤ Mb) :
    ∃ c M Fy Fyy Fx Fxx Fxy, Wave ν c M (fun y x => a (-(y + x) / 2) * b ((x - y) / 2)) Fy Fyy Fx Fxx Fxy
      (fun y x => deriv a (-(y + x) / 2) * deriv b ((x - y) / 2) - ν / Real.cosh x ^ 2 * (a (-(y + x) / 2) * b ((x - y) / 2))) := by
  have ha1 : ContDiff ℝ ∞ (deriv a) := (contDiff_infty_iff_deriv.1 ha).2
  have hb1 : ContDiff ℝ ∞ (deriv b) := (contDiff_infty_iff_deriv.1 hb).2
  have ca := ha.continuous
  have cb := hb.continuous
  have ca1 := ha1.continuous
  have cb1 := hb1.continuous
  have ca2 : Continuous (deriv (deriv a)) := ha1.continuous_deriv (by simp)
  have cb2 : Continuous (deriv (deriv b)) := hb1.continuous_deriv (by simp)
  have dz : ∀ {f : ℝ → ℝ}, (∀ z < z₀, f z = 0) → ∀ z < z₀, deriv f z = 0 := fun {f} hf z hz => by
    have : f =ᶠ[𝓝 z] fun _ => 0 := (eventually_lt_nhds hz).mono hf
    rw [this.deriv_eq, deriv_const]
  have za := fun z (hz : z < z₀) => ha0 z hz.le
  have zb := fun z (hz : z < z₀) => hb0 z hz.le
  have za1 := dz za
  have zb1 := dz zb
  have za2 := dz za1
  have zb2 := dz zb1
  have hp := continuous_pot ν
  have hMa : 0 ≤ Ma := (abs_nonneg _).trans (h1 0)
  have hMb : 0 ≤ Mb := (abs_nonneg _).trans (h3 0)
  have hor : ∀ y x : ℝ, 2 * (1 - z₀) ≤ y + |x| → -(y + x) / 2 < z₀ ∨ (x - y) / 2 < z₀ := fun y x h => by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h; left; linarith
    · rw [abs_of_nonpos hx] at h; right; linarith
  have sl : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ z < z₀, f z = 0) → (∀ z < z₀, g z = 0) →
      Slice (2 * (1 - z₀)) fun y x => f (-(y + x) / 2) * g ((x - y) / 2) := fun hf hg hf0 hg0 =>
    ⟨by unfold Function.uncurry; fun_prop, fun y x h => by
      rcases hor y x h with h | h
      · rw [hf0 _ h, zero_mul]
      · rw [hg0 _ h, mul_zero]⟩
  have s00 := sl ca cb za zb
  have s01 := sl ca cb1 za zb1
  have s02 := sl ca cb2 za zb2
  have s10 := sl ca1 cb za1 zb
  have s11 := sl ca1 cb1 za1 zb1
  have s20 := sl ca2 cb za2 zb
  have l1 : ∀ y x : ℝ, HasDerivAt (fun y => -(y + x) / 2) (-(1 / 2)) y := fun y x =>
    ((((hasDerivAt_id y).add_const x).neg).div_const 2).congr_deriv (by ring)
  have l2 : ∀ y x : ℝ, HasDerivAt (fun x => -(y + x) / 2) (-(1 / 2)) x := fun y x =>
    ((((hasDerivAt_id x).const_add y).neg).div_const 2).congr_deriv (by ring)
  have l3 : ∀ y x : ℝ, HasDerivAt (fun y => (x - y) / 2) (-(1 / 2)) y := fun y x =>
    (((hasDerivAt_id y).const_sub x).div_const 2).congr_deriv (by ring)
  have l4 : ∀ y x : ℝ, HasDerivAt (fun x => (x - y) / 2) (1 / 2) x := fun y x =>
    (((hasDerivAt_id x).sub_const y).div_const 2).congr_deriv (by ring)
  have da : ∀ z, HasDerivAt a (deriv a z) z := fun z => (ha.differentiable (by simp) z).hasDerivAt
  have db : ∀ z, HasDerivAt b (deriv b z) z := fun z => (hb.differentiable (by simp) z).hasDerivAt
  have da1 : ∀ z, HasDerivAt (deriv a) (deriv (deriv a) z) z := fun z => (ha1.differentiable (by simp) z).hasDerivAt
  have db1 : ∀ z, HasDerivAt (deriv b) (deriv (deriv b) z) z := fun z => (hb1.differentiable (by simp) z).hasDerivAt
  -- the derivatives of a product in the two directions
  have Dy : ∀ {f f' g g' : ℝ → ℝ}, (∀ z, HasDerivAt f (f' z) z) → (∀ z, HasDerivAt g (g' z) z) → ∀ y x,
      HasDerivAt (fun y => f (-(y + x) / 2) * g ((x - y) / 2))
        (-(1 / 2) * (f' (-(y + x) / 2) * g ((x - y) / 2)) + -(1 / 2) * (f (-(y + x) / 2) * g' ((x - y) / 2))) y := fun hf hg y x =>
    (((hf _).comp y (l1 y x)).mul ((hg _).comp y (l3 y x))).congr_deriv (by simp only [Function.comp]; ring)
  have Dx : ∀ {f f' g g' : ℝ → ℝ}, (∀ z, HasDerivAt f (f' z) z) → (∀ z, HasDerivAt g (g' z) z) → ∀ y x,
      HasDerivAt (fun x => f (-(y + x) / 2) * g ((x - y) / 2))
        (-(1 / 2) * (f' (-(y + x) / 2) * g ((x - y) / 2)) + 1 / 2 * (f (-(y + x) / 2) * g' ((x - y) / 2))) x := fun hf hg y x =>
    (((hf _).comp x (l2 y x)).mul ((hg _).comp x (l4 y x))).congr_deriv (by simp only [Function.comp]; ring)
  have B : ∀ {f g : ℝ → ℝ}, (∀ z, |f z| ≤ Ma) → (∀ z, |g z| ≤ Mb) → ∀ z w, |f z * g w| ≤ Ma * Mb := fun hf hg z w => by
    rw [abs_mul]; exact mul_le_mul (hf z) (hg w) (abs_nonneg _) hMa
  have hM : 0 ≤ Ma * Mb := mul_nonneg hMa hMb
  have hM' : 0 ≤ |ν| * (Ma * Mb) := by positivity
  refine ⟨2 * (1 - z₀), Ma * Mb + |ν| * (Ma * Mb), _, _, _, _, _, ⟨s00, (s10.const_mul (-(1 / 2))).add (s01.const_mul (-(1 / 2))),
    ((((s20.const_mul (-(1 / 2))).add (s11.const_mul (-(1 / 2)))).const_mul (-(1 / 2))).add
      (((s11.const_mul (-(1 / 2))).add (s02.const_mul (-(1 / 2)))).const_mul (-(1 / 2)))),
    (s10.const_mul (-(1 / 2))).add (s01.const_mul (1 / 2)),
    ((((s20.const_mul (-(1 / 2))).add (s11.const_mul (1 / 2))).const_mul (-(1 / 2))).add
      (((s11.const_mul (-(1 / 2))).add (s02.const_mul (1 / 2))).const_mul (1 / 2))),
    ((((s20.const_mul (-(1 / 2))).add (s11.const_mul (-(1 / 2)))).const_mul (-(1 / 2))).add
      (((s11.const_mul (-(1 / 2))).add (s02.const_mul (-(1 / 2)))).const_mul (1 / 2))),
    ?_, Dy da db, fun y x => ((Dy da1 db y x).const_mul _).add ((Dy da db1 y x).const_mul _), Dx da db,
    fun y x => ((Dx da1 db y x).const_mul _).add ((Dx da db1 y x).const_mul _),
    fun y x => ((Dy da1 db y x).const_mul _).add ((Dy da db1 y x).const_mul _),
    fun y x => (((Dx da1 db y x).const_mul (-(1 / 2))).add ((Dx da db1 y x).const_mul (-(1 / 2)))).congr_deriv (by ring),
    fun y => ?_, fun y x => ?_, fun y x => ?_, fun y x => ?_, fun y x => ?_, fun y x => ?_⟩⟩
  · have := s11.add ((s00.fn_mul hp).const_mul (-1))
    refine ⟨by simpa only [Function.uncurry, neg_one_mul, ← sub_eq_add_neg, mul_comm (ν / _)] using this.cont, fun y x h => ?_⟩
    have := this.zero y x h
    linarith
  · exact (ha.comp (((contDiff_const.add contDiff_id).neg).div_const 2)).mul (hb.comp ((contDiff_id.sub contDiff_const).div_const 2))
  · ring
  · exact (B h1 h3 _ _).trans (by linarith)
  · have e1 := abs_le.1 (B h2 h3 (-(y + x) / 2) ((x - y) / 2))
    have e2 := abs_le.1 (B h1 h4 (-(y + x) / 2) ((x - y) / 2))
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · have e1 := abs_le.1 (B h2 h3 (-(y + x) / 2) ((x - y) / 2))
    have e2 := abs_le.1 (B h1 h4 (-(y + x) / 2) ((x - y) / 2))
    rw [abs_le]; constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
  · refine (abs_sub _ _).trans (add_le_add (B h2 h4 _ _) ?_)
    rw [abs_mul]
    exact mul_le_mul (abs_pot_le ν x) (B h1 h3 _ _) (abs_nonneg _) (abs_nonneg _)

end HalfStrip.Corner
