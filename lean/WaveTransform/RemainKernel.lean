/-
Theorem 8.1, part 1: integral operators on `L²(0, ∞)` with a dominated kernel.
-/
import WaveTransform.TransformMain

namespace WaveTransform.RKer

open Set Filter Topology MeasureTheory PrescribedMean

abbrev X : Type := Rad (Ioi (0 : ℝ))
noncomputable abbrev mu : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

theorem cs {a b : ℝ → ℝ} (ha : MemLp a 2 mu) (hb : MemLp b 2 mu) : |∫ x, a x * b x ∂mu| ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ := by
  have h : ∫ x, a x * b x ∂mu = inner ℝ (hb.toLp b) (ha.toLp a) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1 h2
    rw [h1, h2]; rfl
  rw [h, mul_comm]; exact abs_real_inner_le_norm _ _

/-- A kernel `|k(x, x')| ≤ a(x) b(x')` gives a bounded operator. -/
theorem exists_op {k : ℝ → ℝ → ℝ} (hk : Measurable (Function.uncurry k)) {a b : ℝ → ℝ} (ha : MemLp a 2 mu) (hb : MemLp b 2 mu) (h0 : ∀ x, 0 ≤ a x)
    (hle : ∀ x > 0, ∀ x' > 0, |k x x'| ≤ a x * b x') :
    ∃ K : X →L[ℝ] X, ‖K‖ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ ∧ ∀ h : X, K h =ᵐ[mu] fun x => ∫ x', k x x' * h x' ∂mu := by
  have hint : ∀ h : X, ∀ x > 0, Integrable (fun x' => k x x' * h x') mu := fun h x hx => by
    have h1 : Integrable (fun x' => b x' * h x') mu := hb.integrable_mul (Lp.memLp h)
    refine (h1.norm.const_mul (a x)).mono' ((hk.comp measurable_prodMk_left).aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x' hx'
    rw [norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ((hle x hx x' hx').trans ?_) (norm_nonneg _)
    exact mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)
  have hbd : ∀ h : X, ∀ x > 0, |∫ x', k x x' * h x' ∂mu| ≤ a x * (‖hb.toLp b‖ * ‖h‖) := fun h x hx => by
    have h1 : Integrable (fun x' => |b x'| * |h x'|) mu := hb.norm.integrable_mul (Lp.memLp h).norm
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hint h x hx).abs (h1.const_mul (a x)) ?_).trans ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x' hx'
      show |k x x' * h x'| ≤ a x * (|b x'| * |h x'|)
      rw [abs_mul, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ((hle x hx x' hx').trans ?_) (abs_nonneg _)
      exact mul_le_mul_of_nonneg_left (le_abs_self _) (h0 x)
    · rw [integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (h0 x)
      have h2 := cs hb.norm (Lp.memLp h).norm
      refine (le_abs_self _).trans (h2.trans (le_of_eq ?_))
      have e1 : ‖hb.norm.toLp _‖ = ‖hb.toLp b‖ := by rw [Lp.norm_toLp, Lp.norm_toLp, eLpNorm_norm _ hb.aestronglyMeasurable]
      have e2 : ‖(Lp.memLp h).norm.toLp _‖ = ‖h‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), Lp.norm_def]
      rw [e1, e2]
  have hm : ∀ h : X, AEStronglyMeasurable (fun x => ∫ x', k x x' * h x' ∂mu) mu := fun h => by
    have h1 : AEStronglyMeasurable (fun p : ℝ × ℝ => k p.1 p.2 * h p.2) (mu.prod mu) :=
      hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable h).comp_snd
    exact h1.integral_prod_right'
  have hbd' : ∀ h : X, ∀ᵐ x ∂mu, ‖∫ x', k x x' * h x' ∂mu‖ ≤ (‖hb.toLp b‖ * ‖h‖) * ‖a x‖ := fun h => by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mul_comm]
    exact (hbd h x hx).trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  have hL : ∀ h : X, MemLp (fun x => ∫ x', k x x' * h x' ∂mu) 2 mu := fun h => ha.of_le_mul (hm h) (hbd' h)
  let L : X →ₗ[ℝ] X :=
    { toFun := fun h => (hL h).toLp _
      map_add' := fun h h' => by
        refine Lp.ext ?_
        have e1 : (⇑(h + h') : ℝ → ℝ) =ᵐ[mu] h + h' := Lp.coeFn_add h h'
        filter_upwards [(hL (h + h')).coeFn_toLp, (hL h).coeFn_toLp, (hL h').coeFn_toLp, Lp.coeFn_add ((hL h).toLp _) ((hL h').toLp _), ae_restrict_mem measurableSet_Ioi] with x a1 a2 a3 a4 hx
        rw [a1, a4, Pi.add_apply, a2, a3, ← integral_add (hint h x hx) (hint h' x hx)]
        refine integral_congr_ae ?_
        filter_upwards [e1] with x' hx'
        rw [hx', Pi.add_apply]; ring
      map_smul' := fun c h => by
        refine Lp.ext ?_
        have e1 : (⇑(c • h) : ℝ → ℝ) =ᵐ[mu] c • ⇑h := Lp.coeFn_smul c h
        filter_upwards [(hL (c • h)).coeFn_toLp, (hL h).coeFn_toLp, Lp.coeFn_smul c ((hL h).toLp _)] with x a1 a2 a4
        rw [a1, RingHom.id_apply, a4, Pi.smul_apply, a2, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [e1] with x' hx'
        rw [hx', Pi.smul_apply, smul_eq_mul]; ring }
  have hn : ∀ h, ‖L h‖ ≤ ‖ha.toLp a‖ * ‖hb.toLp b‖ * ‖h‖ := fun h => by
    have : ‖L h‖ ≤ (‖hb.toLp b‖ * ‖h‖) * ‖ha.toLp a‖ := by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [hbd' h, (hL h).coeFn_toLp, ha.coeFn_toLp] with x a1 a2 a3
      change ‖(hL h).toLp _ x‖ ≤ _
      rw [a2, a3]; exact a1
    linarith
  exact ⟨L.mkContinuous _ hn, L.mkContinuous_norm_le (by positivity) hn, fun h => (hL h).coeFn_toLp⟩

end WaveTransform.RKer
