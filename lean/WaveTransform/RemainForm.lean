/-
Theorem 8.1, part 5: the square integral of `κ(y) = ∫_{Y + x > y} e^{-dx} h(x) dx` against a measure whose mass below `ρ` is `ρ - M` up to a small error.
-/
import WaveTransform.RemainNorm

namespace WaveTransform.RLim

open Set Filter Topology MeasureTheory PrescribedMean RKer

variable {d : ℝ}

/-- The profile, without the factor `e^{-dY}`. -/
noncomputable def kap (d Y : ℝ) (h : X) (y : ℝ) : ℝ := ∫ x, (Ioi (y - Y)).indicator (fun x => Real.exp (-(d * x)) * h x) x ∂mu

theorem phi_int (hd : 0 < d) (h : X) : Integrable (fun x => Real.exp (-(d * x)) * h x) mu := (exp_memLp hd).integrable_mul (Lp.memLp h)

theorem phi_l1 (hd : 0 < d) (h : X) : (∫ x, |Real.exp (-(d * x)) * h x| ∂mu) ^ 2 ≤ 1 / (2 * d) * ‖h‖ ^ 2 := by
  have h1 := cs (exp_memLp hd) (Lp.memLp h).norm
  have e1 : ‖(Lp.memLp h).norm.toLp _‖ = ‖h‖ := by rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable h), Lp.norm_def]
  have e2 : ∫ x, |Real.exp (-(d * x)) * h x| ∂mu = ∫ x, Real.exp (-(d * x)) * ‖h x‖ ∂mu := integral_congr_ae (ae_of_all _ fun x => by simp only [abs_mul, Real.abs_exp, Real.norm_eq_abs])
  rw [← e2, e1, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)] at h1
  change _ ≤ ‖ev hd‖ * ‖h‖ at h1
  rw [← ev_sq hd, ← mul_pow]
  exact pow_le_pow_left₀ (integral_nonneg fun _ => abs_nonneg _) h1 2

theorem kap_le (hd : 0 < d) (Y : ℝ) (h : X) (y : ℝ) : |kap d Y h y| ≤ ∫ x, |Real.exp (-(d * x)) * h x| ∂mu := by
  refine abs_integral_le_integral_abs.trans (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (phi_int hd h).abs (ae_of_all _ fun x => ?_))
  simp only [indicator]; split_ifs
  · exact le_rfl
  · simp only [abs_zero]; exact abs_nonneg _

theorem kap_meas (Y : ℝ) (h : X) : Measurable (kap d Y h) := by
  have h1 : StronglyMeasurable (Function.uncurry fun (y x : ℝ) => (Ioi (y - Y)).indicator (fun x => Real.exp (-(d * x)) * h x) x) := by
    have e : (Function.uncurry fun (y x : ℝ) => (Ioi (y - Y)).indicator (fun x => Real.exp (-(d * x)) * h x) x) =
        {p : ℝ × ℝ | p.1 - Y < p.2}.indicator fun p => Real.exp (-(d * p.2)) * h p.2 := by
      funext p; simp only [Function.uncurry, indicator, mem_Ioi, mem_ofPred_eq]
    rw [e]
    refine StronglyMeasurable.indicator ?_ (measurableSet_lt (by fun_prop) (by fun_prop))
    exact ((by fun_prop : Measurable fun p : ℝ × ℝ => Real.exp (-(d * p.2))).stronglyMeasurable).mul ((Lp.stronglyMeasurable h).comp_measurable measurable_snd)
  exact h1.integral_prod_right.measurable

variable {ν : Measure ℝ}

theorem form (hd : 0 < d) (hν : ∀ ρ, ν (Iio ρ) < ⊤) {M Y η : ℝ} (hη : ∀ ρ > Y, |(ν (Iio ρ)).toReal - (ρ - M)| ≤ η) (h : X) :
    Integrable (fun y => kap d Y h y ^ 2) ν ∧ |∫ y, kap d Y h y ^ 2 ∂ν - inner ℝ h (KY hd M Y h)| ≤ η / (2 * d) * ‖h‖ ^ 2 := by
  have : SFinite ν := by
    have hsp : ⋃ n : ℕ, Iio (n : ℝ) = univ := by
      refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
      obtain ⟨n, hn⟩ := exists_nat_gt x
      exact ⟨n, hn⟩
    have : SigmaFinite ν := ⟨⟨{ set := fun n => Iio (n : ℝ), set_mem := fun _ => trivial, finite := fun n => hν n, spanning := hsp }⟩⟩
    infer_instance
  set φ : ℝ → ℝ := fun x => Real.exp (-(d * x)) * h x with hφ
  have hφm : StronglyMeasurable φ := (by fun_prop : Measurable fun x : ℝ => Real.exp (-(d * x))).stronglyMeasurable.mul (Lp.stronglyMeasurable h)
  set m : ℝ → ℝ := fun ρ => (ν (Iio ρ)).toReal with hm
  have m_mono : Monotone m := fun a b hab => ENNReal.toReal_mono (hν b).ne (measure_mono (Iio_subset_Iio hab))
  have m_meas : Measurable m := m_mono.measurable
  have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη (Y + 1) (by linarith))
  -- the triple integrand
  let f : ℝ × (ℝ × ℝ) → ℝ := fun q => {q : ℝ × (ℝ × ℝ) | q.1 < Y + min q.2.1 q.2.2}.indicator (fun q => φ q.2.1 * φ q.2.2) q
  have fm : StronglyMeasurable f := by
    refine StronglyMeasurable.indicator ?_ (measurableSet_lt (by fun_prop) (by fun_prop))
    exact (hφm.comp_measurable (by fun_prop)).mul (hφm.comp_measurable (by fun_prop))
  have Q : ∀ (g : ℝ → ℝ → ℝ), Measurable (Function.uncurry g) → (∃ C, ∀ x > 0, ∀ x' > 0, |g x x'| ≤ C * (1 + x)) →
      Integrable (fun p : ℝ × ℝ => φ p.1 * φ p.2 * g p.1 p.2) (mu.prod mu) := fun g hg ⟨C, hC⟩ => quad_int hd hg hC h h
  have mb : ∀ ρ > Y, m ρ ≤ ρ - M + η := fun ρ hρ => by linarith [(abs_le.1 (hη ρ hρ)).2]
  have im : Integrable (fun p : ℝ × ℝ => φ p.1 * φ p.2 * m (Y + min p.1 p.2)) (mu.prod mu) := by
    refine Q (fun x x' => m (Y + min x x')) (m_meas.comp (by fun_prop)) ⟨|Y - M + η| + 1, fun x hx x' hx' => ?_⟩
    have h1 : 0 < min x x' := lt_min hx hx'
    have h2 : min x x' ≤ x := min_le_left _ _
    rw [abs_of_nonneg ENNReal.toReal_nonneg]
    have := mb (Y + min x x') (by linarith)
    nlinarith [le_abs_self (Y - M + η), abs_nonneg (Y - M + η)]
  have slice : ∀ p : ℝ × ℝ, (fun y => f (y, p)) = (Iio (Y + min p.1 p.2)).indicator fun _ => φ p.1 * φ p.2 := fun p => by
    funext y; simp only [f, indicator, mem_ofPred_eq, mem_Iio]
  have fi : Integrable f (ν.prod (mu.prod mu)) := by
    rw [integrable_prod_iff' fm.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun p => ?_, ?_⟩
    · rw [slice p, integrable_indicator_iff measurableSet_Iio]
      exact integrableOn_const (hν _).ne
    · refine im.norm.congr (ae_of_all _ fun p => ?_)
      have e : (fun y => ‖f (y, p)‖) = (Iio (Y + min p.1 p.2)).indicator fun _ => ‖φ p.1 * φ p.2‖ := by
        funext y; rw [← norm_indicator_eq_indicator_norm]; exact congrArg norm (congrFun (slice p) y)
      simp only
      rw [e, integral_indicator measurableSet_Iio, setIntegral_const, norm_mul (φ p.1 * φ p.2), Real.norm_of_nonneg (ENNReal.toReal_nonneg : 0 ≤ m _), smul_eq_mul, mul_comm]; rfl
  have sq : ∀ y, ∫ p, f (y, p) ∂(mu.prod mu) = kap d Y h y ^ 2 := fun y => by
    have e : (fun p : ℝ × ℝ => f (y, p)) = fun p => (Ioi (y - Y)).indicator φ p.1 * (Ioi (y - Y)).indicator φ p.2 := by
      funext p
      have : y < Y + min p.1 p.2 ↔ y - Y < p.1 ∧ y - Y < p.2 := by rw [← sub_lt_iff_lt_add', lt_min_iff]
      simp only [f, indicator, mem_ofPred_eq, mem_Ioi, this]
      by_cases a : y - Y < p.1 <;> by_cases b : y - Y < p.2 <;> simp [a, b]
    rw [e, integral_prod_mul, ← pow_two]; rfl
  have E1 : ∫ y, kap d Y h y ^ 2 ∂ν = ∫ p, φ p.1 * φ p.2 * m (Y + min p.1 p.2) ∂(mu.prod mu) := by
    rw [← integral_congr_ae (ae_of_all _ sq), integral_integral_swap (f := fun y p => f (y, p)) fi]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only
    rw [slice p, integral_indicator measurableSet_Iio, setIntegral_const, smul_eq_mul, mul_comm]; rfl
  refine ⟨(fi.integral_prod_left).congr (ae_of_all _ sq), ?_⟩
  have i0 : Integrable (fun p : ℝ × ℝ => φ p.1 * φ p.2) (mu.prod mu) := (phi_int hd h).mul_prod (phi_int hd h)
  have i1 := Q (fun x x' => min x x') (by fun_prop) ⟨1, fun x hx x' hx' => by rw [abs_of_pos (lt_min hx hx')]; linarith [min_le_left x x']⟩
  have E2 : inner ℝ h (KY hd M Y h) = ∫ p, φ p.1 * φ p.2 * (Y + min p.1 p.2 - M) ∂(mu.prod mu) := by
    rw [KY_apply, inner_add_right, inner_smul_right, inner_Sm, real_inner_comm (ev hd) h, inner_ev]
    have : (∫ x, Real.exp (-(d * x)) * h x ∂mu) * (∫ x, Real.exp (-(d * x)) * h x ∂mu) = ∫ p : ℝ × ℝ, φ p.1 * φ p.2 ∂(mu.prod mu) := (integral_prod_mul φ φ).symm
    rw [mul_assoc, this, ← integral_const_mul, ← integral_add (i0.const_mul _) i1]
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp only [hφ]; ring
  have i2 : Integrable (fun p : ℝ × ℝ => φ p.1 * φ p.2 * (Y + min p.1 p.2 - M)) (mu.prod mu) := by
    refine ((i0.const_mul (Y - M)).add i1).congr (ae_of_all _ fun p => ?_)
    simp only [Pi.add_apply]; ring
  rw [E1, E2, ← integral_sub im i2]
  have i3 := (phi_int hd h).abs.mul_prod (phi_int hd h).abs
  refine abs_integral_le_integral_abs.trans ((integral_mono_ae (im.sub i2).abs (i3.const_mul η) ?_).trans ?_)
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have h1 : 0 < min p.1 p.2 := lt_min hp.1 hp.2
    have h2 := hη (Y + min p.1 p.2) (by linarith)
    simp only [Pi.sub_apply]
    rw [← mul_sub, abs_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  · rw [integral_const_mul, integral_prod_mul (fun x => |φ x|) fun x => |φ x|, ← pow_two, show η / (2 * d) * ‖h‖ ^ 2 = η * (1 / (2 * d) * ‖h‖ ^ 2) by ring]
    exact mul_le_mul_of_nonneg_left (phi_l1 hd h) hη0

end WaveTransform.RLim
