/-
Theorem 8.1, part 3: the limiting operators `K_Y`, their norms, and the passage from the quadratic forms to the norms.
-/
import WaveTransform.RemainKernel
import WaveTransform.RemainRank

namespace WaveTransform.RLim

open Set Filter Topology MeasureTheory PrescribedMean RKer RRank

variable {d : ℝ}

theorem exp_memLp (hd : 0 < d) : MemLp (fun x => Real.exp (-(d * x))) 2 mu := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  refine (integrableOn_exp_mul_Ioi (a := -(2 * d)) (by linarith) 0).congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring

theorem int_exp {c : ℝ} (hc : 0 < c) (a : ℝ) : ∫ x in Ioi a, Real.exp (-(c * x)) = Real.exp (-(c * a)) / c := by
  have := integral_exp_mul_Ioi (a := -c) (by linarith) a
  simp only [neg_mul] at this
  rw [this]; ring

theorem int_exp_on {c : ℝ} (hc : 0 < c) (a : ℝ) : IntegrableOn (fun x => Real.exp (-(c * x))) (Ioi a) := by
  simpa only [neg_mul] using integrableOn_exp_mul_Ioi (a := -c) (by linarith) a

/-- `e^{-dx}` as a vector. -/
noncomputable def ev (hd : 0 < d) : X := (exp_memLp hd).toLp _

theorem ev_ae (hd : 0 < d) : ev hd =ᵐ[mu] fun x => Real.exp (-(d * x)) := (exp_memLp hd).coeFn_toLp

theorem inner_ev (hd : 0 < d) (h : X) : inner ℝ (ev hd) h = ∫ x, Real.exp (-(d * x)) * h x ∂mu := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [ev_ae hd] with x hx
  rw [hx]; exact mul_comm _ _

theorem ev_sq (hd : 0 < d) : ‖ev hd‖ ^ 2 = 1 / (2 * d) := by
  rw [← real_inner_self_eq_norm_sq, inner_ev]
  have : ∫ x, Real.exp (-(d * x)) * ev hd x ∂mu = ∫ x in Ioi (0 : ℝ), Real.exp (-(2 * d * x)) := by
    refine integral_congr_ae ?_
    filter_upwards [ev_ae hd] with x hx
    rw [hx, ← Real.exp_add]; congr 1; ring
  rw [this, int_exp (by linarith)]; simp

/-- The kernel `e^{-d (x + x')} min (x, x')`. -/
noncomputable def ks (d x x' : ℝ) : ℝ := Real.exp (-(d * (x + x'))) * min x x'

theorem ks_symm (x x' : ℝ) : ks d x x' = ks d x' x := by rw [ks, ks, add_comm, min_comm]

theorem lin_memLp (hd : 0 < d) : MemLp (fun x => |x| * Real.exp (-(d * x))) 2 mu := by
  have h1 : MemLp (fun x => Real.exp (-(d / 2 * x))) 2 mu := exp_memLp (by linarith)
  refine h1.of_le_mul (c := 2 / d) (by fun_prop) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hx : 0 < x := hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos hx, Real.abs_exp, Real.abs_exp]
  have h2 : d / 2 * x ≤ Real.exp (d / 2 * x) := by linarith [Real.add_one_le_exp (d / 2 * x)]
  have h3 : Real.exp (-(d * x)) = Real.exp (-(d / 2 * x)) * Real.exp (-(d / 2 * x)) := by rw [← Real.exp_add]; congr 1; ring
  have h4 : Real.exp (d / 2 * x) * Real.exp (-(d / 2 * x)) = 1 := by rw [← Real.exp_add]; simp
  have h5 : d / 2 * x * Real.exp (-(d / 2 * x)) ≤ 1 := by rw [← h4]; exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
  have h6 : x * Real.exp (-(d / 2 * x)) ≤ 2 / d := by rw [le_div_iff₀ hd]; linarith
  rw [h3, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h6 (Real.exp_pos _).le

theorem exists_S (hd : 0 < d) : ∃ T : X →L[ℝ] X, ∀ h : X, T h =ᵐ[mu] fun x => ∫ x', ks d x x' * h x' ∂mu := by
  obtain ⟨T, -, hT⟩ := exists_op (k := ks d) (by unfold ks; fun_prop) (lin_memLp hd) (exp_memLp hd) (fun x => by positivity) fun x hx x' hx' => by
    rw [ks, abs_mul, Real.abs_exp, mul_add, neg_add, Real.exp_add, abs_of_pos (lt_min hx hx'), abs_of_pos hx]
    have : min x x' ≤ x := min_le_left _ _
    have : 0 ≤ Real.exp (-(d * x)) * Real.exp (-(d * x')) := by positivity
    nlinarith
  exact ⟨T, hT⟩

noncomputable def Sm (hd : 0 < d) : X →L[ℝ] X := (exists_S hd).choose

theorem Sm_ae (hd : 0 < d) (h : X) : Sm hd h =ᵐ[mu] fun x => ∫ x', ks d x x' * h x' ∂mu := (exists_S hd).choose_spec h

/-- Bounded integrals over the quadrant with the weight `e^{-d(x + x')}`. -/
theorem quad_int (hd : 0 < d) {f : ℝ → ℝ → ℝ} (hf : Measurable (Function.uncurry f)) {C : ℝ} (hC : ∀ x > 0, ∀ x' > 0, |f x x'| ≤ C * (1 + x)) (h g : X) :
    Integrable (fun p : ℝ × ℝ => Real.exp (-(d * p.1)) * g p.1 * (Real.exp (-(d * p.2)) * h p.2) * f p.1 p.2) (mu.prod mu) := by
  have i1 : Integrable (fun x => (1 + |x|) * Real.exp (-(d * x)) * g x) mu := by
    have : MemLp (fun x => (1 + |x|) * Real.exp (-(d * x))) 2 mu := by
      have := (exp_memLp hd).add (lin_memLp hd)
      refine MemLp.ae_eq (ae_of_all _ fun x => ?_) this
      simp only [Pi.add_apply]; ring
    exact this.integrable_mul (Lp.memLp g)
  have i2 : Integrable (fun x => Real.exp (-(d * x)) * h x) mu := (exp_memLp hd).integrable_mul (Lp.memLp h)
  have i3 := (i1.norm.mul_prod i2.norm).const_mul C
  refine i3.mono' ?_ ?_
  · refine AEStronglyMeasurable.mul (AEStronglyMeasurable.mul ?_ ?_) hf.aestronglyMeasurable
    · exact ((by fun_prop : Measurable fun x => Real.exp (-(d * x))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)).comp_fst
    · exact ((by fun_prop : Measurable fun x => Real.exp (-(d * x))).aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)).comp_snd
  · rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)] with p hp
    have h1 : (0 : ℝ) < p.1 := hp.1
    have h2 := hC p.1 hp.1 p.2 hp.2
    simp only [norm_mul, Real.norm_eq_abs, Real.abs_exp] at *
    rw [abs_of_pos h1, abs_of_pos (by linarith : 0 < 1 + p.1)]
    have h3 : 0 ≤ Real.exp (-(d * p.1)) * |g p.1| * (Real.exp (-(d * p.2)) * |h p.2|) := by positivity
    calc _ ≤ Real.exp (-(d * p.1)) * |g p.1| * (Real.exp (-(d * p.2)) * |h p.2|) * (C * (1 + p.1)) := mul_le_mul_of_nonneg_left h2 h3
      _ = _ := by ring

theorem inner_Sm (hd : 0 < d) (g h : X) :
    inner ℝ g (Sm hd h) = ∫ p : ℝ × ℝ, Real.exp (-(d * p.1)) * g p.1 * (Real.exp (-(d * p.2)) * h p.2) * min p.1 p.2 ∂(mu.prod mu) := by
  rw [integral_prod _ (quad_int hd (f := fun x x' => min x x') (by fun_prop) (C := 1) (fun x hx x' hx' => by
    rw [abs_of_pos (lt_min hx hx')]; linarith [min_le_left x x']) h g), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Sm_ae hd h] with x hx
  rw [hx]
  change (∫ x', ks d x x' * h x' ∂mu) * g x = _
  rw [mul_comm, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  simp only [ks]; rw [mul_add, neg_add, Real.exp_add]; ring

theorem Sm_symm (hd : 0 < d) (g h : X) : inner ℝ (Sm hd g) h = inner ℝ g (Sm hd h) := by
  rw [real_inner_comm, inner_Sm, inner_Sm, ← integral_prod_swap]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Prod.fst_swap, Prod.snd_swap]; rw [min_comm]; ring

/-- `K_Y`, with the kernel `e^{-d (x + x')} (Y + min (x, x') - M)`. -/
noncomputable def KY (hd : 0 < d) (M Y : ℝ) : X →L[ℝ] X := (Y - M) • (innerSL ℝ (ev hd)).smulRight (ev hd) + Sm hd

theorem KY_apply (hd : 0 < d) (M Y : ℝ) (h : X) : KY hd M Y h = ((Y - M) * inner ℝ (ev hd) h) • ev hd + Sm hd h := by
  simp [KY, smul_smul]

theorem KY_ae (hd : 0 < d) (M Y : ℝ) (h : X) : KY hd M Y h =ᵐ[mu] fun x => ∫ x' in Ioi 0, Real.exp (-(d * (x + x'))) * (Y + min x x' - M) * h x' := by
  rw [KY_apply]
  filter_upwards [Lp.coeFn_add (((Y - M) * inner ℝ (ev hd) h) • ev hd) (Sm hd h), Lp.coeFn_smul ((Y - M) * inner ℝ (ev hd) h) (ev hd), Sm_ae hd h, ev_ae hd,
    ae_restrict_mem measurableSet_Ioi] with x h1 h2 h3 h4 hx
  rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, h4, inner_ev, smul_eq_mul]
  have i2 : Integrable (fun x => Real.exp (-(d * x)) * h x) mu := (exp_memLp hd).integrable_mul (Lp.memLp h)
  have i3 : Integrable (fun x' => ks d x x' * h x') mu := by
    refine (i2.norm.const_mul (|x| * Real.exp (-(d * x)))).mono' ((by unfold ks; fun_prop : Measurable fun x' => ks d x x').aestronglyMeasurable.mul (Lp.aestronglyMeasurable h)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x' hx'
    have hx : 0 < x := hx
    rw [norm_mul, norm_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, ks, abs_mul, Real.abs_exp, Real.abs_exp, mul_add, neg_add, Real.exp_add, abs_of_pos (lt_min hx hx'), abs_of_pos hx]
    have : min x x' ≤ x := min_le_left _ _
    have : 0 ≤ Real.exp (-(d * x)) * Real.exp (-(d * x')) := by positivity
    nlinarith
  rw [show (Y - M) * (∫ x', Real.exp (-(d * x')) * h x' ∂mu) * Real.exp (-(d * x)) = ((Y - M) * Real.exp (-(d * x))) * ∫ x', Real.exp (-(d * x')) * h x' ∂mu by ring,
    ← integral_const_mul, ← integral_add (i2.const_mul _) i3]
  refine integral_congr_ae (ae_of_all _ fun x' => ?_)
  simp only [ks]; rw [mul_add, neg_add, Real.exp_add]; ring

end WaveTransform.RLim
