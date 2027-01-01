/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): with the prefactor `x³ H²` the graph norm of a function is controlled by a
bound for its mixed derivative.
-/
import HalfStrip.TrialsSlab

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

/-! ### The function and its first derivatives from the mixed derivative -/

theorem hasDerivAt_s {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (s t : ℝ) : HasDerivAt (fun s => F (s, t)) (fderiv ℝ F (s, t) (1, 0)) s := by
  have h1 : HasDerivAt (fun s : ℝ => ((s, t) : ℝ × ℝ)) (1, 0) s := (hasDerivAt_id s).prodMk (hasDerivAt_const s t)
  exact (hF.differentiable (by norm_num) (s, t)).hasFDerivAt.comp_hasDerivAt s h1

/-- The mixed derivative in the other order. -/
theorem hasDerivAt_s_t {F : ℝ × ℝ → ℝ} (hF : ContDiff ℝ 2 F) (s t : ℝ) :
    HasDerivAt (fun t => fderiv ℝ F (s, t) (1, 0)) (mixed F (s, t)) t := by
  have h1 : HasDerivAt (fun t : ℝ => ((s, t) : ℝ × ℝ)) (0, 1) t := (hasDerivAt_const t s).prodMk (hasDerivAt_id t)
  have hd : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have h2 := ((hd (s, t)).hasFDerivAt.comp_hasDerivAt t h1).clm_apply (hasDerivAt_const t ((1, 0) : ℝ × ℝ))
  have h3 : mixed F (s, t) = fderiv ℝ (fderiv ℝ F) (s, t) (1, 0) (0, 1) := by
    rw [mixed_eq hF, fderiv_clm_apply (hd _) (differentiableAt_const _)]
    simp
  have h4 : IsSymmSndFDerivAt ℝ F (s, t) := hF.contDiffAt.isSymmSndFDerivAt (by simp)
  rw [map_zero, add_zero] at h2
  rw [h3, h4.eq]
  exact h2

variable {E : ℝ × ℝ → ℝ} {b : ℝ → ℝ} {β : ℝ}

/-- The hypotheses on the error `E` of an approximation. -/
structure Err (E : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (β : ℝ) : Prop where
  smooth : ContDiff ℝ 2 E
  zero_s : ∀ t ∈ Icc 0 Real.pi, E (0, t) = 0
  zero_t : ∀ s, 0 ≤ s → E (s, 0) = 0
  cont : Continuous b
  nonneg : ∀ t, 0 ≤ b t
  int : ∫ t in (0 : ℝ)..Real.pi, b t ≤ β
  bound : ∀ p ∈ closedStrip, |mixed E p| ≤ Real.exp (-p.1) * b p.2

theorem Err.beta (h : Err E b β) : 0 ≤ β := (intervalIntegral.integral_nonneg Real.pi_pos.le fun t _ => h.nonneg t).trans h.int

theorem Err.int_le (h : Err E b β) {f : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc 0 Real.pi) (hf : ∀ y ∈ Icc 0 Real.pi, |f y| ≤ b y) :
    |∫ y in (0 : ℝ)..t, f y| ≤ β := by
  have h1 : ‖∫ y in (0 : ℝ)..t, f y‖ ≤ ∫ y in (0 : ℝ)..t, b y :=
    intervalIntegral.norm_integral_le_of_norm_le ht.1 (.of_forall fun y hy => hf y ⟨hy.1.le, hy.2.trans ht.2⟩) (h.cont.intervalIntegrable _ _)
  refine h1.trans (le_trans ?_ h.int)
  exact intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2 (.of_forall fun y => h.nonneg y) (h.cont.intervalIntegrable _ _)

theorem Err.dt (h : Err E b β) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Ioo 0 Real.pi) : |fderiv ℝ E (s, t) (0, 1)| ≤ b t := by
  have hc : Continuous fun r => mixed E (r, t) := (mixed_continuous h.smooth).comp (by fun_prop)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hasDerivAt_fst h.smooth r t) (hc.intervalIntegrable 0 s)
  have h2 : fderiv ℝ E (0, t) (0, 1) = 0 := by
    have e : (fun t => E (0, t)) =ᶠ[𝓝 t] fun _ => 0 := by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with y hy
      exact h.zero_s y (Ioo_subset_Icc_self hy)
    rw [← (hasDerivAt_snd h.smooth 0 t).deriv, e.deriv_eq, deriv_const]
  rw [h2, sub_zero] at h1
  rw [← h1]
  have he : Continuous fun r : ℝ => Real.exp (-r) * b t := by fun_prop
  have h3 : ‖∫ r in (0 : ℝ)..s, mixed E (r, t)‖ ≤ ∫ r in (0 : ℝ)..s, Real.exp (-r) * b t :=
    intervalIntegral.norm_integral_le_of_norm_le hs (.of_forall fun r hr => h.bound (r, t) ⟨hr.1.le, ht.1.le, ht.2.le⟩) (he.intervalIntegrable _ _)
  refine h3.trans ?_
  have h4 : ∫ r in (0 : ℝ)..s, Real.exp (-r) = 1 - Real.exp (-s) := by
    rw [intervalIntegral.integral_comp_neg fun r => Real.exp r, integral_exp]; simp
  rw [intervalIntegral.integral_mul_const, h4]
  exact mul_le_of_le_one_left (h.nonneg t) (by linarith [Real.exp_pos (-s)])

theorem Err.val (h : Err E b β) {p : ℝ × ℝ} (hp : p ∈ strip) : |E p| ≤ β := by
  have hs : 0 ≤ p.1 := le_of_lt hp.1
  have hc : Continuous fun y => fderiv ℝ E (p.1, y) (0, 1) := (contDiff_dt h.smooth).continuous.comp (by fun_prop)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_snd h.smooth p.1 y) (hc.intervalIntegrable 0 p.2)
  rw [h.zero_t _ hs, sub_zero] at h1
  rw [show E p = E (p.1, p.2) from rfl, ← h1]
  -- the bound holds on the open interval, and extends by continuity
  refine h.int_le ⟨hp.2.1.le, hp.2.2.le⟩ fun y hy => ?_
  have h2 : closure (Ioo 0 Real.pi) ⊆ {y | |fderiv ℝ E (p.1, y) (0, 1)| ≤ b y} :=
    closure_minimal (fun y hy => h.dt hs hy) (isClosed_le hc.abs h.cont)
  rw [closure_Ioo Real.pi_pos.ne] at h2
  exact h2 hy

theorem Err.ds (h : Err E b β) {p : ℝ × ℝ} (hp : p ∈ strip) : |fderiv ℝ E p (1, 0)| ≤ β := by
  have hs : 0 ≤ p.1 := le_of_lt hp.1
  have hc : Continuous fun y => mixed E (p.1, y) := (mixed_continuous h.smooth).comp (by fun_prop)
  have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hasDerivAt_s_t h.smooth p.1 y) (hc.intervalIntegrable 0 p.2)
  have h2 : fderiv ℝ E (p.1, 0) (1, 0) = 0 := by
    have e : (fun s => E (s, 0)) =ᶠ[𝓝 p.1] fun _ => 0 := by
      filter_upwards [lt_mem_nhds (show 0 < p.1 from hp.1)] with s hs
      exact h.zero_t s hs.le
    rw [← (hasDerivAt_s h.smooth p.1 0).deriv, e.deriv_eq, deriv_const]
  rw [h2, sub_zero] at h1
  rw [show fderiv ℝ E p (1, 0) = fderiv ℝ E (p.1, p.2) (1, 0) from rfl, ← h1]
  refine h.int_le ⟨hp.2.1.le, hp.2.2.le⟩ fun y hy => (h.bound (p.1, y) ⟨hs, hy⟩).trans ?_
  exact mul_le_of_le_one_left (h.nonneg y) (Real.exp_le_one_iff.2 (neg_nonpos.2 hs))

/-! ### The prefactor -/

/-- `x² H²`; the prefactor is `x` times this function. -/
noncomputable def ka (p : ℝ × ℝ) : ℝ := p.1 ^ 2 * hh p ^ 2

/-- The prefactor `x³ H²`. -/
noncomputable def kk (p : ℝ × ℝ) : ℝ := p.1 * ka p

theorem ka_smooth : ContDiff ℝ 2 ka := by unfold ka hh; fun_prop

theorem kk_smooth : ContDiff ℝ 2 kk := contDiff_fst.mul ka_smooth

theorem kk_dt (x t : ℝ) : fderiv ℝ kk (x, t) (0, 1) = x * fderiv ℝ ka (x, t) (0, 1) := by
  rw [← (hasDerivAt_snd kk_smooth x t).deriv]
  exact ((hasDerivAt_snd ka_smooth x t).const_mul x).deriv

theorem hasDerivAt_exp_neg (s : ℝ) : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-s)) s := by
  simpa using (hasDerivAt_neg s).exp

/-- The mixed derivative of the product of `E` and the prefactor. -/
theorem mixed_kk (hE : ContDiff ℝ 2 E) (p : ℝ × ℝ) : mixed (fun p => up kk p * E p) p = Real.exp (-p.1) * (-up (mixed kk) p * E p +
    up (fun q => fderiv ℝ ka q (0, 1)) p * fderiv ℝ E p (1, 0) - up (fun q => fderiv ℝ kk q (1, 0)) p * fderiv ℝ E p (0, 1) + up ka p * mixed E p) := by
  have e1 : ∀ s, deriv (fun t => up kk (s, t) * E (s, t)) p.2 = fderiv ℝ kk (Real.exp (-s), p.2) (0, 1) * E (s, p.2) +
      kk (Real.exp (-s), p.2) * fderiv ℝ E (s, p.2) (0, 1) := fun s =>
    ((hasDerivAt_snd kk_smooth (Real.exp (-s)) p.2).mul (hasDerivAt_snd hE s p.2)).deriv
  have h1 : HasDerivAt (fun s => fderiv ℝ kk (Real.exp (-s), p.2) (0, 1)) (mixed kk (Real.exp (-p.1), p.2) * -Real.exp (-p.1)) p.1 :=
    HasDerivAt.comp (h₂ := fun x => fderiv ℝ kk (x, p.2) (0, 1)) (h := fun s => Real.exp (-s)) p.1
      (hasDerivAt_fst kk_smooth (Real.exp (-p.1)) p.2) (hasDerivAt_exp_neg p.1)
  have h2 : HasDerivAt (fun s => kk (Real.exp (-s), p.2)) (fderiv ℝ kk (Real.exp (-p.1), p.2) (1, 0) * -Real.exp (-p.1)) p.1 :=
    HasDerivAt.comp (h₂ := fun x => kk (x, p.2)) (h := fun s => Real.exp (-s)) p.1
      (hasDerivAt_s kk_smooth (Real.exp (-p.1)) p.2) (hasDerivAt_exp_neg p.1)
  have h3 := (h1.mul (hasDerivAt_s hE p.1 p.2)).add (h2.mul (hasDerivAt_fst hE p.1 p.2))
  have e2 : mixed (fun p => up kk p * E p) p = deriv (fun s => deriv (fun t => up kk (s, t) * E (s, t)) p.2) p.1 := rfl
  rw [e2]
  simp only [e1]
  refine h3.deriv.trans ?_
  rw [kk_dt]
  simp only [up, Prod.mk.eta, show kk (Real.exp (-p.1), p.2) = Real.exp (-p.1) * ka (Real.exp (-p.1), p.2) from rfl]
  ring

/-- The potential times the prefactor is `x` times this function. -/
noncomputable def vk (lam c : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sin p.2 * (lam * c ^ 2 / 4 * ((1 - p.1 ^ 2) * p.1 * hh p ^ 2) + c ^ 4 / 8 * ((1 - p.1 ^ 4) * hh p ^ 2 * Real.cos p.2) + (1 - p.1 ^ 2) * p.1 ^ 3)

theorem potential_kk (lam c : ℝ) {p : ℝ × ℝ} (hp : p ∈ strip) : potential 0 (1 / 2) lam c p * up kk p = Real.exp (-p.1) * up (vk lam c) p := by
  have h3 := Real.exp_pos (-p.1)
  have h4 := hh_pos hp
  rw [potential_x _ _ hp]
  simp only [up, kk, ka, vk]
  generalize Real.exp (-p.1) = x at *
  field_simp
  ring

/-- **The estimate**: with the prefactor, `E` and its image are small in the graph norm, with a weight `x`. -/
theorem exists_err_bound (lam c : ℝ) : ∃ C, 0 ≤ C ∧ ∀ (E : ℝ × ℝ → ℝ) (b : ℝ → ℝ) (β : ℝ), Err E b β → ∀ p ∈ strip,
    |up kk p * E p| ≤ Real.exp (-p.1) * (C * (b p.2 + β)) ∧
      |stripL 0 (1 / 2) lam c (fun p => up kk p * E p) p| ≤ Real.exp (-p.1) * (C * (b p.2 + β)) := by
  obtain ⟨C₁, h1, c1⟩ := up_bound (mixed_continuous kk_smooth)
  obtain ⟨C₂, h2, c2⟩ := up_bound (contDiff_dt ka_smooth).continuous
  obtain ⟨C₃, h3, c3⟩ := up_bound (f := fun q => fderiv ℝ kk q (1, 0)) ((kk_smooth.continuous_fderiv (by norm_num)).clm_apply continuous_const)
  obtain ⟨C₄, h4, c4⟩ := up_bound ka_smooth.continuous
  obtain ⟨C₅, h5, c5⟩ := up_bound (f := vk lam c) (by unfold vk hh; fun_prop)
  refine ⟨2 * (C₁ + C₂ + C₃ + C₄) + C₅, by positivity, fun E b β h p hp => ?_⟩
  have hp' := strip_subset_closedStrip hp
  have hx := Real.exp_pos (-p.1)
  have hx1 : Real.exp (-p.1) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hp'.1)
  have hb := h.nonneg p.2
  have hβ := h.beta
  have d0 := h.val hp
  have d1 := h.ds hp
  have d2 : |fderiv ℝ E p (0, 1)| ≤ b p.2 := h.dt hp'.1 hp.2
  have d3 : |mixed E p| ≤ b p.2 := (h.bound p hp').trans (mul_le_of_le_one_left hb hx1)
  have m : ∀ {u v C B : ℝ}, |u| ≤ C → |v| ≤ B → |u * v| ≤ C * B := fun {u v C B} a1 a2 => by
    rw [abs_mul]; exact mul_le_mul a1 a2 (abs_nonneg _) ((abs_nonneg _).trans a1)
  have e1 := m (c1 p hp') d0
  have e2 := m (c2 p hp') d1
  have e3 := m (c3 p hp') d2
  have e4 := m (c4 p hp') d3
  have e5 := m (c5 p hp') d0
  have e6 := m (c4 p hp') d0
  have k1 := mul_nonneg h1 hb
  have k2 := mul_nonneg h2 hb
  have k3 := mul_nonneg h3 hb
  have k4 := mul_nonneg h4 hb
  have k5 := mul_nonneg h5 hb
  have l1 := mul_nonneg h1 hβ
  have l2 := mul_nonneg h2 hβ
  have l3 := mul_nonneg h3 hβ
  have l4 := mul_nonneg h4 hβ
  have l5 := mul_nonneg h5 hβ
  constructor
  · rw [show up kk p * E p = Real.exp (-p.1) * (up ka p * E p) by simp only [up, kk]; ring, abs_mul, abs_of_pos hx]
    refine mul_le_mul_of_nonneg_left (e6.trans ?_) hx.le
    linarith
  · have : stripL 0 (1 / 2) lam c (fun p => up kk p * E p) p = Real.exp (-p.1) * (2 * (-(up (mixed kk) p * E p) +
        up (fun q => fderiv ℝ ka q (0, 1)) p * fderiv ℝ E p (1, 0) - up (fun q => fderiv ℝ kk q (1, 0)) p * fderiv ℝ E p (0, 1) +
        up ka p * mixed E p) + up (vk lam c) p * E p) := by
      change 2 * mixed (fun p => up kk p * E p) p + potential 0 (1 / 2) lam c p * (up kk p * E p) = _
      rw [mixed_kk h.smooth, ← mul_assoc (potential _ _ _ _ _), potential_kk _ _ hp]
      ring
    rw [this, abs_mul, abs_of_pos hx]
    refine mul_le_mul_of_nonneg_left ?_ hx.le
    rw [abs_le] at *
    constructor <;> linarith [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2, e5.1, e5.2]

/-- The norm in `L²` from a bound with the weight `x`. -/
theorem norm_sq_le {u : H} {w : ℝ → ℝ} (hw : Continuous w) (h : ∀ᵐ p ∂volume.restrict strip, |u p| ≤ Real.exp (-p.1) * w p.2) :
    ‖u‖ ^ 2 ≤ 1 / 2 * ∫ t in Ioo 0 Real.pi, w t ^ 2 := by
  have e : ‖u‖ ^ 2 = ∫ p in strip, u p ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp [pow_two]
  have e2 := integral_slab le_rfl zero_le_one le_rfl two_pos fun t => w t ^ 2
  rw [slab_strip] at e2
  norm_num at e2
  rw [e, ← e2]
  have hi := integrable_up (f := fun p => w p.2 ^ 2) (by fun_prop)
  refine integral_mono_ae ((memLp_two_iff_integrable_sq (Lp.aestronglyMeasurable u)).1 (Lp.memLp u)) hi (h.mono fun p hp => ?_)
  beta_reduce
  rw [← sq_abs, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) hp 2

end HalfStrip.Trial
