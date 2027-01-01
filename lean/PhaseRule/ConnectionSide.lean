/-
Tools for `connection`: the mean that normalizes a solution with a multiplier, and the projection of an unperturbed solution on the
solutions with the given multiplier of a perturbed equation.
-/
import PhaseRule.ConnectionOde

namespace PhaseRule.Connection

open Complex Filter Topology Set intervalIntegral

/-- The period. -/
noncomputable def per : ℂ := 2 * Real.pi * I

theorem per_re : per.re = 0 := by simp [per]

theorem norm_per : ‖per‖ = 2 * Real.pi := by simp [per, abs_of_pos Real.pi_pos]

theorem per_mem {w : ℂ} (hw : w ∈ RH) : w + per ∈ RH := trans_mem per_re.ge hw

theorem mult_deriv {μ : ℂ} {f : ℂ → ℂ} (h : HasMultiplier μ f) {w : ℂ} (hw : w ∈ RH) : deriv f (w + per) = μ * deriv f w := by
  rw [← deriv_smul f μ w, ← deriv_comp_add_const f per w]
  exact deriv_eqOn (fun z hz => h z hz) hw

theorem mult_smul {μ : ℂ} {f : ℂ → ℂ} (h : HasMultiplier μ f) (a : ℂ) : HasMultiplier μ fun w => a * f w := fun w hw => by
  have := h w hw
  simp only [this]; ring

/-- The point `s + i t`. -/
noncomputable def pt (s t : ℝ) : ℂ := s + t * I

theorem pt_mem {s : ℝ} (hs : 0 < s) (t : ℝ) : pt s t ∈ RH := by
  show 0 < (pt s t).re
  simpa [pt] using hs

theorem pt_seg {s t : ℝ} (ht : t ∈ Icc 0 (2 * Real.pi)) : pt s t ∈ segment ℝ (s : ℂ) (s + per) := by
  have hπ := Real.pi_pos
  rw [segment_eq_image']
  refine ⟨t / (2 * Real.pi), ⟨by have := ht.1; positivity, by rw [div_le_one (by positivity)]; exact ht.2⟩, ?_⟩
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hπ.ne'
  simp only [pt, per, real_smul]
  push_cast
  field_simp
  ring

/-- The mean of `e^(-z w / 2) f(w)` over a period on the line `Re w = s`. -/
noncomputable def mean (z : ℂ) (f : ℂ → ℂ) (s : ℝ) : ℂ := (2 * Real.pi : ℂ)⁻¹ * ∫ t in (0 : ℝ)..2 * Real.pi, exp (-(z / 2) * pt s t) * f (pt s t)

theorem mean_smul (z : ℂ) (f : ℂ → ℂ) (s : ℝ) (a : ℂ) : mean z (fun w => a * f w) s = a * mean z f s := by
  have h : (fun t : ℝ => exp (-(z / 2) * pt s t) * (a * f (pt s t))) = fun t : ℝ => a * (exp (-(z / 2) * pt s t) * f (pt s t)) := by
    funext t; ring
  simp only [mean]
  rw [h, intervalIntegral.integral_const_mul]
  ring

theorem weight_diff {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (z : ℂ) : DifferentiableOn ℂ (fun w => exp (-(z / 2) * w) * f w) RH :=
  (by fun_prop : Differentiable ℂ fun w => exp (-(z / 2) * w)).differentiableOn.mul hf

/-- The mean does not depend on the line. -/
theorem mean_indep {z : ℂ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (h : HasMultiplier (exp (Real.pi * I * z)) f) {s s' : ℝ} (hs : 0 < s)
    (hs' : 0 < s') : mean z f s = mean z f s' := by
  set G : ℂ → ℂ := fun w => exp (-(z / 2) * w) * f w with hG
  have hd : DifferentiableOn ℂ G RH := weight_diff hf z
  have hp : ∀ w ∈ RH, G (w + per) = G w := by
    intro w hw
    have h1 : f (w + per) = _ := h w hw
    simp only [hG]
    rw [h1, ← mul_assoc, ← exp_add]
    congr 2
    unfold per; ring
  have h1 := integral_boundary_rect_eq_zero_of_differentiableOn G (s : ℂ) (s' + per) (hd.mono fun w hw => by
    have h2 := hw.1
    simp only [mem_preimage, ofReal_re, add_re, per_re, add_zero] at h2
    exact lt_of_lt_of_le (lt_min hs hs') h2.1)
  have e1 : (s' + per).im = 2 * Real.pi := by simp [per]
  have e2 : (s' + per).re = s' := by simp [per]
  rw [e1, e2] at h1
  simp only [ofReal_re, ofReal_im, ofReal_zero, zero_mul, add_zero] at h1
  have h3 : ∫ x in s..s', G (x + ((2 * Real.pi : ℝ) : ℂ) * I) = ∫ x in s..s', G x := by
    refine integral_congr fun x hx => ?_
    have hx' : (x : ℂ) ∈ RH := by
      show 0 < (x : ℂ).re
      rw [ofReal_re]; exact lt_of_lt_of_le (lt_min hs hs') hx.1
    have := hp x hx'
    simp only [per] at this
    push_cast
    exact this
  rw [h3, sub_self, zero_add, ← smul_sub, smul_eq_zero, or_iff_right I_ne_zero, sub_eq_zero] at h1
  unfold mean
  exact congrArg _ h1.symm

theorem mean_sub_le {z z₀ : ℂ} {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f RH) (hg : DifferentiableOn ℂ g RH) {s : ℝ} (hs : 0 < s) {r : ℝ}
    (h : ∀ t ∈ Icc 0 (2 * Real.pi), ‖exp (-(z / 2) * pt s t) * f (pt s t) - exp (-(z₀ / 2) * pt s t) * g (pt s t)‖ ≤ r) :
    ‖mean z f s - mean z₀ g s‖ ≤ r := by
  have hπ := Real.pi_pos
  have hc : ∀ {f : ℂ → ℂ} (z : ℂ), DifferentiableOn ℂ f RH → IntervalIntegrable (fun t => exp (-(z / 2) * pt s t) * f (pt s t)) MeasureTheory.volume 0 (2 * Real.pi) :=
    fun {f} z hf => by
      refine Continuous.intervalIntegrable ?_ _ _
      exact (weight_diff hf z).continuousOn.comp_continuous (by unfold pt; fun_prop) fun t => pt_mem hs t
  unfold mean
  rw [← mul_sub, ← integral_sub (hc z hf) (hc z₀ hg), norm_mul]
  have h1 := norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi) (C := r) fun t ht => h t (by
    rw [uIoc_of_le (by positivity)] at ht; exact ⟨ht.1.le, ht.2⟩)
  rw [sub_zero, abs_of_pos (by positivity)] at h1
  have h2 : ‖(2 * Real.pi : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by simp [abs_of_pos hπ]
  rw [h2]
  calc _ ≤ (2 * Real.pi)⁻¹ * (r * (2 * Real.pi)) := by gcongr
    _ = r := by field_simp

/-- A Lipschitz bound for the exponential. -/
theorem exp_lip {a b : ℂ} {R : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ R) : ‖exp a - exp b‖ ≤ Real.exp R * ‖a - b‖ := by
  refine (convex_closedBall (0 : ℂ) R).norm_image_sub_le_of_norm_deriv_le (f := exp) (fun x _ => differentiableAt_exp) (fun x hx => ?_)
    (by simpa using hb) (by simpa using ha)
  rw [Complex.deriv_exp]
  exact (norm_exp_le_exp_norm x).trans (Real.exp_le_exp.2 (by simpa using hx))

/-- Two nonzero solutions with different multipliers are independent. -/
theorem wronskian_ne_zero {q f g : ℂ → ℂ} (hq : DifferentiableOn ℂ q RH) (hf : Sol q f) (hg : Sol q g) {μ ν : ℂ} (hμ : HasMultiplier μ f)
    (hν : HasMultiplier ν g) (hne : μ ≠ ν) {w : ℂ} (hw : w ∈ RH) (hf0 : (f w, deriv f w) ≠ 0) (hg0 : (g w, deriv g w) ≠ 0) :
    f w * deriv g w - deriv f w * g w ≠ 0 := by
  intro h
  obtain ⟨c, h1, h2⟩ : ∃ c, g w = c * f w ∧ deriv g w = c * deriv f w := by
    by_cases h0 : f w = 0
    · have h3 : deriv f w ≠ 0 := fun h3 => hf0 (by rw [h0, h3]; rfl)
      refine ⟨deriv g w / deriv f w, ?_, by field_simp⟩
      rw [h0, mul_zero]
      simpa [h0, h3] using h
    · refine ⟨g w / f w, by field_simp, ?_⟩
      field_simp
      linear_combination h
  have hE := Sol.unique hq hg (hf.smul c) hw h1 (by rw [deriv_smul, h2])
  have hz : ∀ z ∈ RH, g z = 0 := fun z hz => by
    have h3 := hν z hz
    have h4 : f (z + per) = μ * f z := hμ z hz
    have h5 : g (z + per) = c * f (z + per) := hE (per_mem hz)
    have h6 : g z = c * f z := hE hz
    change g (z + per) = _ at h3
    have : (μ - ν) * g z = 0 := by rw [sub_mul, ← h3, h5, h4, h6]; ring
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hne)
  refine hg0 ?_
  rw [hz w hw, show deriv g w = 0 by rw [deriv_eqOn (g := fun _ => 0) hz hw]; simp]; rfl

/-- The multiplier `e^{πiz}`. -/
noncomputable def mu (z : ℂ) : ℂ := exp (Real.pi * I * z)

theorem mu_ne_zero (z : ℂ) : mu z ≠ 0 := exp_ne_zero _

theorem norm_mu_le {z : ℂ} {Z : ℝ} (hz : ‖z‖ ≤ Z) : ‖mu z‖ ≤ Real.exp (Real.pi * Z) := by
  refine (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 ?_)
  rw [norm_mul]; simp only [norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  gcongr

theorem mu_lip {z z₀ : ℂ} {Z : ℝ} (hz : ‖z‖ ≤ Z) (hz₀ : ‖z₀‖ ≤ Z) : ‖mu z - mu z₀‖ ≤ Real.exp (Real.pi * Z) * (Real.pi * ‖z - z₀‖) := by
  have h : ∀ z : ℂ, ‖(Real.pi : ℂ) * I * z‖ = Real.pi * ‖z‖ := fun z => by simp [abs_of_pos Real.pi_pos]
  have := exp_lip (a := Real.pi * I * z) (b := Real.pi * I * z₀) (R := Real.pi * Z) (by rw [h]; gcongr) (by rw [h]; gcongr)
  rwa [← mul_sub, h] at this

/-- The projection of a solution of a nearby equation on the solutions with a given multiplier, at the starting point. -/
theorem project {q q' f g f₀ : ℂ → ℂ} {μ ν μ₀ : ℂ} (hq : DifferentiableOn ℂ q RH) (hf : Sol q f) (hg : Sol q g) (hf₀ : Sol q' f₀) (hμ : HasMultiplier μ f)
    (hν : HasMultiplier ν g) (hμ₀ : HasMultiplier μ₀ f₀) (hne : μ ≠ ν) {s : ℝ} (hs : 0 < s) (hf0 : (f s, deriv f s) ≠ 0) (hg0 : (g s, deriv g s) ≠ 0)
    {M δ : ℝ} (hM : 0 ≤ M) (hδ : 0 ≤ δ) (hqM : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q w‖ ≤ M) (hqM' : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q' w‖ ≤ M)
    (hd : ∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q w - q' w‖ ≤ δ) :
    ∃ a : ℂ, dat (fun w => a * f w - f₀ w) s ≤ (gc (2 * Real.pi) M ^ 2 * δ + ‖μ - μ₀‖) * dat f₀ s / ‖μ - ν‖ := by
  have hsm : (s : ℂ) ∈ RH := by simpa [pt] using pt_mem hs 0
  obtain ⟨y, hy, hy0, hy1⟩ := exists_sol hq hsm (f₀ s) (deriv f₀ s)
  obtain ⟨a, b, hab⟩ := ode_combination isOpen_RH convex_RH.isPreconnected hq hf.1 hg.1 hy.1 hf.2 hg.2 hy.2 hsm
    (wronskian_ne_zero hq hf hg hμ hν hne hsm hf0 hg0)
  have hab' : EqOn y (fun w => a * f w + b * g w) RH := hab
  have hsub : μ - ν ≠ 0 := sub_ne_zero.2 hne
  have e0 : f₀ s = a * f s + b * g s := by rw [← hy0]; exact hab _ hsm
  have e1 : deriv f₀ s = a * deriv f s + b * deriv g s := by rw [← hy1, deriv_eqOn hab' hsm, deriv_comb hf.1 hg.1 a b hsm]
  have e2 : y (s + per) = a * (μ * f s) + b * (ν * g s) := by
    rw [hab _ (per_mem hsm), ← hμ _ hsm, ← hν _ hsm]; rfl
  have e3 : deriv y (s + per) = a * (μ * deriv f s) + b * (ν * deriv g s) := by
    rw [deriv_eqOn hab' (per_mem hsm), deriv_comb hf.1 hg.1 a b (per_mem hsm), mult_deriv hμ hsm, mult_deriv hν hsm]
  have h1 := sol_diff hy hf₀ hsm (per_mem hsm) hM hδ hqM hqM' hd (right_mem_segment ℝ _ _)
  have hz : dat (fun w => y w - f₀ w) s = 0 := by
    unfold dat
    rw [deriv_sub' hy.1 hf₀.1 hsm]; simp [hy0, hy1]
  rw [hz, zero_add, add_sub_cancel_left, norm_per] at h1
  have hA := dat_nonneg f₀ s
  have k0 := (norm_le_dat _ _).trans h1
  have k1 := (norm_deriv_le_dat _ _).trans h1
  rw [deriv_sub' hy.1 hf₀.1 (per_mem hsm), mult_deriv hμ₀ hsm] at k1
  have hm0 : f₀ (s + per) = μ₀ * f₀ s := hμ₀ _ hsm
  simp only [hm0] at k0
  have hp : 0 < ‖μ - ν‖ := norm_pos_iff.2 hsub
  have fin : ∀ u v : ℂ, ‖u - μ₀ * v‖ ≤ gc (2 * Real.pi) M ^ 2 * (δ * dat f₀ s) → ‖v‖ ≤ dat f₀ s →
      ‖(u - ν * v) / (μ - ν) - v‖ ≤ (gc (2 * Real.pi) M ^ 2 * δ + ‖μ - μ₀‖) * dat f₀ s / ‖μ - ν‖ := by
    intro u v hu hv
    have : (u - ν * v) / (μ - ν) - v = ((u - μ₀ * v) - (μ - μ₀) * v) / (μ - ν) := by field_simp; ring
    rw [this, norm_div]
    gcongr
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, add_mul]
    gcongr
    linarith
  refine ⟨a, dat_le ?_ ?_⟩
  · have := fin _ _ k0 (norm_le_dat f₀ s)
    have e : (y (s + per) - ν * f₀ s) / (μ - ν) = a * f s := by rw [e2, e0]; field_simp; ring
    rwa [e] at this
  · have := fin _ _ k1 (norm_deriv_le_dat f₀ s)
    have e : (deriv y (s + per) - ν * deriv f₀ s) / (μ - ν) = a * deriv f s := by rw [e3, e1]; field_simp; ring
    rwa [e, ← deriv_smul, ← deriv_sub' (hf.smul a).1 hf₀.1 hsm] at this

/-- **The side lemma**: a multiple of the solution `f` with the multiplier `e^{πiz}` is close to the solution `f₀` of a nearby equation, and so is its mean. -/
theorem side {s : ℝ} (hs : 0 < s) (Z : ℝ) {M : ℝ} (hM : 0 ≤ M) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (q q' f g f₀ : ℂ → ℂ) (z z₀ : ℂ) (δ : ℝ), ‖z‖ ≤ Z → ‖z₀‖ ≤ Z →
    ‖z - z₀‖ ≤ δ → DifferentiableOn ℂ q RH → Sol q f → Sol q g → Sol q' f₀ → HasMultiplier (mu z) f → HasMultiplier (mu (-z)) g →
    HasMultiplier (mu z₀) f₀ → mu z ≠ mu (-z) → (f s, deriv f s) ≠ 0 → (g s, deriv g s) ≠ 0 →
    (∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q w‖ ≤ M) → (∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q' w‖ ≤ M) →
    (∀ w ∈ segment ℝ (s : ℂ) (s + per), ‖q w - q' w‖ ≤ δ) →
    ∃ a : ℂ, dat (fun w => a * f w - f₀ w) s ≤ C * (δ * dat f₀ s / ‖mu z - mu (-z)‖) ∧
      ‖a * mean z f s - mean z₀ f₀ s‖ ≤ C * (δ * dat f₀ s / ‖mu z - mu (-z)‖) := by
  have hπ := Real.pi_pos
  set G := gc (2 * Real.pi) M with hG
  have hG1 : 1 ≤ G := one_le_gc (by positivity) hM
  set E := Real.exp (Real.pi * Z) with hE
  have hE0 : 0 < E := Real.exp_pos _
  set C₁ := G ^ 2 + E * Real.pi with hC₁
  have hC₁0 : 0 ≤ C₁ := by positivity
  set W := s + 2 * Real.pi with hW
  have hW0 : 0 < W := by positivity
  set F := Real.exp (Z / 2 * W) with hF
  have hF0 : 0 < F := Real.exp_pos _
  -- the bound along the whole segment is `C₂ δ A / |μ - ν|`
  set C₂ := G ^ 2 * (C₁ + 2 * E) with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨C₁ + (F * C₂ + F * (W / 2) * G * (2 * E)), by positivity, ?_⟩
  intro q q' f g f₀ z z₀ δ hz hz₀ hzz hq hf hg hf₀ hμ hν hμ₀ hne hf0 hg0 hqM hqM' hd
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hzz
  have hsm : (s : ℂ) ∈ RH := by simpa [pt] using pt_mem hs 0
  obtain ⟨a, ha⟩ := project hq hf hg hf₀ hμ hν hμ₀ hne hs hf0 hg0 hM hδ hqM hqM' hd
  have hA := dat_nonneg f₀ s
  set A := dat f₀ s
  have hp : 0 < ‖mu z - mu (-z)‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set θ := δ * A / ‖mu z - mu (-z)‖ with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hden : δ * A ≤ 2 * E * θ := by
    have h1 : ‖mu z - mu (-z)‖ ≤ 2 * E := by
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_mu_le hz, norm_mu_le (z := -z) (Z := Z) (by rwa [norm_neg])]
    have h2 : δ * A = ‖mu z - mu (-z)‖ * θ := by rw [hθ]; field_simp
    rw [h2]; gcongr
  have ha' : dat (fun w => a * f w - f₀ w) s ≤ C₁ * θ := by
    refine ha.trans ?_
    rw [hθ, ← mul_div_assoc]
    gcongr ?_ / _
    have h1 : ‖mu z - mu z₀‖ ≤ E * Real.pi * δ := by
      refine (mu_lip hz hz₀).trans ?_
      rw [mul_assoc]; gcongr
    calc _ ≤ (G ^ 2 * δ + E * Real.pi * δ) * A := by gcongr
      _ = _ := by ring
  refine ⟨a, ha'.trans ?_, ?_⟩
  · rw [add_mul]
    have : 0 ≤ (F * C₂ + F * (W / 2) * G * (2 * E)) * θ := by positivity
    linarith
  · have hseg : ∀ t ∈ Icc 0 (2 * Real.pi), ‖a * f (pt s t) - f₀ (pt s t)‖ ≤ C₂ * θ := fun t ht => by
      have h1 := sol_diff (hf.smul a) hf₀ hsm (per_mem hsm) hM hδ hqM hqM' hd (pt_seg ht)
      rw [add_sub_cancel_left, norm_per, ← hG] at h1
      refine ((norm_le_dat (fun w => a * f w - f₀ w) _).trans h1).trans ?_
      rw [hC₂, mul_assoc]
      gcongr
      rw [add_mul]
      exact add_le_add ha' hden
    have hseg₀ : ∀ t ∈ Icc 0 (2 * Real.pi), ‖f₀ (pt s t)‖ ≤ G * A := fun t ht => by
      have h1 := sol_bound hf₀ hsm (per_mem hsm) hM hqM' (pt_seg ht)
      rw [add_sub_cancel_left, norm_per, ← hG] at h1
      exact (norm_le_dat _ _).trans h1
    have hpt : ∀ t ∈ Icc 0 (2 * Real.pi), ‖pt s t‖ ≤ W := fun t ht => by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_I, mul_one, norm_real, norm_real, Real.norm_of_nonneg hs.le, Real.norm_of_nonneg ht.1]
      linarith [ht.2]
    have hex : ∀ z : ℂ, ‖z‖ ≤ Z → ∀ t ∈ Icc 0 (2 * Real.pi), ‖-(z / 2) * pt s t‖ ≤ Z / 2 * W := fun z hz t ht => by
      rw [norm_mul, norm_neg, norm_div, Complex.norm_two]
      have := hpt t ht
      have := norm_nonneg z
      gcongr
      linarith
    rw [← mean_smul]
    have hmain : ∀ t ∈ Icc 0 (2 * Real.pi), ‖exp (-(z / 2) * pt s t) * (a * f (pt s t)) - exp (-(z₀ / 2) * pt s t) * f₀ (pt s t)‖ ≤
        (F * C₂ + F * (W / 2) * G * (2 * E)) * θ := by
      intro t ht
      rw [show exp (-(z / 2) * pt s t) * (a * f (pt s t)) - exp (-(z₀ / 2) * pt s t) * f₀ (pt s t) = exp (-(z / 2) * pt s t) * (a * f (pt s t) - f₀ (pt s t)) +
        (exp (-(z / 2) * pt s t) - exp (-(z₀ / 2) * pt s t)) * f₀ (pt s t) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, add_mul]
      have h1 : ‖exp (-(z / 2) * pt s t)‖ ≤ F := (norm_exp_le_exp_norm _).trans (Real.exp_le_exp.2 (hex z hz t ht))
      have h2 : ‖exp (-(z / 2) * pt s t) - exp (-(z₀ / 2) * pt s t)‖ ≤ F * (W / 2) * δ := by
        refine (exp_lip (hex z hz t ht) (hex z₀ hz₀ t ht)).trans ?_
        rw [show -(z / 2) * pt s t - -(z₀ / 2) * pt s t = -((z - z₀) / 2) * pt s t by ring, norm_mul, norm_neg, norm_div, Complex.norm_two, mul_assoc F]
        have := hpt t ht
        refine mul_le_mul_of_nonneg_left ?_ hF0.le
        calc ‖z - z₀‖ / 2 * ‖pt s t‖ ≤ δ / 2 * W := by gcongr
          _ = _ := by ring
      refine add_le_add ?_ ?_
      · rw [mul_assoc]; exact mul_le_mul h1 (hseg t ht) (norm_nonneg _) hF0.le
      · calc _ ≤ F * (W / 2) * δ * (G * A) := mul_le_mul h2 (hseg₀ t ht) (norm_nonneg _) (by positivity)
          _ = F * (W / 2) * G * (δ * A) := by ring
          _ ≤ F * (W / 2) * G * (2 * E * θ) := by gcongr
          _ = _ := by ring
    refine (mean_sub_le (hf.smul a).1 hf₀.1 hs hmain).trans ?_
    have : 0 ≤ C₁ * θ := by positivity
    linarith

end PhaseRule.Connection
