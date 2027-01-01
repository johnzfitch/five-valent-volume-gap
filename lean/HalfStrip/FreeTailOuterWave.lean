/-
The outer part of a tail, 8: superpositions `H(U, v) = ∫ e^{ixU/2} h(x, v) dx` with `h` smooth of compact support in the plane: decay in `U`, uniformly in `v`, and
derivatives.
-/
import HalfStrip.FreeTailOuterWsym

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

/-- Smooth functions of compact support in the plane. -/
structure Sm (h : ℝ × ℝ → ℂ) : Prop where
  cd : ContDiff ℝ ∞ h
  cs : HasCompactSupport h

noncomputable def dx (h : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := fderiv ℝ h q (1, 0)
noncomputable def dv (h : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := fderiv ℝ h q (0, 1)

variable {h k : ℝ × ℝ → ℂ}

theorem Sm.dir (hh : Sm h) (w : ℝ × ℝ) : Sm fun q => fderiv ℝ h q w :=
  ⟨(hh.cd.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const, (hh.cs.fderiv (𝕜 := ℝ)).comp_left (g := fun L : ℝ × ℝ →L[ℝ] ℂ => L w) (by simp)⟩

theorem Sm.dx (hh : Sm h) : Sm (dx h) := hh.dir _
theorem Sm.dv (hh : Sm h) : Sm (dv h) := hh.dir _

theorem Sm.mul (hh : Sm h) {m : ℝ × ℝ → ℂ} (hm : ContDiff ℝ ∞ m) : Sm fun q => m q * h q := ⟨hm.mul hh.cd, hh.cs.mul_left⟩

theorem Sm.add (hh : Sm h) (hk : Sm k) : Sm fun q => h q + k q := ⟨hh.cd.add hk.cd, hh.cs.add hk.cs⟩

theorem Sm.neg (hh : Sm h) : Sm fun q => -h q := ⟨hh.cd.neg, hh.cs.neg⟩

theorem Sm.sub (hh : Sm h) (hk : Sm k) : Sm fun q => h q - k q := by simpa [sub_eq_add_neg] using hh.add hk.neg

theorem Sm.cont (hh : Sm h) : Continuous h := hh.cd.continuous

theorem Sm.box (hh : Sm h) : ∃ R, 0 ≤ R ∧ ∀ x v, R < |x| ∨ R < |v| → h (x, v) = 0 := by
  obtain ⟨R, hR⟩ := hh.cs.isCompact.isBounded.subset_closedBall 0
  refine ⟨max R 0, le_max_right _ _, fun x v hx => ?_⟩
  refine image_eq_zero_of_notMem_tsupport fun hh => ?_
  have := hR hh
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at this
  rcases hx with hx | hx
  · exact absurd (this.1.trans (le_max_left _ _)) (not_le.mpr hx)
  · exact absurd (this.2.trans (le_max_left _ _)) (not_le.mpr hx)

theorem Sm.bound (hh : Sm h) : ∃ C, 0 ≤ C ∧ ∀ q, ‖h q‖ ≤ C := by
  obtain ⟨C, hC⟩ := hh.cs.exists_bound_of_continuous hh.cont
  exact ⟨|C|, abs_nonneg _, fun q => (hC q).trans (le_abs_self _)⟩

theorem Sm.slice (hh : Sm h) (v : ℝ) : Bdd fun x => h (x, v) := by
  obtain ⟨R, _, hR⟩ := hh.box
  obtain ⟨C, _, hC⟩ := hh.bound
  exact ⟨(hh.cont.comp (by fun_prop)).measurable, ⟨C, fun x => hC _⟩, R, fun x hx => hR x v (Or.inl hx)⟩

theorem Sm.hasDerivAt_x (hh : Sm h) (x v : ℝ) : HasDerivAt (fun x => h (x, v)) (Outer.dx h (x, v)) x := by
  have h1 := (hh.cd.differentiable (by simp) (x, v)).hasFDerivAt
  exact h1.comp_hasDerivAt x ((hasDerivAt_id x).prodMk (hasDerivAt_const x v))

theorem Sm.hasDerivAt_v (hh : Sm h) (x v : ℝ) : HasDerivAt (fun v => h (x, v)) (Outer.dv h (x, v)) v := by
  have h1 := (hh.cd.differentiable (by simp) (x, v)).hasFDerivAt
  exact h1.comp_hasDerivAt v ((hasDerivAt_const v x).prodMk (hasDerivAt_id v))

/-- The superposition of the waves. -/
noncomputable def W (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : ℂ := wv (fun x => h (x, p.2)) p.1

theorem W_add (hh : Sm h) (hk : Sm k) (p : ℝ × ℝ) : W (fun q => h q + k q) p = W h p + W k p :=
  wv_add (hh.slice p.2).integrable (hk.slice p.2).integrable p.1

theorem W_sub (hh : Sm h) (hk : Sm k) (p : ℝ × ℝ) : W (fun q => h q - k q) p = W h p - W k p :=
  wv_sub (hh.slice p.2).integrable (hk.slice p.2).integrable p.1

theorem W_const_mul (a : ℂ) (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : W (fun q => a * h q) p = a * W h p := wv_const_mul a _ p.1

/-- A factor that depends on `v` only. -/
theorem W_mul_v (a : ℝ → ℂ) (h : ℝ × ℝ → ℂ) (p : ℝ × ℝ) : W (fun q => a q.2 * h q) p = a p.2 * W h p := wv_const_mul (a p.2) _ p.1

theorem W_dx (hh : Sm h) (p : ℝ × ℝ) : W (dx h) p = -(Complex.I * p.1 / 2) * W h p := by
  have e : deriv (fun x => h (x, p.2)) = fun x => dx h (x, p.2) := funext fun x => (hh.hasDerivAt_x x p.2).deriv
  have := wv_deriv (h := fun x => h (x, p.2)) (hh.slice p.2).integrable (fun x => (hh.hasDerivAt_x x p.2).differentiableAt)
    (by rw [e]; exact (hh.dx.slice p.2).integrable) p.1
  rw [e] at this; exact this

theorem W_bound (hh : Sm h) : ∃ C, 0 ≤ C ∧ ∀ p, ‖W h p‖ ≤ C := by
  obtain ⟨R, hR0, hR⟩ := hh.box
  obtain ⟨C, hC0, hC⟩ := hh.bound
  refine ⟨C * (2 * R), by positivity, fun p => (norm_wv_le _ _).trans ?_⟩
  have e : ∫ x, ‖h (x, p.2)‖ = ∫ x in Icc (-R) R, ‖h (x, p.2)‖ := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
    rw [hR x p.2 (Or.inl (not_le.mp fun hh => hx (abs_le.mp hh))), norm_zero]
  rw [e]
  have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (-R) R) (f := fun x => ‖h (x, p.2)‖) (C := C) (by simp) fun x _ => by simpa using hC (x, p.2)
  refine (le_abs_self _).trans (this.trans (le_of_eq ?_))
  rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring

theorem W_pow (n : ℕ) : ∀ {h : ℝ × ℝ → ℂ}, Sm h → ∃ C, 0 ≤ C ∧ ∀ p, |p.1| ^ n * ‖W h p‖ ≤ C := by
  induction n with
  | zero => intro h hh; obtain ⟨C, hC, h1⟩ := W_bound hh; exact ⟨C, hC, fun p => by simpa using h1 p⟩
  | succ n ih =>
    intro h hh
    obtain ⟨C, hC, h1⟩ := ih hh.dx
    refine ⟨2 * C, by positivity, fun p => ?_⟩
    have := h1 p
    rw [W_dx hh, norm_mul, norm_neg, norm_div, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs] at this
    norm_num at this
    calc _ = 2 * (|p.1| ^ n * (|p.1| / 2 * ‖W h p‖)) := by ring
      _ ≤ _ := by linarith

/-- The decay in `U`. -/
theorem W_decay (hh : Sm h) : ∃ C, 0 ≤ C ∧ ∀ p, ‖W h p‖ ≤ C * ((1 + p.1 ^ 2) ^ 3)⁻¹ := by
  obtain ⟨C, hC, h1⟩ := W_bound hh
  obtain ⟨D, hD, h2⟩ := W_pow 6 hh
  refine ⟨4 * (C + D), by positivity, fun p => ?_⟩
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  have h3 := h1 p
  have h4 := h2 p
  have e : |p.1| ^ 6 = (p.1 ^ 2) ^ 3 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, sq_abs]
  rw [e] at h4
  have h5 : (1 + p.1 ^ 2) ^ 3 ≤ 4 * (1 + (p.1 ^ 2) ^ 3) := by
    have := sq_nonneg p.1
    nlinarith [mul_nonneg (show 0 ≤ 1 + p.1 ^ 2 by positivity) (sq_nonneg (1 - p.1 ^ 2))]
  calc _ ≤ ‖W h p‖ * (4 * (1 + (p.1 ^ 2) ^ 3)) := by gcongr
    _ = 4 * (‖W h p‖ + (p.1 ^ 2) ^ 3 * ‖W h p‖) := by ring
    _ ≤ _ := by linarith

theorem continuous_W (hh : Sm h) : Continuous (W h) := by
  obtain ⟨R, hR0, hR⟩ := hh.box
  obtain ⟨C, hC0, hC⟩ := hh.bound
  have hc := hh.cont
  refine continuous_of_dominated (bound := (Icc (-R) R).indicator fun _ => C) (fun p => (wv_integrand (hh.slice p.2).integrable p.1).1)
    (fun p => ae_of_all _ fun x => ?_) ((integrable_indicator_iff measurableSet_Icc).mpr (by simp)) (ae_of_all _ fun x => by fun_prop)
  rw [norm_mul, norm_wexp, one_mul]
  by_cases hx : x ∈ Icc (-R) R
  · rw [indicator_of_mem hx]; exact hC _
  · rw [indicator_of_notMem hx]; change ‖h (x, p.2)‖ ≤ 0
    rw [hR x p.2 (Or.inl (not_le.mp fun hh => hx (abs_le.mp hh))), norm_zero]

/-- The symbol of `∂_U`. -/
noncomputable def mU (h : ℝ × ℝ → ℂ) (q : ℝ × ℝ) : ℂ := Complex.I * q.1 / 2 * h q

theorem contDiff_fst' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
theorem contDiff_snd' : ContDiff ℝ ∞ fun q : ℝ × ℝ => (q.2 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_snd

theorem Sm.mU (hh : Sm h) : Sm (mU h) := hh.mul ((contDiff_const.mul contDiff_fst').div_const 2)

theorem W_hasDerivAt_U (hh : Sm h) (U v : ℝ) : HasDerivAt (fun U => W h (U, v)) (W (mU h) (U, v)) U :=
  hasDerivAt_wv (hh.slice v).integrable ((hh.slice v).mul (m := fun x => (x : ℂ)) Complex.continuous_ofReal).integrable U

theorem W_hasDerivAt_v (hh : Sm h) (U v : ℝ) : HasDerivAt (fun v => W h (U, v)) (W (dv h) (U, v)) v := by
  obtain ⟨R, hR0, hR⟩ := hh.dv.box
  obtain ⟨C, hC0, hC⟩ := hh.dv.bound
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun (v x : ℝ) => Complex.exp (Complex.I * x * U / 2) * h (x, v))
    (F' := fun (v x : ℝ) => Complex.exp (Complex.I * x * U / 2) * dv h (x, v)) (bound := (Icc (-R) R).indicator fun _ => C)
    (s := univ) univ_mem (Eventually.of_forall fun v => (wv_integrand (hh.slice v).integrable U).1) (wv_integrand (hh.slice v).integrable U)
    (wv_integrand (hh.dv.slice v).integrable U).1 ?_ ((integrable_indicator_iff measurableSet_Icc).mpr (by simp)) ?_).2
  · refine ae_of_all _ fun x w _ => ?_
    rw [norm_mul, norm_wexp, one_mul]
    by_cases hx : x ∈ Icc (-R) R
    · rw [indicator_of_mem hx]; exact hC _
    · rw [indicator_of_notMem hx, hR x w (Or.inl (not_le.mp fun hh => hx (abs_le.mp hh))), norm_zero]
  · exact ae_of_all _ fun x w _ => (hh.hasDerivAt_v x w).const_mul _

end HalfStrip.FreeTail.Outer
