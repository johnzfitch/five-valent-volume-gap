/-
The class `D` of the smooth functions all of whose derivatives are `O(1 / √cosh x)`, as a real vector space, with the operators `d/dx` and
`tanh x`. See section 1 of `CORNER.md`.
-/
import Mathlib

namespace HalfStrip.BoundStates

open MeasureTheory Set
open scoped ContDiff

/-- The weight `1 / √cosh x`. -/
noncomputable def w (x : ℝ) : ℝ := (√(Real.cosh x))⁻¹

theorem w_pos (x : ℝ) : 0 < w x := inv_pos.2 (Real.sqrt_pos.2 (Real.cosh_pos x))

theorem w_mul_w (x : ℝ) : w x * w x = (Real.cosh x)⁻¹ := by
  rw [w, ← mul_inv, Real.mul_self_sqrt (Real.cosh_pos x).le]

theorem continuous_w : Continuous w :=
  (Real.continuous_sqrt.comp Real.continuous_cosh).inv₀ fun x => (Real.sqrt_pos.2 (Real.cosh_pos x)).ne'

/-- `n` derivatives of the smooth function `f` are `O(w)`. -/
def Dn : ℕ → (ℝ → ℝ) → Prop
  | 0, f => ContDiff ℝ ∞ f ∧ ∃ C, ∀ x, |f x| ≤ C * w x
  | n + 1, f => (ContDiff ℝ ∞ f ∧ ∃ C, ∀ x, |f x| ≤ C * w x) ∧ Dn n (deriv f)

theorem Dn.zero {n : ℕ} {f : ℝ → ℝ} (h : Dn n f) : Dn 0 f := by
  cases n with
  | zero => exact h
  | succ n => exact h.1

theorem Dn.pred {n : ℕ} : ∀ {f : ℝ → ℝ}, Dn (n + 1) f → Dn n f := by
  induction n with
  | zero => exact fun h => h.1
  | succ n ih => exact fun h => ⟨h.1, ih h.2⟩

theorem Dn.add {n : ℕ} : ∀ {f g : ℝ → ℝ}, Dn n f → Dn n g → Dn n (f + g) := by
  have h0 : ∀ {f g : ℝ → ℝ}, Dn 0 f → Dn 0 g → Dn 0 (f + g) := by
    rintro f g ⟨hf, C, hC⟩ ⟨hg, C', hC'⟩
    exact ⟨hf.add hg, C + C', fun x => (abs_add_le _ _).trans (by linarith [hC x, hC' x])⟩
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro f g hf hg
    refine ⟨h0 hf.1 hg.1, ?_⟩
    have : deriv (f + g) = deriv f + deriv g := funext fun x =>
      deriv_add (hf.1.1.differentiable (by simp) x) (hg.1.1.differentiable (by simp) x)
    rw [this]
    exact ih hf.2 hg.2

theorem Dn.smul {n : ℕ} (c : ℝ) : ∀ {f : ℝ → ℝ}, Dn n f → Dn n (c • f) := by
  have h0 : ∀ {f : ℝ → ℝ}, Dn 0 f → Dn 0 (c • f) := by
    rintro f ⟨hf, C, hC⟩
    refine ⟨hf.const_smul c, |c| * C, fun x => ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro f hf
    refine ⟨h0 hf.1, ?_⟩
    have : deriv (c • f) = c • deriv f := funext fun x => deriv_const_smul c (hf.1.1.differentiable (by simp) x)
    rw [this]
    exact ih hf.2

/-! ### The function `tanh` -/

theorem contDiff_tanh : ContDiff ℝ ∞ Real.tanh := by
  have : Real.tanh = fun x => Real.sinh x / Real.cosh x := funext Real.tanh_eq_sinh_div_cosh
  rw [this]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun x => (Real.cosh_pos x).ne'

theorem one_sub_tanh_sq (x : ℝ) : 1 - Real.tanh x * Real.tanh x = 1 / Real.cosh x ^ 2 := by
  have := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp
  linarith [Real.cosh_sq x]

theorem hasDerivAt_tanh' (x : ℝ) : HasDerivAt Real.tanh (1 - Real.tanh x * Real.tanh x) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have e : Real.tanh = Real.sinh / Real.cosh := funext Real.tanh_eq_sinh_div_cosh
  rw [← e] at h
  convert h using 1
  have := (Real.cosh_pos x).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

theorem deriv_tanh_mul {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    deriv (Real.tanh * f) = f + ((-1 : ℝ) • (Real.tanh * (Real.tanh * f)) + Real.tanh * deriv f) := by
  funext x
  have h := (hasDerivAt_tanh' x).mul (hf.differentiable (by simp) x).hasDerivAt
  rw [h.deriv]
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem Dn.tanh_mul {n : ℕ} : ∀ {f : ℝ → ℝ}, Dn n f → Dn n (Real.tanh * f) := by
  have h0 : ∀ {f : ℝ → ℝ}, Dn 0 f → Dn 0 (Real.tanh * f) := by
    rintro f ⟨hf, C, hC⟩
    refine ⟨contDiff_tanh.mul hf, C, fun x => ?_⟩
    rw [Pi.mul_apply, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_tanh_lt_one x).le).trans (hC x)
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro f hf
    refine ⟨h0 hf.1, ?_⟩
    rw [deriv_tanh_mul hf.1.1]
    exact hf.pred.add (((ih (ih hf.pred)).smul _).add (ih hf.2))

/-! ### The space -/

/-- The smooth functions all of whose derivatives are `O(1 / √cosh x)`. -/
def D : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ∀ n, Dn n f}
  add_mem' hf hg n := (hf n).add (hg n)
  zero_mem' n := by
    have h : Dn n (0 : ℝ → ℝ) := by
      induction n with
      | zero => exact ⟨contDiff_const, 0, fun x => by simp⟩
      | succ n ih => exact ⟨⟨contDiff_const, 0, fun x => by simp⟩, by simpa using ih⟩
    exact h
  smul_mem' c _ hf n := (hf n).smul c

theorem D.contDiff (f : D) : ContDiff ℝ ∞ (f : ℝ → ℝ) := (f.2 0).1

theorem D.differentiable (f : D) : Differentiable ℝ (f : ℝ → ℝ) := (D.contDiff f).differentiable (by simp)

theorem D.bound (f : D) : ∃ C, ∀ x, |(f : ℝ → ℝ) x| ≤ C * w x := (f.2 0).2

/-- The derivative. -/
noncomputable def dd : D →ₗ[ℝ] D where
  toFun f := ⟨deriv f, fun n => (f.2 (n + 1)).2⟩
  map_add' f g := Subtype.ext (funext fun x => deriv_add ((D.differentiable f) x) ((D.differentiable g) x))
  map_smul' c f := Subtype.ext (funext fun x => deriv_const_smul c ((D.differentiable f) x))

/-- Multiplication by `tanh x`. -/
noncomputable def tt : D →ₗ[ℝ] D where
  toFun f := ⟨Real.tanh * (f : ℝ → ℝ), fun n => (f.2 n).tanh_mul⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' _ _ := Subtype.ext (mul_smul_comm _ _ _)

theorem dd_tt (f : D) : dd (tt f) = f - tt (tt f) + tt (dd f) := by
  apply Subtype.ext
  change deriv (Real.tanh * (f : ℝ → ℝ)) = _
  rw [deriv_tanh_mul (D.contDiff f)]
  funext x
  change (f : ℝ → ℝ) x + (-1 * (Real.tanh x * (Real.tanh x * (f : ℝ → ℝ) x)) + Real.tanh x * deriv f x) =
    (f : ℝ → ℝ) x - Real.tanh x * (Real.tanh x * (f : ℝ → ℝ) x) + Real.tanh x * deriv f x
  ring

/-- A solution of `h' = c tanh x h + k` that is `O(w)` belongs to the class if `k` does. -/
theorem mem_D_of_ode {h k : ℝ → ℝ} {c : ℝ} (hk : k ∈ D) (hh : ContDiff ℝ ∞ h) (hC : ∃ C, ∀ x, |h x| ≤ C * w x)
    (hd : ∀ x, HasDerivAt h (c * (Real.tanh x * h x) + k x) x) : h ∈ D := by
  intro n
  induction n with
  | zero => exact ⟨hh, hC⟩
  | succ n ih =>
    refine ⟨⟨hh, hC⟩, ?_⟩
    have : deriv h = c • (Real.tanh * h) + k := funext fun x => (hd x).deriv
    rw [this]
    exact (ih.tanh_mul.smul c).add (hk n)

/-- Smooth functions with compact support belong to the class. -/
theorem mem_D_of_compact {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : f ∈ D := by
  intro n
  have h0 : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasCompactSupport f → Dn 0 f := by
    intro f hf hc
    have hcont : Continuous (fun x => f x * √(Real.cosh x)) := hf.continuous.mul (Real.continuous_sqrt.comp Real.continuous_cosh)
    obtain ⟨C, hC⟩ := (hc.mul_right (f' := fun x => √(Real.cosh x))).exists_bound_of_continuous hcont
    refine ⟨hf, C, fun x => ?_⟩
    have hp := Real.sqrt_pos.2 (Real.cosh_pos x)
    have h := hC x
    rw [Real.norm_eq_abs] at h
    change |f x * √(Real.cosh x)| ≤ C at h
    rw [abs_mul, abs_of_pos hp] at h
    rw [w, ← div_eq_mul_inv, le_div_iff₀ hp]
    exact h
  induction n generalizing f with
  | zero => exact h0 hf hc
  | succ n ih => exact ⟨h0 hf hc, ih (contDiff_infty_iff_deriv.1 hf).2 hc.deriv⟩

/-! ### The inner product -/

theorem integrable_inv_cosh : Integrable fun x : ℝ => (Real.cosh x)⁻¹ := by
  refine Integrable.mono' (integrable_inv_one_add_sq.const_mul 4)
    (Real.continuous_cosh.inv₀ fun x => (Real.cosh_pos x).ne').aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (Real.cosh_pos x))]
  have h1 := Real.quadratic_le_exp_of_nonneg (abs_nonneg x)
  have h2 : Real.exp |x| ≤ 2 * Real.cosh x := by
    rw [← Real.cosh_abs x, Real.cosh_eq]; linarith [Real.exp_pos (-|x|)]
  have h3 : (1 + x ^ 2) / 4 ≤ Real.cosh x := by nlinarith [sq_abs x, abs_nonneg x]
  calc (Real.cosh x)⁻¹ ≤ ((1 + x ^ 2) / 4)⁻¹ := inv_anti₀ (by positivity) h3
    _ = 4 * (1 + x ^ 2)⁻¹ := by rw [inv_div]; rfl

/-- The product of two functions that are `O(w)` is integrable. -/
theorem integrable_mul_of_bound {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (hf' : ∃ C, ∀ x, |f x| ≤ C * w x)
    (hg' : ∃ C, ∀ x, |g x| ≤ C * w x) : Integrable fun x => f x * g x := by
  obtain ⟨C, hC⟩ := hf'
  obtain ⟨C', hC'⟩ := hg'
  refine Integrable.mono' (integrable_inv_cosh.const_mul (C * C')) (hf.mul hg).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, ← w_mul_w]
  calc |f x| * |g x| ≤ (C * w x) * (C' * w x) := mul_le_mul (hC x) (hC' x) (abs_nonneg _) ((abs_nonneg _).trans (hC x))
    _ = _ := by ring

theorem D.integrable (f g : D) : Integrable fun x => (f : ℝ → ℝ) x * (g : ℝ → ℝ) x :=
  integrable_mul_of_bound (D.contDiff f).continuous (D.contDiff g).continuous (D.bound f) (D.bound g)

/-- The inner product `∫ f g`. -/
noncomputable def ip : D →ₗ[ℝ] D →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun f g => ∫ x, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x)
    (fun f f' g => by
      rw [← integral_add (D.integrable f g) (D.integrable f' g)]
      exact integral_congr_ae (.of_forall fun x => add_mul _ _ _))
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => mul_assoc _ _ _))
    (fun f g g' => by
      rw [← integral_add (D.integrable f g) (D.integrable f g')]
      exact integral_congr_ae (.of_forall fun x => mul_add _ _ _))
    (fun c f g => by
      rw [smul_eq_mul, ← integral_const_mul]
      exact integral_congr_ae (.of_forall fun x => mul_left_comm _ _ _))

theorem ip_apply (f g : D) : ip f g = ∫ x, (f : ℝ → ℝ) x * (g : ℝ → ℝ) x := rfl

theorem ip_symm (f g : D) : ip f g = ip g f := by simp only [ip_apply, mul_comm]

theorem ip_nonneg (f : D) : 0 ≤ ip f f := integral_nonneg fun _ => mul_self_nonneg _

/-- Integration by parts. -/
theorem ip_dd (f g : D) : ip (dd f) g = -ip f (dd g) := by
  have h := integral_mul_deriv_eq_deriv_mul_of_integrable (u := (f : ℝ → ℝ)) (v := (g : ℝ → ℝ)) (u' := deriv f) (v' := deriv g)
    (fun x _ => ((D.differentiable f) x).hasDerivAt) (fun x _ => ((D.differentiable g) x).hasDerivAt)
    (D.integrable f (dd g)) (D.integrable (dd f) g) (D.integrable f g)
  change ∫ x, deriv f x * (g : ℝ → ℝ) x = -∫ x, (f : ℝ → ℝ) x * deriv g x
  rw [h, neg_neg]

theorem ip_tt (f g : D) : ip (tt f) g = ip f (tt g) :=
  integral_congr_ae (.of_forall fun x => by
    change Real.tanh x * (f : ℝ → ℝ) x * (g : ℝ → ℝ) x = (f : ℝ → ℝ) x * (Real.tanh x * (g : ℝ → ℝ) x)
    ring)

end HalfStrip.BoundStates
