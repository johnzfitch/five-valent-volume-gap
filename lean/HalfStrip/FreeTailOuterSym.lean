/-
The outer part of a tail, 6: the bound of `op` on `L²(dU/⟨U⟩)`, and the symbols which come from the waves
`(1/x) exp(i (x U + λ arcsin(v/ℓ))/2)`, `ℓ² = x² + v²`, with `x² + v² - c² = z > 0`.
-/
import HalfStrip.FreeTailOuterBound

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem bra_pos (U : ℝ) : 0 < bra U := by unfold bra; positivity

theorem bra_sq (U : ℝ) : bra U ^ 2 = 1 + U ^ 2 := Real.sq_sqrt (by positivity)

theorem continuous_bra : Continuous bra := by unfold bra; fun_prop

theorem one_le_bra (U : ℝ) : 1 ≤ bra U := by
  rw [bra, Real.one_le_sqrt]; nlinarith [sq_nonneg U]

/-- The bound on `L²(dU/⟨U⟩)`. -/
theorem Sym.op_weight {a b A : ℝ} {s s' : ℝ → ℂ} (h : Sym a b A s s') {u : ℝ → ℂ} (hu : Bdd u) :
    ∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖op a b (tr a b s) u U‖ₑ ^ 2 ≤
      ENNReal.ofReal (18 * (4 * Real.pi) ^ 2 * A) * ∫⁻ U, ENNReal.ofReal (bra U)⁻¹ * ‖u U‖ₑ ^ 2 := by
  have hb : Measurable fun U => (bra U)⁻¹ := continuous_bra.measurable.inv
  have hS : ∀ R, MeasurableSet {U | (bra U)⁻¹ ≤ R} := fun R => measurableSet_le hb measurable_const
  have hA := h.hA
  have e : ∀ U, (bra U)⁻¹ ^ 2 = (1 + U ^ 2)⁻¹ := fun U => by rw [inv_pow, bra_sq]
  have I := interp (b := fun U => (bra U)⁻¹) hb (fun U => inv_pos.mpr (bra_pos U)) (T := op a b (tr a b s)) (u := u)
    (A := ENNReal.ofReal (9 * (4 * Real.pi) ^ 2 * A)) hu.meas (h.op_cont hu).measurable (fun R => (h.op_cont (hu.indicator (hS R))).measurable) ?_ ?_ ?_
  · refine I.trans (le_of_eq ?_)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; ring
  · intro R U
    have b1 := hu.indicator (hS R)
    have b2 := hu.indicator (hS R).compl
    simp only [op]
    have i1 : Integrable fun x => tr a b s x * wv ({U | (bra U)⁻¹ ≤ R}.indicator u) (-cv a b x) := (h.bddT.wv_mul b1.integrable (measurable_cv a b).neg).integrable
    have i2 : Integrable fun x => tr a b s x * wv ({U | (bra U)⁻¹ ≤ R}ᶜ.indicator u) (-cv a b x) := (h.bddT.wv_mul b2.integrable (measurable_cv a b).neg).integrable
    rw [← wv_add i1 i2]
    congr 1; ext x
    rw [← mul_add, ← wv_add b1.integrable b2.integrable]
    congr 2; ext V; exact (congrFun (indicator_self_add_compl _ u) V).symm
  · intro R
    refine (op_sq h.ha h.hb h.bddT tr_zero hA h.boundT (hu.indicator (hS R).compl)).trans ?_
    gcongr
    nlinarith [Real.pi_pos, mul_nonneg (sq_nonneg (4 * Real.pi)) hA]
  · intro R
    simp only [e]
    exact h.op_bound2 (hu.indicator (hS R))

/-- The angle `arcsin (v/ℓ)` for `ℓ² = z + c²`. -/
noncomputable def ang (c v z : ℝ) : ℝ := Real.arcsin (v / √(z + c ^ 2))

/-- The derivative of the angle in `z`. -/
noncomputable def ang' (c v z : ℝ) : ℝ := -v / (2 * (z + c ^ 2) * √(z + (c ^ 2 - v ^ 2)))

theorem ang_arg {c v z : ℝ} (hv : v ^ 2 < z + c ^ 2) : v / √(z + c ^ 2) < 1 ∧ -1 < v / √(z + c ^ 2) := by
  have h0 : 0 < z + c ^ 2 := (sq_nonneg v).trans_lt hv
  have h1 : 0 < √(z + c ^ 2) := Real.sqrt_pos.mpr h0
  have h2 : |v| < √(z + c ^ 2) := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg v) hv
  constructor
  · rw [div_lt_one h1]; exact (le_abs_self v).trans_lt h2
  · rw [lt_div_iff₀ h1]; linarith [neg_abs_le v]

theorem ang_sqrt {c v z : ℝ} (hv : v ^ 2 < z + c ^ 2) : √(1 - (v / √(z + c ^ 2)) ^ 2) = √(z + (c ^ 2 - v ^ 2)) / √(z + c ^ 2) := by
  have h0 : 0 < z + c ^ 2 := (sq_nonneg v).trans_lt hv
  rw [← Real.sqrt_div (by linarith), div_pow, Real.sq_sqrt h0.le]
  congr 1; field_simp; ring

theorem hasDerivAt_ang {c v z : ℝ} (hv : v ^ 2 < z + c ^ 2) : HasDerivAt (ang c v) (ang' c v z) z := by
  have h0 : 0 < z + c ^ 2 := (sq_nonneg v).trans_lt hv
  have h1 : 0 < √(z + c ^ 2) := Real.sqrt_pos.mpr h0
  have h2 : 0 < √(z + (c ^ 2 - v ^ 2)) := Real.sqrt_pos.mpr (by linarith)
  obtain ⟨g1, g2⟩ := ang_arg hv
  have d1 : HasDerivAt (fun z => v / √(z + c ^ 2)) (-v / (2 * (z + c ^ 2) * √(z + c ^ 2))) z := by
    have := (((hasDerivAt_id z).add_const (c ^ 2)).sqrt h0.ne').inv h1.ne'
    refine ((this.const_mul v).congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun x => div_eq_mul_inv _ _)
    simp only [id]
    rw [Real.sq_sqrt h0.le]; field_simp
  refine ((Real.hasDerivAt_arcsin g2.ne' g1.ne).comp z d1).congr_deriv ?_
  rw [ang_sqrt hv, ang']; field_simp

/-- A symbol in the variable `z`, with the bounds at the critical orbit. Here `y² = z + b`. -/
structure Amp (b A : ℝ) (α α' : ℝ → ℂ) : Prop where
  hA : 0 ≤ A
  der : ∀ z, 0 < z → HasDerivAt α (α' z) z
  cont : ContinuousOn α' (Ioi 0)
  supp : ∃ η N, 0 < η ∧ ∀ z, z ∉ Icc η N → α z = 0
  b1 : ∀ z, 0 < z → ‖α z‖ ^ 2 * √(z + b) ≤ A ^ 2 * √z ^ 3
  b2 : ∀ z, 0 < z → ‖α z‖ * √(z + b) ≤ A * √z ^ 3
  b3 : ∀ z, 0 < z → ‖α' z‖ * √(z + b) ≤ A * √z

/-- The symbol of the wave operator, in the variable `z`. -/
noncomputable def wsym (c lam v v₀ : ℝ) (α : ℝ → ℂ) (z : ℝ) : ℂ :=
  α z * Complex.exp (Complex.I * (lam / 2 * (ang c v z - ang c v₀ z) : ℝ)) / (2 * Complex.I * (√(z + (c ^ 2 - v ^ 2)) : ℝ))

noncomputable def wsym' (c lam v v₀ : ℝ) (α α' : ℝ → ℂ) (z : ℝ) : ℂ :=
  Complex.exp (Complex.I * (lam / 2 * (ang c v z - ang c v₀ z) : ℝ)) / (2 * Complex.I) * (α' z / (√(z + (c ^ 2 - v ^ 2)) : ℝ) +
    α z * (Complex.I * (lam / 2 * (ang' c v z - ang' c v₀ z) : ℝ)) / (√(z + (c ^ 2 - v ^ 2)) : ℝ) - α z / (2 * (√(z + (c ^ 2 - v ^ 2)) : ℝ) ^ 3))

theorem hasDerivAt_wsym {c lam v v₀ z b A : ℝ} {α α' : ℝ → ℂ} (h : Amp b A α α') (hz : 0 < z) (hv : v ^ 2 ≤ c ^ 2) (hv₀ : v₀ ^ 2 ≤ c ^ 2) :
    HasDerivAt (wsym c lam v v₀ α) (wsym' c lam v v₀ α α' z) z := by
  have hY : 0 < z + (c ^ 2 - v ^ 2) := by linarith
  have hY' : 0 < √(z + (c ^ 2 - v ^ 2)) := Real.sqrt_pos.mpr hY
  have hYc : ((√(z + (c ^ 2 - v ^ 2)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hY'.ne'
  have d1 : HasDerivAt (fun z => (lam / 2 * (ang c v z - ang c v₀ z) : ℝ)) (lam / 2 * (ang' c v z - ang' c v₀ z)) z :=
    ((hasDerivAt_ang (by linarith)).sub (hasDerivAt_ang (by linarith))).const_mul _
  have d2 := (d1.ofReal_comp.const_mul Complex.I).cexp
  have d3 : HasDerivAt (fun z => √(z + (c ^ 2 - v ^ 2))) (1 / (2 * √(z + (c ^ 2 - v ^ 2)))) z := ((hasDerivAt_id z).add_const _).sqrt hY.ne'
  have d4 := d3.ofReal_comp.const_mul (2 * Complex.I)
  refine (((h.der z hz).mul d2).div d4 (mul_ne_zero (by simp) hYc)).congr_deriv ?_
  rw [wsym']
  have hI := Complex.I_ne_zero
  simp only [Pi.mul_apply]
  push_cast
  field_simp

end HalfStrip.FreeTail.Outer
