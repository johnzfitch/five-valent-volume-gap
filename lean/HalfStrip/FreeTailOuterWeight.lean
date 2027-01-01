/-
The outer part of a tail, 4: the operator `op` is bounded on `L²(dU/⟨U⟩)`. The bound on `L²(dU/⟨U⟩²)` comes from the adjoint operator, where a factor `U`
is a derivative of the symbol; then the interpolation lemma is applied.
-/
import HalfStrip.FreeTailOuterCov

namespace HalfStrip.FreeTail.Outer

open MeasureTheory Set Filter Topology
open scoped ENNReal ComplexConjugate

theorem lintegral_cs {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ x, f x * g x ∂μ) ^ 2 ≤ (∫⁻ x, f x ^ 2 ∂μ) * ∫⁻ x, g x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (p := 2) (q := 2) (by constructor <;> norm_num) hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_ofNat] at h
  refine (pow_le_pow_left' h 2).trans ?_
  rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

/-- The data of a symbol on `y > √b` for the weighted bound. -/
structure Sym (a b A : ℝ) (s s' : ℝ → ℂ) : Prop where
  ha : 0 ≤ a
  hb : 0 ≤ b
  hA : 0 ≤ A
  der : ∀ y, HasDerivAt s (s' y) y
  cont : Continuous s'
  supp : ∃ r₁ r₂, √b < r₁ ∧ ∀ y, y ∉ Icc r₁ r₂ → s y = 0
  b1 : ∀ y, √b < y → ‖s y‖ ^ 2 ≤ A * (y / cv b a y)
  b2 : ∀ y, √b < y → ‖s' y‖ ^ 2 ≤ A * (y / cv b a y)
  b3 : ∀ y, √b < y → ‖s y * (y / cv b a y : ℝ)‖ ^ 2 ≤ A * (y / cv b a y)

variable {a b A : ℝ} {s s' : ℝ → ℂ}

theorem Sym.zero (h : Sym a b A s s') : ∀ y ≤ √b, s y = 0 := by
  obtain ⟨r₁, r₂, hr, h0⟩ := h.supp
  intro y hy; exact h0 y fun hh => absurd (hr.trans_le hh.1) (not_lt.mpr hy)

theorem Sym.zero' (h : Sym a b A s s') : ∃ r₁ r₂, √b < r₁ ∧ ∀ y, y ∉ Icc r₁ r₂ → s y = 0 ∧ s' y = 0 := by
  obtain ⟨r₁, r₂, hr, h0⟩ := h.supp
  refine ⟨r₁, r₂, hr, fun y hy => ⟨h0 y hy, ?_⟩⟩
  have : s =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hy] with x hx using h0 x hx
  exact (h.der y).unique ((hasDerivAt_const y (0 : ℂ)).congr_of_eventuallyEq this)

theorem bdd_of_cont {f : ℝ → ℂ} (hf : Continuous f) {r₁ r₂ : ℝ} (h0 : ∀ y, y ∉ Icc r₁ r₂ → f y = 0) : Bdd f := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := r₁) (b := r₂)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨hf.measurable, ⟨|C|, fun y => ?_⟩, |r₁| + |r₂|, fun y hy => h0 y fun hh => ?_⟩
  · by_cases hy : y ∈ Icc r₁ r₂
    · exact (hC y hy).trans (le_abs_self _)
    · rw [h0 y hy, norm_zero]; positivity
  · refine absurd hy (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩))
    · linarith [neg_abs_le r₁, abs_nonneg r₂, hh.1]
    · linarith [le_abs_self r₂, abs_nonneg r₁, hh.2]

theorem Sym.scont (h : Sym a b A s s') : Continuous s := continuous_iff_continuousAt.mpr fun y => (h.der y).continuousAt

theorem Sym.bdd (h : Sym a b A s s') : Bdd s := by
  obtain ⟨r₁, r₂, _, h0⟩ := h.zero'
  exact bdd_of_cont h.scont fun y hy => (h0 y hy).1

theorem Sym.bdd' (h : Sym a b A s s') : Bdd s' := by
  obtain ⟨r₁, r₂, _, h0⟩ := h.zero'
  exact bdd_of_cont h.cont fun y hy => (h0 y hy).2

/-- The symbol multiplied by the derivative of the change of variables. -/
noncomputable def mulY (a b : ℝ) (s : ℝ → ℂ) (y : ℝ) : ℂ := s y * (y / cv b a y : ℝ)

theorem Sym.bddY (h : Sym a b A s s') : Bdd (mulY a b s) := by
  obtain ⟨r₁, r₂, hr, h0⟩ := h.zero'
  obtain ⟨C, hC⟩ := h.bdd.bdd
  have hr1 : 0 < r₁ := (Real.sqrt_nonneg b).trans_lt hr
  have hY : ∀ y ∈ Icc r₁ r₂, cv b a r₁ ≤ cv b a y := fun y hy => Real.sqrt_le_sqrt (by nlinarith [hy.1])
  have hY0 := cv_pos h.hb h.ha hr
  refine ⟨h.scont.measurable.mul (Complex.measurable_ofReal.comp (measurable_id.div (measurable_cv b a))), ⟨|C| * (|r₂| / cv b a r₁), fun y => ?_⟩,
    |r₁| + |r₂|, fun y hy => ?_⟩
  · by_cases hy : y ∈ Icc r₁ r₂
    · have h1 : 0 < y := hr1.trans_le hy.1
      have h2 := hY0.trans_le (hY y hy)
      rw [mulY, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      refine mul_le_mul ((hC y).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
      exact div_le_div₀ (abs_nonneg _) (hy.2.trans (le_abs_self _)) hY0 (hY y hy)
    · rw [mulY, (h0 y hy).1, zero_mul, norm_zero]; positivity
  · rw [mulY, (h0 y fun hh => ?_).1, zero_mul]
    refine absurd hy (not_lt.mpr (abs_le.mpr ⟨?_, ?_⟩))
    · linarith [neg_abs_le r₁, abs_nonneg r₂, hh.1]
    · linarith [le_abs_self r₂, abs_nonneg r₁, hh.2]

/-- The transposed symbol on `x > √a`. -/
noncomputable def tr (a b : ℝ) (s : ℝ → ℂ) (x : ℝ) : ℂ := if √a < x then s (cv a b x) * (x / cv a b x : ℝ) else 0

theorem tr_zero : ∀ x ≤ √a, tr a b s x = 0 := fun x hx => by rw [tr, ite_eq_right (not_lt.mpr hx)]

theorem Sym.bddT (h : Sym a b A s s') : Bdd (tr a b s) := by
  obtain ⟨r₁, r₂, hr, h0⟩ := h.zero'
  obtain ⟨C, hC⟩ := h.bdd.bdd
  have hr1 : 0 < r₁ := (Real.sqrt_nonneg b).trans_lt hr
  have ha := h.ha
  have hb := h.hb
  have key : ∀ x, √a < x → cv a b x ∈ Icc r₁ r₂ → x ≤ √(r₂ ^ 2 + a) := by
    intro x hx hh
    refine Real.le_sqrt_of_sq_le ?_
    have h1 := cv_sq ha hb hx
    have h2 := cv_pos ha hb hx
    nlinarith [hh.2]
  refine ⟨?_, ⟨|C| * (√(r₂ ^ 2 + a) / r₁), fun x => ?_⟩, √(r₂ ^ 2 + a), fun x hx => ?_⟩
  · refine Measurable.ite measurableSet_Ioi ?_ measurable_const
    exact (h.scont.measurable.comp (measurable_cv a b)).mul (Complex.measurable_ofReal.comp (measurable_id.div (measurable_cv a b)))
  · unfold tr; split_ifs with hx
    · by_cases hh : cv a b x ∈ Icc r₁ r₂
      · have h1 := (cv_arg hb hx).2.2
        have h2 := cv_pos ha hb hx
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        refine mul_le_mul ((hC _).trans (le_abs_self _)) ?_ (by positivity) (abs_nonneg _)
        exact div_le_div₀ (by positivity) (key x hx hh) hr1 hh.1
      · rw [(h0 _ hh).1, zero_mul, norm_zero]; positivity
    · rw [norm_zero]; positivity
  · unfold tr; split_ifs with h1
    · rw [(h0 _ fun hh => ?_).1, zero_mul]
      rw [abs_of_pos (cv_arg hb h1).2.2] at hx
      exact absurd (key x h1 hh) (not_le.mpr hx)
    · rfl

theorem Sym.boundT (h : Sym a b A s s') : ∀ x, √a < x → ‖tr a b s x‖ ^ 2 ≤ A * (x / cv a b x) := by
  intro x hx
  have h1 := h.b1 _ (cv_gt h.ha h.hb hx)
  rw [cv_cv h.ha h.hb hx] at h1
  have h2 := (cv_arg h.hb hx).2.2
  have h3 := cv_pos h.ha h.hb hx
  rw [tr, ite_eq_left hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
  calc _ ≤ A * (cv a b x / x) * (x / cv a b x) ^ 2 := by gcongr
    _ = _ := by field_simp

/-- The adjoint operator. -/
noncomputable def adj (a b : ℝ) (s κ : ℝ → ℂ) : ℝ → ℂ := wv fun y => s y * wv κ (cv b a y)

theorem Sym.exchange (h : Sym a b A s s') {u κ : ℝ → ℂ} (hu : Bdd u) (hκ : Bdd κ) :
    ∫ U, op a b (tr a b s) u U * κ U = ∫ U, u U * adj a b s κ (-U) := by
  have e1 : Bdd fun x => tr a b s x * wv u (-cv a b x) := h.bddT.wv_mul hu.integrable (measurable_cv a b).neg
  have e2 : Bdd fun y => s y * wv κ (cv b a y) := h.bdd.wv_mul hκ.integrable (measurable_cv b a)
  rw [op, integral_wv_mul e1.integrable hκ.integrable]
  have e3 : ∫ x, tr a b s x * wv u (-cv a b x) * wv κ x = ∫ y in Ioi √b, s y * wv κ (cv b a y) * wv u (-y) := by
    rw [← integral_cv h.ha h.hb (fun y => s y * wv κ (cv b a y) * wv u (-y)), ← integral_indicator measurableSet_Ioi]
    congr 1; ext x
    by_cases hx : √a < x
    · rw [indicator_of_mem (show x ∈ Ioi √a from hx), tr, ite_eq_left hx, cv_cv h.ha h.hb hx]; ring
    · rw [indicator_of_notMem (show x ∉ Ioi √a from hx), tr, ite_eq_right hx]; simp
  have e4 : ∫ y in Ioi √b, s y * wv κ (cv b a y) * wv u (-y) = ∫ y, s y * wv κ (cv b a y) * wv u (-y) := by
    rw [← integral_indicator measurableSet_Ioi]
    congr 1; ext y
    by_cases hy : √b < y
    · rw [indicator_of_mem (show y ∈ Ioi √b from hy)]
    · rw [indicator_of_notMem (show y ∉ Ioi √b from hy), h.zero y (not_lt.mp hy)]; simp
  rw [e3, e4]
  have e5 := integral_wv_mul (h := fun y => s (-y) * wv κ (cv b a (-y))) (k := u) e2.integrable.comp_neg hu.integrable
  have e6 : ∀ U, wv (fun y => s (-y) * wv κ (cv b a (-y))) U = adj a b s κ (-U) := by
    intro U
    rw [wv, adj, wv, ← integral_neg_eq_self]
    congr 1; ext y; rw [neg_neg]; congr 2; push_cast; ring
  simp only [e6] at e5
  rw [show (∫ U, u U * adj a b s κ (-U)) = ∫ U, adj a b s κ (-U) * u U by congr 1; ext U; ring, e5, ← integral_neg_eq_self]
  simp only [neg_neg]

end HalfStrip.FreeTail.Outer
