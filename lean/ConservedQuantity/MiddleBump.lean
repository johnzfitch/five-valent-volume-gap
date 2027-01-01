/-
"The Other Conserved Quantity" (`conserved.tex`), Theorems 1.3 and 1.4: a smooth function with support in `(0, 1)` and integral one, with its derivatives.
-/
import ConservedQuantity.MiddleColumn

namespace ConservedQuantity.Middle

open Set MeasureTheory

/-- A test function on the logarithmic scale. -/
structure Bump (χ χ₁ χ₂ χ₃ : ℝ → ℝ) (B : ℝ) : Prop where
  d₁ : ∀ x, HasDerivAt χ (χ₁ x) x
  d₂ : ∀ x, HasDerivAt χ₁ (χ₂ x) x
  d₃ : ∀ x, HasDerivAt χ₂ (χ₃ x) x
  b₀ : ∀ x, |χ x| ≤ B
  b₁ : ∀ x, |χ₁ x| ≤ B
  b₂ : ∀ x, |χ₂ x| ≤ B
  b₃ : ∀ x, |χ₃ x| ≤ B
  z₀ : ∀ x, x ∉ Ioo (0 : ℝ) 1 → χ x = 0
  z₁ : ∀ x, x ∉ Ioo (0 : ℝ) 1 → χ₁ x = 0
  z₂ : ∀ x, x ∉ Ioo (0 : ℝ) 1 → χ₂ x = 0
  z₃ : ∀ x, x ∉ Ioo (0 : ℝ) 1 → χ₃ x = 0
  one : ∫ x in (0 : ℝ)..1, χ x = 1

theorem exists_bump : ∃ (χ χ₁ χ₂ χ₃ : ℝ → ℝ) (B : ℝ), 1 ≤ B ∧ Bump χ χ₁ χ₂ χ₃ B := by
  let f : ContDiffBump (1 / 2 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩
  have hf : ContDiff ℝ 3 f := f.contDiff
  let a : ℝ := (∫ x in (0 : ℝ)..1, f x)⁻¹
  let F : ℝ → ℝ := fun x => a * f x
  have hF : ContDiff ℝ 3 F := contDiff_const.mul hf
  have e3 : (3 : WithTop ℕ∞) = 2 + 1 := by norm_num
  have e2 : (2 : WithTop ℕ∞) = 1 + 1 := by norm_num
  have e1 : (1 : WithTop ℕ∞) = 0 + 1 := by norm_num
  have hF1 : ContDiff ℝ 2 (deriv F) := ((contDiff_succ_iff_deriv (n := 2)).1 (e3 ▸ hF)).2.2
  have hF2 : ContDiff ℝ 1 (deriv (deriv F)) := ((contDiff_succ_iff_deriv (n := 1)).1 (e2 ▸ hF1)).2.2
  have hF3 : ContDiff ℝ 0 (deriv (deriv (deriv F))) := ((contDiff_succ_iff_deriv (n := 0)).1 (e1 ▸ hF2)).2.2
  have ts0 : tsupport f ⊆ Ioo 0 1 := by
    have : tsupport f = Metric.closedBall (1 / 2 : ℝ) (1 / 4) := f.tsupport_eq
    rw [this, Real.closedBall_eq_Icc]
    exact Icc_subset_Ioo (by norm_num) (by norm_num)
  have ts : tsupport F ⊆ Ioo 0 1 := (tsupport_mul_subset_right (f := fun _ => a) (g := f)).trans ts0
  have ts1 : tsupport (deriv F) ⊆ Ioo 0 1 := tsupport_deriv_subset.trans ts
  have ts2 : tsupport (deriv (deriv F)) ⊆ Ioo 0 1 := tsupport_deriv_subset.trans ts1
  have ts3 : tsupport (deriv (deriv (deriv F))) ⊆ Ioo 0 1 := tsupport_deriv_subset.trans ts2
  have bd : ∀ g : ℝ → ℝ, Continuous g → tsupport g ⊆ Ioo 0 1 → ∃ B, ∀ x, |g x| ≤ B := fun g hg hs => by
    have hc : HasCompactSupport g := isCompact_Icc.of_isClosed_subset (isClosed_tsupport g) (hs.trans Ioo_subset_Icc_self)
    obtain ⟨B, hB⟩ := hc.exists_bound_of_continuous hg
    exact ⟨B, fun x => hB x⟩
  have ze : ∀ g : ℝ → ℝ, tsupport g ⊆ Ioo 0 1 → ∀ x, x ∉ Ioo (0 : ℝ) 1 → g x = 0 := fun g hs x hx => image_eq_zero_of_notMem_tsupport fun h => hx (hs h)
  obtain ⟨B₀, h0⟩ := bd _ hF.continuous ts
  obtain ⟨B₁, h1⟩ := bd _ hF1.continuous ts1
  obtain ⟨B₂, h2⟩ := bd _ hF2.continuous ts2
  obtain ⟨B₃, h3⟩ := bd _ hF3.continuous ts3
  have p0 := (abs_nonneg _).trans (h0 0)
  have p1 := (abs_nonneg _).trans (h1 0)
  have p2 := (abs_nonneg _).trans (h2 0)
  have p3 := (abs_nonneg _).trans (h3 0)
  refine ⟨F, deriv F, deriv (deriv F), deriv (deriv (deriv F)), 1 + B₀ + B₁ + B₂ + B₃, by linarith, ⟨fun x => ((hF.differentiable (by norm_num)) x).hasDerivAt,
    fun x => ((hF1.differentiable (by norm_num)) x).hasDerivAt, fun x => ((hF2.differentiable (by norm_num)) x).hasDerivAt, fun x => (h0 x).trans (by linarith),
    fun x => (h1 x).trans (by linarith), fun x => (h2 x).trans (by linarith), fun x => (h3 x).trans (by linarith), ze _ ts, ze _ ts1, ze _ ts2, ze _ ts3, ?_⟩⟩
  have hpos : 0 < ∫ x in (0 : ℝ)..1, f x := by
    rw [intervalIntegral.integral_eq_integral_of_support_subset ((subset_tsupport f).trans (ts0.trans Ioo_subset_Ioc_self))]
    exact f.integral_pos
  simp only [F, a]
  rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hpos.ne']

end ConservedQuantity.Middle
