/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Section 5: Newton's method with a fixed matrix, and the implicit branch through a zero.
-/
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

namespace LevelCrossing.Bi

open Filter Topology Matrix

/-- **Newton's method**: `J` is an approximate derivative with the inverse `A`. -/
theorem solve {n : ℕ} (Φ : (Fin n → ℝ) → Fin n → ℝ) (A J : Matrix (Fin n) (Fin n) ℝ) (hJA : J * A = 1) (hAJ : A * J = 1) (η : Fin n → ℝ)
    (h : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ∀ j, |Φ X j - Φ Y j - ∑ k, J j k * (X k - Y k)| ≤ η j * ‖X - Y‖) (h0 : ∀ i, ∑ j, |A i j| * |Φ 0 j| ≤ 1 / 2)
    (h1 : ∀ i, ∑ j, |A i j| * η j ≤ 1 / 2) : ∃ X, ‖X‖ ≤ 1 ∧ Φ X = 0 := by
  set T : (Fin n → ℝ) → Fin n → ℝ := fun X => X - A *ᵥ Φ X with hT
  have hc : ∀ X Y, ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 → ‖T X - T Y‖ ≤ 1 / 2 * ‖X - Y‖ := by
    intro X Y hX hY
    have e : T X - T Y = -(A *ᵥ (Φ X - Φ Y - J *ᵥ (X - Y))) := by
      simp only [hT, mulVec_sub, mulVec_mulVec, hAJ, one_mulVec]; abel
    rw [e, norm_neg, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs, mulVec, dotProduct]
    calc _ ≤ ∑ j, |A i j * (Φ X - Φ Y - J *ᵥ (X - Y)) j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |A i j| * η j * ‖X - Y‖ := Finset.sum_le_sum fun j _ => by
          rw [abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_left (h X Y hX hY j) (abs_nonneg _)
      _ = (∑ j, |A i j| * η j) * ‖X - Y‖ := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h1 i) (norm_nonneg _)
  have hz : ‖T 0‖ ≤ 1 / 2 := by
    rw [hT]
    simp only [zero_sub, norm_neg]
    rw [pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    rw [Real.norm_eq_abs, mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (le_of_eq ?_) (h0 i))
    exact Finset.sum_congr rfl fun j _ => abs_mul _ _
  have hm : Set.MapsTo T (Metric.closedBall 0 1) (Metric.closedBall 0 1) := fun X hX => by
    rw [mem_closedBall_zero_iff] at hX ⊢
    have := hc X 0 hX (by simp)
    rw [sub_zero] at this
    calc ‖T X‖ = ‖(T X - T 0) + T 0‖ := by congr 1; abel
      _ ≤ _ := (norm_add_le _ _).trans (by linarith)
  have hcon : ContractingWith (1 / 2) (hm.restrict T _ _) := by
    refine ⟨by rw [← NNReal.coe_lt_coe]; norm_num, LipschitzWith.of_dist_le_mul fun X Y => ?_⟩
    have := hc X.1 Y.1 (mem_closedBall_zero_iff.1 X.2) (mem_closedBall_zero_iff.1 Y.2)
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    simpa using this
  obtain ⟨X, hX, hfix, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hm (x := 0) (by simp) (edist_ne_top _ _)
  refine ⟨X, by simpa using hX, ?_⟩
  have h2 : A *ᵥ Φ X = 0 := by
    have : X - A *ᵥ Φ X = X := hfix
    simpa using this
  have := congrArg (J *ᵥ ·) h2
  simpa [mulVec_mulVec, hJA] using this

/-- the real number pair of two equations as a complex number -/
theorem two_eq {a b : ℝ} : (a : ℂ) + b * Complex.I = 0 ↔ a = 0 ∧ b = 0 := by
  rw [Complex.ext_iff]; simp

/-- **The branch**: two real equations `Re F₁ = Re F₂ = 0` for a complex unknown `x` near a zero, with a real parameter `y`. -/
theorem branch {F₁ F₂ : ℂ × ℂ → ℂ} {x₀ : ℂ} {y₀ : ℝ} {α₁ β₁ α₂ β₂ : ℂ}
    (h1 : HasStrictFDerivAt F₁ (α₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + β₁ • ContinuousLinearMap.snd ℂ ℂ ℂ) (x₀, y₀))
    (h2 : HasStrictFDerivAt F₂ (α₂ • ContinuousLinearMap.fst ℂ ℂ ℂ + β₂ • ContinuousLinearMap.snd ℂ ℂ ℂ) (x₀, y₀)) (z1 : (F₁ (x₀, y₀)).re = 0) (z2 : (F₂ (x₀, y₀)).re = 0)
    (hi : ∀ v : ℂ, (α₁ * v).re = 0 → (α₂ * v).re = 0 → v = 0) :
    ∃ (ψ : ℝ → ℂ) (v : ℂ), HasDerivAt ψ v y₀ ∧ ψ y₀ = x₀ ∧ (α₁ * v + β₁).re = 0 ∧ (α₂ * v + β₂).re = 0 ∧
      ∀ᶠ y in 𝓝 y₀, (F₁ (ψ y, y)).re = 0 ∧ (F₂ (ψ y, y)).re = 0 := by
  -- the real map
  let sw : ℝ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.snd ℝ ℝ ℂ).prod (Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ))
  let mk : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm
  let f : ℝ × ℂ → ℂ := fun p => mk ((F₁ (sw p)).re, (F₂ (sw p)).re)
  let D₁ : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM ∘L ((α₁ • ContinuousLinearMap.fst ℂ ℂ ℂ + β₁ • ContinuousLinearMap.snd ℂ ℂ ℂ).restrictScalars ℝ) ∘L sw
  let D₂ : ℝ × ℂ →L[ℝ] ℝ := Complex.reCLM ∘L ((α₂ • ContinuousLinearMap.fst ℂ ℂ ℂ + β₂ • ContinuousLinearMap.snd ℂ ℂ ℂ).restrictScalars ℝ) ∘L sw
  have hD₁ : ∀ p, D₁ p = (α₁ * p.2 + β₁ * p.1).re := fun p => rfl
  have hD₂ : ∀ p, D₂ p = (α₂ * p.2 + β₂ * p.1).re := fun p => rfl
  have hsw : sw (y₀, x₀) = (x₀, (y₀ : ℂ)) := rfl
  have d1 : HasStrictFDerivAt (fun p => (F₁ (sw p)).re) D₁ (y₀, x₀) :=
    Complex.reCLM.hasStrictFDerivAt.comp _ (HasStrictFDerivAt.comp (g := F₁) (y₀, x₀) (h1.restrictScalars ℝ) sw.hasStrictFDerivAt)
  have d2 : HasStrictFDerivAt (fun p => (F₂ (sw p)).re) D₂ (y₀, x₀) :=
    Complex.reCLM.hasStrictFDerivAt.comp _ (HasStrictFDerivAt.comp (g := F₂) (y₀, x₀) (h2.restrictScalars ℝ) sw.hasStrictFDerivAt)
  have df : HasStrictFDerivAt f (mk ∘L D₁.prod D₂) (y₀, x₀) := mk.hasStrictFDerivAt.comp _ (d1.prodMk d2)
  have hmk : ∀ a b : ℝ, mk (a, b) = 0 ↔ a = 0 ∧ b = 0 := fun a b => by
    have : mk (a, b) = ⟨a, b⟩ := rfl
    rw [this, Complex.ext_iff]; rfl
  have hinv : ((mk ∘L D₁.prod D₂) ∘L .inr ℝ ℝ ℂ).IsInvertible := by
    set l : ℂ →L[ℝ] ℂ := (mk ∘L D₁.prod D₂) ∘L .inr ℝ ℝ ℂ with hl
    have hinj : Function.Injective l.toLinearMap := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      have : mk (D₁ (0, v), D₂ (0, v)) = 0 := hv
      rw [hmk, hD₁, hD₂] at this
      simp only [Complex.ofReal_zero, mul_zero, add_zero] at this
      exact hi v this.1 this.2
    exact ⟨(LinearEquiv.ofInjectiveEndo l.toLinearMap hinj).toContinuousLinearEquiv, by ext <;> rfl⟩
  set ψ := df.implicitFunctionOfProdDomain hinv with hψ
  have hd := (df.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv).hasFDerivAt.hasDerivAt
  have hf0 : f (y₀, x₀) = 0 := (hmk _ _).2 ⟨z1, z2⟩
  have hev : ∀ᶠ y in 𝓝 y₀, (F₁ (ψ y, y)).re = 0 ∧ (F₂ (ψ y, y)).re = 0 := by
    filter_upwards [df.eventually_apply_implicitFunctionOfProdDomain hinv] with y hy
    rw [hf0] at hy
    exact (hmk _ _).1 hy
  have hv : ψ y₀ = x₀ := (df.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv).self_of_nhds.1 rfl
  refine ⟨ψ, _, hd, hv, ?_, ?_, hev⟩
  all_goals
    generalize (-((mk ∘L D₁.prod D₂) ∘L .inr ℝ ℝ ℂ).inverse ∘L ((mk ∘L D₁.prod D₂) ∘L .inl ℝ ℝ ℂ)) 1 = v at hd
    have hp : HasDerivAt (fun y : ℝ => (y, ψ y)) ((1 : ℝ), v) y₀ := (hasDerivAt_id y₀).prodMk hd
  · have h3 := (show HasFDerivAt (fun p => (F₁ (sw p)).re) D₁ ((fun y : ℝ => (y, ψ y)) y₀) by simpa only [hv] using d1.hasFDerivAt).comp_hasDerivAt y₀ hp
    have h4 := h3.unique ((hasDerivAt_const y₀ (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun y hy => hy.1))
    rw [hD₁] at h4; simpa using h4
  · have h3 := (show HasFDerivAt (fun p => (F₂ (sw p)).re) D₂ ((fun y : ℝ => (y, ψ y)) y₀) by simpa only [hv] using d2.hasFDerivAt).comp_hasDerivAt y₀ hp
    have h4 := h3.unique ((hasDerivAt_const y₀ (0 : ℝ)).congr_of_eventuallyEq (hev.mono fun y hy => hy.2))
    rw [hD₂] at h4; simpa using h4

end LevelCrossing.Bi
