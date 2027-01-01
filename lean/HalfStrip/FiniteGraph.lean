/-
The graph of the finite operator is a linear space, and subsequences of grids are grids.
-/
import HalfStrip.DomainDefs

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology

theorem stepFun_add (S : ℕ) (A : Finset (ℤ × ℤ)) (b : Bool) (ξ η : ℤ × ℤ → ℝ) :
    stepFun S A b (ξ + η) = stepFun S A b ξ + stepFun S A b η := by
  funext x
  simp only [stepFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hx : x ∈ cell S p <;> simp [hx, add_div]

theorem stepFun_smul (S : ℕ) (A : Finset (ℤ × ℤ)) (b : Bool) (r : ℝ) (ξ : ℤ × ℤ → ℝ) :
    stepFun S A b (r • ξ) = r • stepFun S A b ξ := by
  funext x
  simp only [stepFun, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hx : x ∈ cell S p <;> simp [hx, mul_div_assoc]

theorem finiteOp_add (S o₂ o₃ o₄ o₅ : ℕ) (ξ η : ℤ × ℤ → ℝ) :
    finiteOp S o₂ o₃ o₄ o₅ (ξ + η) = finiteOp S o₂ o₃ o₄ o₅ ξ + finiteOp S o₂ o₃ o₄ o₅ η := by
  funext p
  simp only [finiteOp, Pi.add_apply, ← Finset.sum_add_distrib, mul_add]

theorem finiteOp_smul (S o₂ o₃ o₄ o₅ : ℕ) (r : ℝ) (ξ : ℤ × ℤ → ℝ) :
    finiteOp S o₂ o₃ o₄ o₅ (r • ξ) = r • finiteOp S o₂ o₃ o₄ o₅ ξ := by
  funext p
  simp only [finiteOp, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun q _ => by ring

/-- The graph of the finite operator is its own linear span. -/
theorem mem_span_finiteGraph {S o₂ o₃ o₄ o₅ : ℕ} {q : H × H} :
    q ∈ Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅) ↔ q ∈ finiteGraph S o₂ o₃ o₄ o₅ := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem x hx => exact hx
  | zero =>
    refine ⟨0, ?_, ?_⟩
    · have h1 : stepFun S (gridSite S o₂ o₃ o₄ o₅) true 0 = 0 := by simpa using stepFun_smul S (gridSite S o₂ o₃ o₄ o₅) true 0 0
      rw [h1]
      exact Lp.coeFn_zero ℝ 2 _
    · have h1 : finiteOp S o₂ o₃ o₄ o₅ 0 = 0 := by simpa using finiteOp_smul S o₂ o₃ o₄ o₅ 0 0
      have h2 : stepFun S (gridSite S o₂ o₃ o₄ o₅) false 0 = 0 := by simpa using stepFun_smul S (gridSite S o₂ o₃ o₄ o₅) false 0 0
      rw [h1, h2]
      exact Lp.coeFn_zero ℝ 2 _
  | add x y _ _ hx hy =>
    obtain ⟨ξ, h1, h2⟩ := hx
    obtain ⟨η, h3, h4⟩ := hy
    refine ⟨ξ + η, ?_, ?_⟩
    · rw [stepFun_add]
      exact (Lp.coeFn_add x.1 y.1).trans (h1.add h3)
    · rw [finiteOp_add, stepFun_add]
      exact (Lp.coeFn_add x.2 y.2).trans (h2.add h4)
  | smul r x _ hx =>
    obtain ⟨ξ, h1, h2⟩ := hx
    refine ⟨r • ξ, ?_, ?_⟩
    · rw [stepFun_smul]
      exact (Lp.coeFn_smul r x.1).trans (h1.const_smul r)
    · rw [finiteOp_smul, stepFun_smul]
      exact (Lp.coeFn_smul r x.2).trans (h2.const_smul r)

/-- A subsequence of a sequence of grids. -/
theorem Grids.comp {m dn : ℕ} {lam : ℤ} {c : ℝ} {S : ℕ → ℕ} {o : ℕ → Fin 4 → ℕ} (h : Grids m dn lam c S o) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) : Grids m dn lam c (S ∘ φ) (o ∘ φ) :=
  ⟨fun k => h.family (φ k), h.large.comp hφ.tendsto_atTop, h.ratio.comp hφ.tendsto_atTop⟩

end HalfStrip
