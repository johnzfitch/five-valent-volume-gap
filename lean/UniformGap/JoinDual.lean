/-
Helper for `Join`: the duality step of Lemma 4.1, for general real matrices with positive weights.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Analysis.RCLike.Basic

namespace UniformGap.JoinAux

open Finset Module

/-- **Duality.** If `⟨φ, r⟩² ≤ c ∑ⱼ (K* φ)ⱼ² / ωⱼ` for every `φ`, then `K ψ = r` has a solution with
`∑ⱼ ωⱼ ψⱼ² ≤ c`: the minimiser is `ω⁻¹ K* φ` with `K ω⁻¹ K* φ = r`. -/
theorem weighted_min {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] (K : ι → κ → ℝ)
    {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) (r : ι → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ φ : ι → ℝ, (∑ i, φ i * r i) ^ 2 ≤ c * ∑ j, (∑ i, K i j * φ i) ^ 2 / ω j) :
    ∃ ψ : κ → ℝ, (∀ i, ∑ j, K i j * ψ j = r i) ∧ ∑ j, ω j * ψ j ^ 2 ≤ c := by
  let G : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) :=
    { toFun := fun φ i => ∑ j, K i j * ((∑ i', K i' j * φ i') / ω j)
      map_add' := fun φ φ' => by
        funext i
        simp only [Pi.add_apply, mul_add, sum_add_distrib, add_div]
      map_smul' := fun t φ => by
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        have : ∑ i', K i' j * (t * φ i') = t * ∑ i', K i' j * φ i' := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
        rw [this]; ring }
  have hG : ∀ φ i, G φ i = ∑ j, K i j * ((∑ i', K i' j * φ i') / ω j) := fun _ _ => rfl
  have hquad : ∀ φ φ' : ι → ℝ, ∑ i, φ i * G φ' i =
      ∑ j, (∑ i, K i j * φ i) * (∑ i, K i j * φ' i) / ω j := fun φ φ' => by
    rw [sum_congr rfl fun i _ => by rw [hG, mul_sum], sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_div_assoc, sum_mul]
    exact sum_congr rfl fun i _ => by ring
  have hr : r ∈ LinearMap.range G := by
    by_contra hr
    obtain ⟨f, hf, hf0⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hr inferInstance
    set φ : ι → ℝ := fun i => f (Pi.single i 1) with hφ
    have hfx : ∀ x : ι → ℝ, f x = ∑ i, φ i * x i := fun x => by
      rw [LinearMap.pi_apply_eq_sum_univ f x]
      refine sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, mul_comm, hφ]
      congr 2
      funext j
      simp [Pi.single_apply, eq_comm]
    have h0 : ∑ i, φ i * G φ i = 0 := by
      rw [← hfx]
      have : f (G φ) ∈ (LinearMap.range G).map f := ⟨G φ, ⟨φ, rfl⟩, rfl⟩
      rwa [hf0, Submodule.mem_bot] at this
    rw [hquad] at h0
    have h1 := h φ
    have e : ∑ j, (∑ i, K i j * φ i) ^ 2 / ω j = 0 := by
      rw [← h0]; exact sum_congr rfl fun j _ => by rw [sq]
    rw [e, mul_zero] at h1
    exact hf ((hfx r).trans (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h1 (sq_nonneg _))))
  obtain ⟨φ, hφ⟩ := hr
  refine ⟨fun j => (∑ i, K i j * φ i) / ω j, fun i => by rw [← hφ, hG], ?_⟩
  have e : ∑ j, ω j * ((∑ i, K i j * φ i) / ω j) ^ 2 = ∑ j, (∑ i, K i j * φ i) ^ 2 / ω j :=
    sum_congr rfl fun j _ => by have := (hω j).ne'; field_simp
  have e2 : ∑ i, φ i * r i = ∑ j, (∑ i, K i j * φ i) ^ 2 / ω j := by
    rw [← hφ, hquad]; exact sum_congr rfl fun j _ => by rw [sq]
  have h1 := h φ
  rw [e2] at h1
  rw [e]
  set q := ∑ j, (∑ i, K i j * φ i) ^ 2 / ω j
  by_contra hlt
  push Not at hlt
  nlinarith

end UniformGap.JoinAux
