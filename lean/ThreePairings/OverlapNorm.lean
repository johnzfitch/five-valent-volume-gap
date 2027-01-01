/-
"The Three Pairings on One State", Lemma 3.1, the norm bound on `α × β × γ × σ`: the product of two operators on the
overlapping pairs `(α, β)` and `(β, γ)` factors through two rectangular matrices of known norm.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker

namespace ThreePairings

open Matrix Finset
open scoped Kronecker Matrix.Norms.L2Operator

lemma norm_smul_one_le {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℝ} (hc : 0 ≤ c) :
    ‖(c : ℂ) • (1 : Matrix ι ι ℂ)‖ ≤ c := by
  rw [← diagonal_one, ← diagonal_smul, l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg hc).2 fun i => ?_
  simp [abs_of_nonneg hc]

lemma norm_le_sqrt_left {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : Aᴴ * A = (c : ℂ) • 1) : ‖A‖ ≤ √c := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq, ← l2_opNorm_conjTranspose_mul_self, h]
  exact norm_smul_one_le hc

lemma norm_le_sqrt_right {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {A : Matrix ι κ ℂ}
    {c : ℝ} (hc : 0 ≤ c) (h : A * Aᴴ = (c : ℂ) • 1) : ‖A‖ ≤ √c := by
  rw [← l2_opNorm_conjTranspose]
  exact norm_le_sqrt_left hc (by rwa [conjTranspose_conjTranspose])

lemma sum_left {α β γ σ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [Fintype γ] [DecidableEq γ] [Fintype σ]
    [DecidableEq σ] (P : Matrix (α × β) (α × β) ℂ) (Q : Matrix (β × γ) (β × γ) ℂ) (a : α) (q : β × γ) (s : σ)
    (p : α × β) (t : γ × σ) :
    ∑ z : α × β × γ × σ, (if a = z.1 ∧ s = z.2.2.2 then Q q (z.2.1, z.2.2.1) else 0) *
      (if z.2.2 = t then P (z.1, z.2.1) p else 0) = if s = t.2 then ∑ b, Q q (b, t.1) * P (a, b) p else 0 := by
  rw [Fintype.sum_prod_type, sum_eq_single a, Fintype.sum_prod_type]
  · split_ifs with h
    · refine sum_congr rfl fun b _ => ?_
      rw [sum_eq_single t]
      · simp [h]
      · intro z _ hz; simp [hz]
      · simp
    · refine sum_eq_zero fun b _ => sum_eq_zero fun z _ => ?_
      by_cases hz : z = t
      · subst hz; simp [h]
      · simp [hz]
  · intro z _ hz; simp [hz.symm]
  · simp

lemma sum_right {α β γ σ : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    [Fintype σ] [DecidableEq σ] (P : Matrix (α × β) (α × β) ℂ) (Q : Matrix (β × γ) (β × γ) ℂ) (a : α) (q : β × γ)
    (s s' : σ) (p : α × β) (g : γ) :
    ∑ z₁ : β × α × β, ∑ z₂ : (β × γ) × σ, (P (a, z₁.1) z₁.2 * (if (q, s) = z₂ then 1 else 0)) *
      (Q z₂.1 (z₁.1, g) * (if (z₁.2, z₂.2) = (p, s') then 1 else 0)) =
    if s = s' then ∑ b, Q q (b, g) * P (a, b) p else 0 := by
  have h : ∀ z₁ : β × α × β, ∑ z₂ : (β × γ) × σ, (P (a, z₁.1) z₁.2 * (if (q, s) = z₂ then 1 else 0)) *
      (Q z₂.1 (z₁.1, g) * (if (z₁.2, z₂.2) = (p, s') then 1 else 0)) =
      P (a, z₁.1) z₁.2 * (Q q (z₁.1, g) * (if (z₁.2, s) = (p, s') then 1 else 0)) := fun z₁ => by
    rw [sum_eq_single (q, s)]
    · simp
    · intro z _ hz; simp [hz.symm]
    · simp
  rw [sum_congr rfl fun z₁ _ => h z₁, Fintype.sum_prod_type]
  split_ifs with hs
  · refine sum_congr rfl fun b _ => ?_
    rw [sum_eq_single p]
    · simp [hs, mul_comm]
    · intro z _ hz; simp [hz]
    · simp
  · exact sum_eq_zero fun b _ => sum_eq_zero fun z _ => by simp [hs]

/-- The norm bound for two overlapping pairs. `x ↦ (x₁, x₂, x₃, x₄)` is any numbering of the states. -/
theorem overlap_core {α β γ σ ι : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [Fintype γ]
    [DecidableEq γ] [Fintype σ] [DecidableEq σ] [Fintype ι] [DecidableEq ι] (e : ι ≃ α × β × γ × σ)
    {P : Matrix (α × β) (α × β) ℂ} {Q : Matrix (β × γ) (β × γ) ℂ} {cP cQ : ℝ} (hcP : 0 ≤ cP) (hcQ : 0 ≤ cQ)
    (hP : ∀ i i', ∑ b, (P * Pᴴ) (i, b) (i', b) = if i = i' then (cP : ℂ) else 0)
    (hQ : ∀ i i', ∑ b, (Qᴴ * Q) (b, i) (b, i') = if i = i' then (cQ : ℂ) else 0)
    {P' Q' : Matrix ι ι ℂ}
    (hP' : ∀ x y, P' x y = if (e x).2.2 = (e y).2.2 then P ((e x).1, (e x).2.1) ((e y).1, (e y).2.1) else 0)
    (hQ' : ∀ x y, Q' x y = if (e x).1 = (e y).1 ∧ (e x).2.2.2 = (e y).2.2.2 then
      Q ((e x).2.1, (e x).2.2.1) ((e y).2.1, (e y).2.2.1) else 0) :
    ‖Q' * P'‖ ≤ √(cP * cQ) := by
  let A₀ : Matrix α (β × α × β) ℂ := fun a z => P (a, z.1) z.2
  let B₀ : Matrix ((β × γ) × β) γ ℂ := fun z g => Q z.1 (z.2, g)
  let A : Matrix ι ((β × α × β) × ((β × γ) × σ)) ℂ :=
    (A₀ ⊗ₖ (1 : Matrix ((β × γ) × σ) ((β × γ) × σ) ℂ)).submatrix
      (fun x => ((e x).1, (((e x).2.1, (e x).2.2.1), (e x).2.2.2))) id
  let B : Matrix ((β × α × β) × ((β × γ) × σ)) ι ℂ :=
    (B₀ ⊗ₖ (1 : Matrix ((α × β) × σ) ((α × β) × σ) ℂ)).submatrix
      (fun z => ((z.2.1, z.1.1), (z.1.2, z.2.2))) (fun x => ((e x).2.2.1, (((e x).1, (e x).2.1), (e x).2.2.2)))
  have hA₀ : A₀ * A₀ᴴ = (cP : ℂ) • 1 := by
    ext i i'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, ← hP]
    rfl
  have hB₀ : B₀ᴴ * B₀ = (cQ : ℂ) • 1 := by
    ext i i'
    rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm, Matrix.smul_apply, one_apply, smul_eq_mul, mul_ite,
      mul_one, mul_zero, ← hQ]
    rfl
  let e₁ : ι ≃ α × ((β × γ) × σ) :=
    e.trans ⟨fun x => (x.1, ((x.2.1, x.2.2.1), x.2.2.2)), fun x => (x.1, x.2.1.1, x.2.1.2, x.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₂ : ι ≃ γ × ((α × β) × σ) :=
    e.trans ⟨fun x => (x.2.2.1, ((x.1, x.2.1), x.2.2.2)), fun x => (x.2.1.1, x.2.1.2, x.1, x.2.2),
      fun _ => rfl, fun _ => rfl⟩
  let e₃ : (β × α × β) × ((β × γ) × σ) ≃ ((β × γ) × β) × ((α × β) × σ) :=
    ⟨fun z => ((z.2.1, z.1.1), (z.1.2, z.2.2)), fun z => ((z.1.2, z.2.1), (z.1.1, z.2.2)),
      fun _ => rfl, fun _ => rfl⟩
  have hA : A * Aᴴ = (cP : ℂ) • 1 := by
    change (A₀ ⊗ₖ 1).submatrix e₁ (Equiv.refl _) * ((A₀ ⊗ₖ 1).submatrix e₁ (Equiv.refl _))ᴴ = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, hA₀,
      conjTranspose_one, Matrix.one_mul, smul_kronecker, one_kronecker_one]
    ext x y; simp [one_apply]
  have hB : Bᴴ * B = (cQ : ℂ) • 1 := by
    change ((B₀ ⊗ₖ 1).submatrix e₃ e₂)ᴴ * (B₀ ⊗ₖ 1).submatrix e₃ e₂ = _
    rw [conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker, ← mul_kronecker_mul, hB₀,
      conjTranspose_one, Matrix.one_mul, smul_kronecker, one_kronecker_one]
    ext x y; simp [one_apply]
  have hAB : Q' * P' = A * B := by
    ext x y
    have hl : (Q' * P') x y = if (e x).2.2.2 = (e y).2.2.2 then
        ∑ b, Q ((e x).2.1, (e x).2.2.1) (b, (e y).2.2.1) * P ((e x).1, b) ((e y).1, (e y).2.1) else 0 := by
      rw [Matrix.mul_apply, ← e.symm.sum_comp]
      simp only [hP', hQ', Equiv.apply_symm_apply]
      exact sum_left _ _ _ _ _ _ _
    have hr : (A * B) x y = if (e x).2.2.2 = (e y).2.2.2 then
        ∑ b, Q ((e x).2.1, (e x).2.2.1) (b, (e y).2.2.1) * P ((e x).1, b) ((e y).1, (e y).2.1) else 0 := by
      have hz : (A * B) x y = ∑ z₁, ∑ z₂, A x (z₁, z₂) * B (z₁, z₂) y   := by
        rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have hA1 : ∀ z₁ z₂, A x (z₁, z₂) = P ((e x).1, z₁.1) z₁.2 *
          (if (((e x).2.1, (e x).2.2.1), (e x).2.2.2) = z₂ then 1 else 0) := fun _ _ => rfl
      have hB1 : ∀ z₁ z₂, B (z₁, z₂) y = Q z₂.1 (z₁.1, (e y).2.2.1) *
          (if (z₁.2, z₂.2) = (((e y).1, (e y).2.1), (e y).2.2.2) then 1 else 0) := fun _ _ => rfl
      rw [hz]
      simp only [hA1, hB1]
      exact sum_right _ _ _ _ _ _ _ _
    rw [hl, hr]
  rw [hAB, Real.sqrt_mul hcP]
  exact (l2_opNorm_mul A B).trans
    (mul_le_mul (norm_le_sqrt_right hcP hA) (norm_le_sqrt_left hcQ hB) (norm_nonneg _) (Real.sqrt_nonneg _))

end ThreePairings
