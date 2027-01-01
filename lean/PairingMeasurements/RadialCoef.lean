/-
The coefficients of the products `z_i(s)` with respect to an eigenfunction of the second Casimir: as polynomials in `s` they have a closed form, because both sides satisfy the
same recursion in `s`.
-/
import PairingMeasurements.RadialLadder

namespace PairingMeasurements.Radial

open Finset Polynomial

/-- Two polynomials with the same first-order recursion are proportional. -/
lemma proportional {p q : ℝ[X]} {g h : ℝ → ℝ} {s₀ : ℝ} (hg : ∀ s, s₀ ≤ s → g s ≠ 0) (hq : ∀ s, s₀ ≤ s → q.eval s ≠ 0)
    (h1 : ∀ s, g s * p.eval (s + 1) = h s * p.eval s) (h2 : ∀ s, g s * q.eval (s + 1) = h s * q.eval s) : ∃ c : ℝ, ∀ s, p.eval s = c * q.eval s := by
  have h3 : ∀ m : ℕ, p.eval (s₀ + m) * q.eval s₀ = p.eval s₀ * q.eval (s₀ + m) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have hm : (0 : ℝ) ≤ m := m.cast_nonneg
      have hg' := hg (s₀ + m) (by linarith)
      have a := h1 (s₀ + m)
      have b := h2 (s₀ + m)
      push_cast
      rw [← add_assoc]
      refine mul_left_cancel₀ hg' ?_
      linear_combination q.eval s₀ * a - p.eval s₀ * b + h (s₀ + m) * ih
  have h4 : p * C (q.eval s₀) - C (p.eval s₀) * q = 0 := by
    refine eq_zero_of_infinite_isRoot _ ((Set.infinite_range_of_injective (f := fun m : ℕ => s₀ + (m : ℝ)) fun a b h => ?_).mono ?_)
    · exact_mod_cast add_left_cancel h
    · rintro _ ⟨m, rfl⟩
      change IsRoot _ _
      simp only [IsRoot, eval_sub, eval_mul, eval_C]
      rw [h3 m, sub_self]
  refine ⟨p.eval s₀ / q.eval s₀, fun s => ?_⟩
  have h5 := congrArg (eval s) h4
  simp only [eval_sub, eval_mul, eval_C, eval_zero] at h5
  have h6 := hq s₀ le_rfl
  field_simp
  linarith

namespace Dat

variable (D : Dat)

/-- `z_i(s)` as a polynomial. -/
noncomputable def zp (i : ℕ) : ℝ[X] := (∏ j ∈ range i, (Polynomial.C (D.al + 1 + j) - X)) * ∏ j ∈ Ico i D.n, (Polynomial.C (D.al + 1 + j) + X)

lemma eval_zp (i : ℕ) (s : ℝ) : (D.zp i).eval s = D.z i s := by
  unfold zp z; simp [eval_prod]

/-- The closed form of the coefficients, `i₀ + i₁ + 1 = n`. -/
noncomputable def cf (i₀ i₁ : ℕ) (s : ℝ) : ℝ := (D.A + s) * ((∏ j ∈ range i₀, (s - D.be + j)) * ∏ j ∈ range i₁, (D.C - s - j))

/-- The spin `k` of the eigenfunction with the numbers `i₀, i₁`. -/
noncomputable def kay (i₀ : ℕ) : ℝ := i₀ - D.be - 1 + D.sig

lemma cf_succ (i₀ i₁ : ℕ) (s : ℝ) : (s - D.be) * (D.C - s) * (D.A + s) * D.cf i₀ i₁ (s + 1) = (D.C - s - i₁) * (s - D.be + i₀) * (D.A + s + 1) * D.cf i₀ i₁ s := by
  have h1 : (s - D.be) * ∏ j ∈ range i₀, (s + 1 - D.be + j) = (∏ j ∈ range i₀, (s - D.be + j)) * (s - D.be + i₀) := by
    rw [← prod_range_succ, prod_range_succ']
    simp only [Nat.cast_zero, add_zero]
    rw [mul_comm]
    congr 1
    exact prod_congr rfl fun j _ => by push_cast; ring
  have h2 : (D.C - s) * ∏ j ∈ range i₁, (D.C - (s + 1) - j) = (∏ j ∈ range i₁, (D.C - s - j)) * (D.C - s - i₁) := by
    rw [← prod_range_succ, prod_range_succ']
    simp only [Nat.cast_zero, sub_zero]
    rw [mul_comm]
    congr 1
    exact prod_congr rfl fun j _ => by push_cast; ring
  unfold cf
  calc _ = (D.A + s) * (D.A + (s + 1)) * (((s - D.be) * ∏ j ∈ range i₀, (s + 1 - D.be + j)) * ((D.C - s) * ∏ j ∈ range i₁, (D.C - (s + 1) - j))) := by ring
    _ = _ := by rw [h1, h2]; ring

/-- An eigenfunction of the second Casimir. -/
structure Eig (P : ℕ → ℝ) (i₀ i₁ : ℕ) : Prop where
  sum : i₀ + i₁ + 1 = D.n
  eq : ∀ i, i < D.n → D.opV P i = D.kay i₀ * (D.kay i₀ + 1) * P i

variable {D} {W P : ℕ → ℝ} {i₀ i₁ : ℕ}

lemma kay_factor (h : i₀ + i₁ + 1 = D.n) (s : ℝ) : D.kay i₀ * (D.kay i₀ + 1) - (D.sig - s) * (D.sig - s - 1) = (D.C - s - i₁) * (s - D.be + i₀) := by
  have : (D.n : ℝ) = i₀ + i₁ + 1 := by exact_mod_cast h.symm
  unfold kay sig A
  rw [this]; ring

/-- **The coefficients** of `z(s)` have the closed form. -/
theorem coef (hW : D.Weight W) (hP : D.Eig P i₀ i₁) : ∃ c : ℝ, ∀ s, ∑ i ∈ range D.n, W i * P i * D.z i s = c * D.cf i₀ i₁ s := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ[X], ∀ s, p.eval s = ∑ i ∈ range D.n, W i * P i * D.z i s :=
    ⟨∑ i ∈ range D.n, Polynomial.C (W i * P i) * D.zp i, fun s => by simp only [eval_finsetSum, eval_mul, eval_C, eval_zp]⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ[X], ∀ s, q.eval s = D.cf i₀ i₁ s :=
    ⟨(Polynomial.C D.A + X) * ((∏ j ∈ range i₀, (X - Polynomial.C D.be + Polynomial.C (j : ℝ))) * ∏ j ∈ range i₁, (Polynomial.C D.C - X - Polynomial.C (j : ℝ))), fun s => by unfold cf; simp [eval_prod]⟩
  have key : ∀ s, (s - D.be) * (D.C - s) * (D.A + s) * p.eval (s + 1) = (D.C - s - i₁) * (s - D.be + i₀) * (D.A + s + 1) * p.eval s := fun s => by
    have h1 := symm hW P fun i => D.z i s
    have h2 : ∑ i ∈ range D.n, W i * D.opV P i * D.z i s = D.kay i₀ * (D.kay i₀ + 1) * p.eval s := by
      rw [hp, mul_sum]
      exact sum_congr rfl fun i hi => by rw [hP.eq i (mem_range.1 hi)]; ring
    have h3 : (∑ i ∈ range D.n, W i * P i * D.opV (fun i => D.z i s) i) * (D.A + s + 1) =
        (D.sig - s) * (D.sig - s - 1) * (D.A + s + 1) * p.eval s + (s - D.be) * (D.C - s) * (D.A + s) * p.eval (s + 1) := by
      rw [hp, hp, mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      rw [D.ladder (mem_range.1 hi), D.z_shift (mem_range.1 hi)]; ring
    have h4 := kay_factor hP.sum s
    rw [← h1, h2] at h3
    linear_combination -h3 + (D.A + s + 1) * p.eval s * h4
  have h0 := D.al_nonneg
  have hb := abs_le.1 D.hbe
  have hA : 0 ≤ D.A := add_nonneg h0 D.n.cast_nonneg
  have hC : 0 ≤ D.C := hA.trans D.hC
  have g1 : ∀ s, D.al + D.C + 1 ≤ s → (s - D.be) * (D.C - s) * (D.A + s) ≠ 0 := fun s hs =>
    mul_ne_zero (mul_ne_zero (sub_pos.2 (by linarith)).ne' (sub_neg.2 (by linarith)).ne) (by linarith)
  have g2 : ∀ s, D.al + D.C + 1 ≤ s → q.eval s ≠ 0 := fun s hs => by
    rw [hq]
    unfold cf
    refine mul_ne_zero (by linarith) (mul_ne_zero (prod_ne_zero_iff.2 fun j _ => ?_) (prod_ne_zero_iff.2 fun j _ => ?_)) <;>
    · have : (0 : ℝ) ≤ j := j.cast_nonneg
      intro h; linarith
  obtain ⟨c, hc⟩ := proportional g1 g2 key fun s => by rw [hq, hq]; exact D.cf_succ i₀ i₁ s
  exact ⟨c, fun s => by rw [← hp, hc, hq]⟩

end Dat

end PairingMeasurements.Radial
