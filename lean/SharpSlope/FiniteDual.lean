/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the resonant part
of least norm and its bound by lifts to the exterior, for a finite second chain `y`. The proofs are those
of `ThreeSpin/InverseDual.lean`.
-/
import SharpSlope.FiniteRow
import ThreeSpin.InverseDual

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

section Dual

variable {a b m : ℕ} {M : ℤ} {y : ℕ → ℝ} {ξ : Matrix (Fin (b + 1)) (Fin (b + 1)) ℝ}
  {χ : Matrix (Fin (a + 1)) (Fin (a + 1)) ℝ}

lemma genSolve_self (hab : a < b) (hpar : a % 2 = b % 2)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    raySolve hab ξ χ (genZ y b m a ψ) (fun l => invHat ξ χ ψ (matchIx hab l) l) = ψ :=
  solve_hat hξ hχ (nodeMatch hab hpar) ψ

/-- A vector off the sources is orthogonal to a source vector. -/
lemma gen_pair_off (hab : a < b) (hpar : a % 2 = b % 2)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (hψ : OnSrc m M ψ)
    {e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (he : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)),
      Src m a M i j → e i j = 0) {h : Fin (a + 1) → ℝ}
    (hh : ∀ l, ∑ i, ∑ j, e i j * (ξ (matchIx hab l) i * χ l j) = h l) :
    ∑ l, invHat ξ χ ψ (matchIx hab l) l * h l =
      -∑ i, ∑ j, raySolve hab ξ χ (genZ y b m a ψ) (fun _ => 0) i j * e i j := by
  have h0 : ∑ i, ∑ j, ψ i j * e i j = 0 :=
    sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      by_cases hs : Src m a M i j
      · rw [he i j hs, mul_zero]
      · rw [hψ i j hs, zero_mul]
  set h₀ : Fin (a + 1) → ℝ := fun l => invHat ξ χ ψ (matchIx hab l) l
  have e1 : ∀ i j, ψ i j = raySolve hab ξ χ (genZ y b m a ψ) (fun _ => 0) i j +
      ∑ l, h₀ l * (ξ (matchIx hab l) i * χ l j) := fun i j => by
    rw [← raySolve_split, genSolve_self hab hpar hξ hχ ψ]
  have e2 : ∑ l, h₀ l * h l = ∑ i, ∑ j, (∑ l, h₀ l * (ξ (matchIx hab l) i * χ l j)) * e i j := by
    simp_rw [← hh, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by ring
  have e3 : ∑ i, ∑ j, (∑ l, h₀ l * (ξ (matchIx hab l) i * χ l j)) * e i j +
      ∑ i, ∑ j, raySolve hab ξ χ (genZ y b m a ψ) (fun _ => 0) i j * e i j =
      ∑ i, ∑ j, ψ i j * e i j := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by linear_combination -e i j * e1 i j
  rw [e2]; linarith

/-- **The resonant part of least norm.** -/
theorem gen_min_data (hab : a < b) (hpar : a % 2 = b % 2)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (hψ : OnSrc m M ψ)
    (V : Submodule ℝ (Fin (a + 1) → ℝ)) (hV : ∀ j : Fin (a + 1), odd' m a M 0 j →
      ¬Src m a M 0 j → (fun l => ξ (matchIx hab l) 0 * χ l j) ∈ V) :
    ∃ h ∈ V, (∀ j : Fin (a + 1), odd' m a M 0 j → ¬Src m a M 0 j →
        raySolve hab ξ χ (genZ y b m a ψ) h 0 j = 0) ∧
      ∑ l, h l ^ 2 = ∑ l, invHat ξ χ ψ (matchIx hab l) l * h l := by
  obtain ⟨h, h1, h2⟩ := proj_exists V fun l => invHat ξ χ ψ (matchIx hab l) l
  refine ⟨h, h1, fun j j1 j2 => ?_, ?_⟩
  · have e1 := h2 _ (hV j j1 j2)
    have e2 : raySolve hab ξ χ (genZ y b m a ψ) (fun l => invHat ξ χ ψ (matchIx hab l) l) 0 j = 0 := by
      rw [genSolve_self hab hpar hξ hχ]; exact hψ 0 j j2
    rw [raySolve_split] at e2 ⊢
    simp_rw [sub_mul] at e1
    rw [sum_sub_distrib] at e1
    linarith
  · have e1 := h2 h h1
    simp_rw [sub_mul] at e1
    rw [sum_sub_distrib] at e1
    simp_rw [sq]; linarith

/-- **The bound by lifts to the exterior.** -/
theorem gen_lift_data (hab : a < b) (hpar : a % 2 = b % 2) (hm : 1 ≤ m)
    (hξ : EigBasis (stark (b + 1) m) (fun k => nd b k) ξ) (h0 : ∀ k, ξ k 0 ≠ 0)
    (hχ : EigBasis (jacobi (a + 1) y) (fun k => nd a k) χ)
    (V : Submodule ℝ (Fin (a + 1) → ℝ)) (hV : ∀ j : Fin (a + 1), odd' m a M 0 j →
      ¬Src m a M 0 j → (fun l => ξ (matchIx hab l) 0 * χ l j) ∈ V) {W : ℝ} (hW : 0 ≤ W)
    (lft : ∀ h ∈ V, ∃ e : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ,
      (∀ (i : Fin (b + 1)) (j : Fin (a + 1)), Src m a M i j → e i j = 0) ∧
      (∀ l, ∑ i, ∑ j, e i j * (ξ (matchIx hab l) i * χ l j) = h l) ∧
      ∑ i : Fin (b + 1), ∑ j, cas m i * e i j ^ 2 ≤ W * ∑ l, h l ^ 2)
    (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (hψ : OnSrc m M ψ) :
    ∃ h : Fin (a + 1) → ℝ, (∀ j : Fin (a + 1), odd' m a M 0 j → ¬Src m a M 0 j →
        raySolve hab ξ χ (genZ y b m a ψ) h 0 j = 0) ∧
      ∑ l, h l ^ 2 ≤ cp ^ 2 * W / Dlt b m * sqn (genZ y b m a ψ) := by
  obtain ⟨h, h1, h2, h3⟩ := gen_min_data hab hpar hξ hχ hψ V hV
  refine ⟨h, h2, ?_⟩
  obtain ⟨e, e1, e2, e3⟩ := lft h h1
  rw [gen_pair_off hab hpar hξ hχ hψ e1 e2] at h3
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hD : 0 < Dlt b m := by unfold Dlt; positivity
  set r := genZ y b m a ψ
  set p := raySolve hab ξ χ r (fun _ => 0)
  set H := ∑ l, h l ^ 2
  have hr := sqn_nonneg r
  have hH : 0 ≤ H := sum_nonneg fun _ _ => sq_nonneg _
  have hp : ∑ i : Fin (b + 1), ∑ j, p i j ^ 2 / cas m i ≤ cp ^ 2 * sqn r / Dlt b m := by
    have := gen_weighted_le hab hpar hm hξ h0 hχ r (fun _ => 0) (L := 0) le_rfl (by simp)
    rwa [zero_add] at this
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (b + 1) × Fin (a + 1)))
    (fun q => p q.1 q.2 / √(cas m q.1)) (fun q => √(cas m q.1) * e q.1 q.2)
  simp only [Fintype.sum_prod_type] at hcs
  have k1 : ∑ i : Fin (b + 1), ∑ j, p i j / √(cas m i) * (√(cas m i) * e i j) =
      ∑ i, ∑ j, p i j * e i j := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    have := (Real.sqrt_pos.2 (cas_pos hm i)).ne'
    field_simp
  have k2 : ∑ i : Fin (b + 1), ∑ j, (p i j / √(cas m i)) ^ 2 =
      ∑ i : Fin (b + 1), ∑ j, p i j ^ 2 / cas m i :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [div_pow, Real.sq_sqrt (cas_pos hm i).le]
  have k3 : ∑ i : Fin (b + 1), ∑ j, (√(cas m i) * e i j) ^ 2 =
      ∑ i : Fin (b + 1), ∑ j, cas m i * e i j ^ 2 :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [mul_pow, Real.sq_sqrt (cas_pos hm i).le]
  rw [k1, k2, k3] at hcs
  have key : H ^ 2 ≤ (cp ^ 2 * sqn r / Dlt b m) * (W * H) := by
    rw [h3, neg_sq]
    refine hcs.trans (mul_le_mul hp (by rw [← h3]; exact e3)
      (sum_nonneg fun i _ => sum_nonneg fun j _ =>
        mul_nonneg (cas_pos hm i).le (sq_nonneg _)) (by positivity))
  rcases hH.eq_or_lt with h' | h'
  · rw [← h']; positivity
  · refine le_of_mul_le_mul_left ?_ h'
    calc H * H = H ^ 2 := by ring
      _ ≤ _ := key
      _ = _ := by ring

end Dual

end SharpSlope
