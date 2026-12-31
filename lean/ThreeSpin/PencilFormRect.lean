/-
Helpers for `ThreeSpin.PencilForm`: the operator `X ⊗ 1 + 1 ⊗ Y` on the rectangle, with the chain of the
pair and the column operator of the pencil, is injective for mixed parities (`rect_zero`).
-/
import ThreeSpin.PencilFormRat
import ThreeSpin.PencilFormFrame
import VolumeGap.HeronStarkKron

namespace ThreeSpin

namespace PForm

open Finset Matrix VolumeGap

/-- The row of a Jacobi matrix. -/
lemma jacobi_row (n : ℕ) (L : ℕ → ℝ) (F : ℕ → ℂ) (hF : F (n + 1) = 0) (i : Fin (n + 1)) :
    ∑ i' : Fin (n + 1), (jacobi (n + 1) L i i' : ℂ) * F i' =
      (if (i : ℕ) = 0 then 0 else (L i : ℂ) * F (i - 1)) + (L (i + 1) : ℂ) * F (i + 1) := by
  have h : ∀ i' : Fin (n + 1), (jacobi (n + 1) L i i' : ℂ) * F i' =
      (if (i' : ℕ) + 1 = i then (L i : ℂ) * F (i - 1) else 0) +
        if (i' : ℕ) = i + 1 then (L (i + 1) : ℂ) * F (i + 1) else 0 := by
    intro i'
    unfold jacobi
    by_cases h1 : (i' : ℕ) = i + 1
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_left h1, h1, zero_add]
    · by_cases h2 : (i : ℕ) = i' + 1
      · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h2.symm, ite_eq_right h1, add_zero, h2, Nat.add_sub_cancel]
      · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (Ne.symm h2), ite_eq_right h1]; simp
  rw [sum_congr rfl fun i' _ => h i', sum_add_distrib]
  congr 1
  · split_ifs with h0
    · exact sum_eq_zero fun i' _ => ite_eq_right (by omega)
    · rw [sum_eq_single (⟨i - 1, by omega⟩ : Fin (n + 1)) (fun i' _ h' => ite_eq_right fun h2 => h' (Fin.ext (by
        dsimp only; omega))) (by simp), ite_eq_left (by dsimp only; omega)]
  · by_cases h1 : (i : ℕ) + 1 = n + 1
    · rw [h1, hF, mul_zero]
      exact sum_eq_zero fun i' _ => by simp
    · rw [sum_eq_single (⟨i + 1, by omega⟩ : Fin (n + 1)) (fun i' _ h' => ite_eq_right fun h2 => h' (Fin.ext h2))
        (by simp), ite_eq_left rfl]

/-- **The operator on the rectangle is injective in mixed parities.** -/
theorem rect_zero {n a : ℕ} (hmix : (n + a) % 2 = 1) {m : ℝ} (hm : 0 ≤ m) {D : ℂ}
    (hD : ∀ i : ℕ, 1 ≤ i → i ≤ a → (D + 2 - 2 * i) ^ 2 - 1 ≠ 0) {lo up : ℕ → ℂ}
    (hs : ∀ i < a, lo i * up i = sY a D (i + 1)) (hlo : ∀ j < a, lo j ≠ 0) {f : ℕ → ℕ → ℂ}
    (h1 : ∀ i j, n < i → f i j = 0) (h2 : ∀ i j, a < j → f i j = 0)
    (h : ∀ i j, i ≤ n → j ≤ a → (if i = 0 then 0 else (starkLink (n + 1) m i : ℂ) * f (i - 1) j) +
      (starkLink (n + 1) m (i + 1) : ℂ) * f (i + 1) j + (if j = 0 then 0 else up (j - 1) * f i (j - 1)) +
        lo j * f i (j + 1) = 0) : ∀ i j, f i j = 0 := by
  obtain ⟨χ, c1, -, c3⟩ := stark_exists_orthonormal (n + 1) hm
  have hJ : ∀ (k i' : Fin (n + 1)), ∑ i, (χ k i : ℂ) * (jacobi (n + 1) (starkLink (n + 1) m) i i' : ℂ) =
      (starkNode (n + 1) k : ℂ) * χ k i' := by
    intro k i'
    have e := congrFun (c1 k) i'
    rw [stark_eq_jacobi, mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at e
    have e' := congrArg Complex.ofReal e
    rw [Complex.ofReal_mul, Complex.ofReal_sum] at e'
    rw [← e']
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.ofReal_mul, mul_comm, ← (jacobi_isHermitian (n + 1) (starkLink (n + 1) m)).apply i i']
    rfl
  have hg : ∀ (k : Fin (n + 1)) (j : ℕ), ∑ i : Fin (n + 1), (χ k i : ℂ) * f i j = 0 := by
    intro k j
    set g : ℕ → ℂ := fun j => ∑ i : Fin (n + 1), (χ k i : ℂ) * f i j with hgdef
    have hrec : ∀ j ≤ a, ((-starkNode (n + 1) k : ℝ) : ℂ) * g j =
        (if j = 0 then 0 else up (j - 1) * g (j - 1)) + lo j * g (j + 1) := by
      intro j hj
      have e : ∑ i : Fin (n + 1), (χ k i : ℂ) * (∑ i' : Fin (n + 1),
          (jacobi (n + 1) (starkLink (n + 1) m) i i' : ℂ) * f i' j) = (starkNode (n + 1) k : ℂ) * g j := by
        simp only [mul_sum, hgdef]
        rw [sum_comm]
        refine sum_congr rfl fun i' _ => ?_
        rw [← mul_assoc, ← hJ, sum_mul]
        exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i : Fin (n + 1), (χ k i : ℂ) * ((∑ i' : Fin (n + 1),
          (jacobi (n + 1) (starkLink (n + 1) m) i i' : ℂ) * f i' j) +
          ((if j = 0 then 0 else up (j - 1) * f i (j - 1)) + lo j * f i (j + 1))) = 0 := by
        refine sum_eq_zero fun i _ => ?_
        rw [jacobi_row n _ (fun i => f i j) (h1 _ _ (by omega)), ← add_assoc, h i j (by omega) hj, mul_zero]
      simp only [mul_add, sum_add_distrib] at e2
      rw [e] at e2
      have e3 : ∑ i : Fin (n + 1), (χ k i : ℂ) * (if j = 0 then 0 else up (j - 1) * f i (j - 1)) =
          if j = 0 then 0 else up (j - 1) * g (j - 1) := by
        split_ifs
        · simp
        · simp only [hgdef, mul_sum]; exact sum_congr rfl fun i _ => by ring
      have e4 : ∑ i : Fin (n + 1), (χ k i : ℂ) * (lo j * f i (j + 1)) = lo j * g (j + 1) := by
        simp only [hgdef, mul_sum]; exact sum_congr rfl fun i _ => by ring
      rw [e3, e4] at e2
      push_cast
      linear_combination -e2
    by_cases hj : j ≤ a
    · refine cP_zero (n := a) (lo := lo) (up := up) (x := ((-starkNode (n + 1) k : ℝ) : ℂ)) (g := g) ?_ ?_ ?_
        hlo ?_ j hj
      · exact sum_eq_zero fun i _ => by rw [h2 _ _ (by omega), mul_zero]
      · have := hrec 0 (Nat.zero_le _); rwa [ite_eq_left rfl, zero_add] at this
      · intro j hj; have := hrec (j + 1) hj; rwa [ite_eq_right (by omega), Nat.add_sub_cancel] at this
      · have hc : ∀ i ≤ a + 1, cP (fun i => lo (i - 1) * up (i - 1)) ((-starkNode (n + 1) k : ℝ) : ℂ) i =
            cP (sY a D) ((-starkNode (n + 1) k : ℝ) : ℂ) i := by
          intro i
          induction i using Nat.twoStepInduction with
          | zero => intro _; rfl
          | one => intro _; rfl
          | more i a0 a1 =>
            intro hi
            rw [cP_two, cP_two, a0 (by omega), a1 (by omega), Nat.add_sub_cancel, hs i (by omega)]
        rw [hc _ le_rfl, cP_node a hD, Complex.ofReal_ne_zero, prod_ne_zero_iff]
        intro l _ h0
        unfold starkNode at h0
        push_cast at h0
        have h3 : (2 * (k : ℕ) + 2 * l : ℝ) = n + a := by linarith
        have h4 : 2 * (k : ℕ) + 2 * l = n + a := by exact_mod_cast h3
        omega
    · exact sum_eq_zero fun i _ => by rw [h2 _ _ (by omega), mul_zero]
  intro i j
  by_cases hi : i ≤ n
  swap
  · exact h1 _ _ (by omega)
  have e : ∑ k, (χ k ⟨i, by omega⟩ : ℂ) * ∑ i' : Fin (n + 1), (χ k i' : ℂ) * f i' j = f i j := by
    simp only [mul_sum]
    rw [sum_comm]
    have : ∀ i' : Fin (n + 1), ∑ k, (χ k ⟨i, by omega⟩ : ℂ) * ((χ k i' : ℂ) * f i' j) =
        (if (⟨i, by omega⟩ : Fin (n + 1)) = i' then 1 else 0) * f i' j := by
      intro i'
      have := congrArg Complex.ofReal (c3 ⟨i, by omega⟩ i')
      rw [Complex.ofReal_sum] at this
      rw [show (if (⟨i, by omega⟩ : Fin (n + 1)) = i' then (1 : ℂ) else 0) =
        ((if (⟨i, by omega⟩ : Fin (n + 1)) = i' then (1 : ℝ) else 0 : ℝ) : ℂ) by split_ifs <;> simp, ← this, sum_mul]
      exact sum_congr rfl fun k _ => by rw [Complex.ofReal_mul]; ring
    rw [sum_congr rfl fun i' _ => this i']
    simp
  rw [← e]
  exact sum_eq_zero fun k _ => by rw [hg, mul_zero]

end PForm

end ThreeSpin
