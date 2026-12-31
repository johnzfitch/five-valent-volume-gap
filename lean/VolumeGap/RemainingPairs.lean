/-
"The Volume Gap at Five-Valent Vertices", Lemma D.2 (identical pairs, `appB_jone.tex`): the weighted
Poincaré inequality of a chain with two free ends, and the weights of two identical pairs.

The proof is not the paper's (nodal domains and the Hardy inequality). For a vector of mean zero,
`2 𝕄 ∑ μ Φ² = ∑∑ μ_k μ_l (Φ_k - Φ_l)²`, and `(Φ_k - Φ_l)² ≤ τ ℰ(Φ)` by Cauchy-Schwarz. This gives
`∑ μ Φ² ≤ (τ 𝕄 / 2) ℰ(Φ)`, four times better than the paper's constant `2 τ 𝕄`.
The final statement is in `Remaining.lean`.
-/
import VolumeGap.SpinOne
import VolumeGap.HalfChain

namespace VolumeGap

open Finset

/-- **A Poincaré inequality for a chain with free ends.** -/
theorem chain_poincare {n : ℕ} {A w X : ℕ → ℝ} (hA : ∀ i, 1 ≤ i → i < n → 0 < A i)
    (hw : ∀ i < n, 0 ≤ w i) (hX : ∑ i ∈ range n, w i * X i = 0) :
    ∑ i ∈ range n, w i * X i ^ 2 ≤
      (∑ i ∈ Ico 1 n, 1 / A i) * (∑ i ∈ range n, w i) / 2 * ∑ i ∈ Ico 1 n, A i * (X i - X (i - 1)) ^ 2 := by
  set τ := ∑ i ∈ Ico 1 n, 1 / A i with hτ
  set W := ∑ i ∈ range n, w i with hW
  set E := ∑ i ∈ Ico 1 n, A i * (X i - X (i - 1)) ^ 2 with hE
  set Q := ∑ i ∈ range n, w i * X i ^ 2 with hQ
  have hW0 : 0 ≤ W := sum_nonneg fun i hi => hw i (mem_range.1 hi)
  have hA' : ∀ i ∈ Ico 1 n, 0 < A i := fun i hi => hA i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2
  have hE0 : 0 ≤ E := sum_nonneg fun i hi => mul_nonneg (hA' i hi).le (sq_nonneg _)
  have hτ0 : 0 ≤ τ := sum_nonneg fun i hi => (one_div_pos.2 (hA' i hi)).le
  have step : ∀ i j, i ≤ j → j < n → (X j - X i) ^ 2 ≤ τ * E := by
    intro i j hij hj
    have hsub : Ico (i + 1) (j + 1) ⊆ Ico 1 n := fun e he => by
      rw [mem_Ico] at he ⊢; omega
    have tel : X j - X i = ∑ e ∈ Ico (i + 1) (j + 1), (X e - X (e - 1)) := by
      rw [← sum_Ico_add' (fun e => X e - X (e - 1)) i j 1]
      simp only [Nat.add_sub_cancel]
      exact (sum_Ico_sub X hij).symm
    have h1 := sq_sum_div_le_sum_sq_div (Ico (i + 1) (j + 1)) (fun e => X e - X (e - 1))
      (g := fun e => 1 / A e) fun e he => one_div_pos.2 (hA' e (hsub he))
    rw [← tel] at h1
    have h2 : ∑ e ∈ Ico (i + 1) (j + 1), (X e - X (e - 1)) ^ 2 / (1 / A e) ≤ E := by
      refine (sum_le_sum_of_subset_of_nonneg hsub fun e he _ =>
        div_nonneg (sq_nonneg _) (one_div_pos.2 (hA' e he)).le).trans (le_of_eq ?_)
      exact sum_congr rfl fun e _ => by rw [div_div_eq_mul_div, div_one, mul_comm]
    have h3 : ∑ e ∈ Ico (i + 1) (j + 1), 1 / A e ≤ τ :=
      sum_le_sum_of_subset_of_nonneg hsub fun e he _ => (one_div_pos.2 (hA' e he)).le
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [sub_self]; norm_num; exact mul_nonneg hτ0 hE0
    · have h4 : 0 < ∑ e ∈ Ico (i + 1) (j + 1), 1 / A e :=
        sum_pos (fun e he => one_div_pos.2 (hA' e (hsub he))) ⟨j, mem_Ico.2 ⟨by omega, by omega⟩⟩
      rw [div_le_iff₀ h4] at h1
      calc _ ≤ _ := h1
        _ ≤ E * ∑ e ∈ Ico (i + 1) (j + 1), 1 / A e := mul_le_mul_of_nonneg_right h2 h4.le
        _ ≤ E * τ := mul_le_mul_of_nonneg_left h3 hE0
        _ = _ := mul_comm _ _
  have step' : ∀ i < n, ∀ j < n, (X j - X i) ^ 2 ≤ τ * E := fun i hi j hj => by
    rcases Nat.le_total i j with h | h
    · exact step i j h hj
    · rw [← neg_sub, neg_sq]; exact step j i h hi
  have dbl : ∑ i ∈ range n, ∑ j ∈ range n, w i * w j * (X j - X i) ^ 2 = 2 * W * Q := by
    have e : ∀ i j, w i * w j * (X j - X i) ^ 2 =
        w i * (w j * X j ^ 2) + (w i * X i ^ 2) * w j - 2 * ((w i * X i) * (w j * X j)) := fun i j => by ring
    simp only [e, sum_sub_distrib, sum_add_distrib, ← mul_sum, ← sum_mul, hX]
    rw [← hW, ← hQ]; ring
  have le : ∑ i ∈ range n, ∑ j ∈ range n, w i * w j * (X j - X i) ^ 2 ≤ W * W * (τ * E) := by
    calc _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, w i * w j * (τ * E) :=
          sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
            (step' i (mem_range.1 hi) j (mem_range.1 hj))
            (mul_nonneg (hw i (mem_range.1 hi)) (hw j (mem_range.1 hj)))
      _ = _ := by simp only [← mul_sum, ← sum_mul]; rw [← hW]
  rw [dbl] at le
  rcases eq_or_lt_of_le hW0 with h | h
  · have hz : ∀ i ∈ range n, w i = 0 :=
      (sum_eq_zero_iff_of_nonneg fun i hi => hw i (mem_range.1 hi)).1 h.symm
    have : Q = 0 := sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    rw [this, ← h]; simp
  · have h2 : W * (2 * Q) ≤ W * (W * (τ * E)) := by linarith
    have h3 := le_of_mul_le_mul_left h2 h
    linarith

variable {a₂ a₃ a₄ a₅ : ℕ}

lemma pairLow_sq (a b : ℕ) : (pairLow a b : ℝ) ^ 2 = ((a : ℝ) - b) ^ 2 := by
  unfold pairLow
  rcases Nat.le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h]

/-- The weights of two identical pairs with `m > 0`. -/
lemma identical_weights (h1 : a₂ + a₃ = a₄ + a₅) (h2 : pairLow a₂ a₃ = pairLow a₄ a₅)
    (h3 : 0 < pairLow a₂ a₃) :
    1 ≤ pencilLen a₂ a₃ a₄ a₅ ∧ (∀ e, pencilMinus a₂ a₃ a₄ a₅ e = 0) ∧
      pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ 0) = 0 ∧
      pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ (pencilLen a₂ a₃ a₄ a₅)) = 0 ∧
      ∀ i, 1 ≤ i → i < pencilLen a₂ a₃ a₄ a₅ → 0 < pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) := by
  have hlo : pencilLo a₂ a₃ a₄ a₅ = pairLow a₂ a₃ := by
    unfold pencilLo; unfold pairLow at h2 h3 ⊢; dsimp only; split_ifs <;> omega
  have hlow : pairLow a₂ a₃ ≤ a₂ + a₃ ∧ (a₂ + a₃ - pairLow a₂ a₃) % 2 = 0 := by unfold pairLow; omega
  have hlen : pairLow a₂ a₃ + 2 * pencilLen a₂ a₃ a₄ a₅ = a₂ + a₃ + 2 := by
    unfold pencilLen; rw [hlo]; omega
  have hPP : ∀ e, pencilP a₄ a₅ e = pencilP a₂ a₃ e := fun e => by
    have g1 : (a₂ : ℝ) + a₃ = a₄ + a₅ := by exact_mod_cast h1
    have g2 : ((a₂ : ℝ) - a₃) ^ 2 = ((a₄ : ℝ) - a₅) ^ 2 := by rw [← pairLow_sq, ← pairLow_sq, h2]
    unfold pencilP; rw [div_pow _ _ 2, div_pow ((a₂ : ℝ) - a₃), g1, g2]
  have hL : ∀ i, pencilL a₂ a₃ a₄ a₅ i = ((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) / 2 := fun i => by
    unfold pencilL; rw [hlo]; push_cast; ring
  have hP : ∀ i ≤ pencilLen a₂ a₃ a₄ a₅, pencilP a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) =
      ((((a₂ : ℝ) + a₃) / 2 + 1) ^ 2 - (((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) / 2) ^ 2) *
        ((((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) / 2) ^ 2 - (pairLow a₂ a₃ : ℝ) ^ 2 / 4) := fun i hi => by
    rw [hL, pencilP_eq (by unfold pairLow; omega) (by unfold pairLow; omega) (by omega), pairLow_sq]
    ring
  have hzero : ∀ i, pencilP a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) = 0 →
      pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) = 0 := fun i h => by
    unfold pencilPlus; rw [hPP, h]; simp
  refine ⟨by omega, fun e => by unfold pencilMinus; rw [hPP, sub_self]; simp, hzero 0 ?_, hzero _ ?_,
    fun i hi hi' => ?_⟩
  · rw [hP 0 (Nat.zero_le _)]; push_cast; ring
  · rw [hP _ le_rfl, hlen]; push_cast; ring
  · have p : 0 < pencilP a₂ a₃ (pencilL a₂ a₃ a₄ a₅ i) := by
      rw [hP i hi'.le]
      have r1 : (pairLow a₂ a₃ : ℝ) + 2 ≤ ((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have r2 : ((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) + 2 ≤ a₂ + a₃ + 2 := by exact_mod_cast (by omega)
      have r3 : (0 : ℝ) ≤ pairLow a₂ a₃ := Nat.cast_nonneg _
      generalize ((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) = x at r1 r2 ⊢
      exact mul_pos (by nlinarith) (by nlinarith)
    have q := Real.sqrt_pos.2 p
    have l : 0 < pencilL a₂ a₃ a₄ a₅ i := by
      rw [hL]
      have : (0 : ℝ) < ((pairLow a₂ a₃ + 2 * i : ℕ) : ℝ) := by exact_mod_cast (by omega)
      linarith
    unfold pencilPlus
    rw [hPP]
    positivity

/-- For two identical pairs with `m > 0` the form `ℰ` is the sum over the interior edges. -/
lemma identical_form (h1 : a₂ + a₃ = a₄ + a₅) (h2 : pairLow a₂ a₃ = pairLow a₄ a₅)
    (h3 : 0 < pairLow a₂ a₃) (Φ : ℕ → ℝ) :
    pencilForm a₂ a₃ a₄ a₅ Φ = ∑ i ∈ Ico 1 (pencilLen a₂ a₃ a₄ a₅),
      pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i) * (Φ (i + 1) - Φ i) ^ 2 := by
  obtain ⟨w0, w1, w2, w3, -⟩ := identical_weights h1 h2 h3
  unfold pencilForm
  simp only [w1, zero_mul, add_zero]
  rw [sum_range_succ, w3, zero_mul, add_zero, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), w2, zero_mul,
    zero_add]

/-- **Lemma D.2**, the inequality, with the constant `τ 𝕄 / 2` in place of `2 τ 𝕄`. -/
theorem identical_poincare (h1 : a₂ + a₃ = a₄ + a₅) (h2 : pairLow a₂ a₃ = pairLow a₄ a₅)
    (h3 : 0 < pairLow a₂ a₃) {Φ : ℕ → ℝ}
    (hΦ : ∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilMass (pencilL a₂ a₃ a₄ a₅ i) * Φ (i + 1) = 0) :
    pencilNorm a₂ a₃ a₄ a₅ Φ ≤
      (∑ i ∈ Ico 1 (pencilLen a₂ a₃ a₄ a₅), 1 / pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i)) *
        (∑ i ∈ range (pencilLen a₂ a₃ a₄ a₅), pencilMass (pencilL a₂ a₃ a₄ a₅ i)) / 2 *
          pencilForm a₂ a₃ a₄ a₅ Φ := by
  have h := chain_poincare (A := fun i => pencilPlus a₂ a₃ a₄ a₅ (pencilL a₂ a₃ a₄ a₅ i))
    (X := fun i => Φ (i + 1)) (identical_weights h1 h2 h3).2.2.2.2
    (fun i _ => (pencilMass_pos (pencilL_pos (by omega) i)).le) hΦ
  rw [identical_form h1 h2 h3]
  refine h.trans (le_of_eq ?_)
  congr 1
  exact sum_congr rfl fun i hi => by rw [Nat.sub_add_cancel (mem_Ico.1 hi).1]

end VolumeGap
