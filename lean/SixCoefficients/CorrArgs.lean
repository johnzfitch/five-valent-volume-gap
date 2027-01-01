/-
"Six Coefficients of One Level" (`six.tex`), Section 4: the six coefficients at a fixed frequency determine the three differences.
-/
import SixCoefficients.CorrTaylor
import SixCoefficients.Moments

namespace SixCoefficients.Corr

open ConservedQuantity

lemma card_argsOf (t : Fin 3 → ℕ) (R : ℕ) : (argsOf t R).card = 6 := by
  simp [argsOf]

lemma argsOf_pos (t : Fin 3 → ℕ) (R : ℕ) : ∀ u ∈ argsOf t R, 0 < u := by
  intro u hu
  rw [argsOf, Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hu
  rcases hu with ⟨i, -, rfl⟩ | ⟨i, -, rfl⟩ <;> positivity

/-- The number of the indices with the difference `s`. -/
noncomputable def cnt (t : Fin 3 → ℕ) (s : ℕ) : ℝ := ∑ i, if t i = s then 1 else 0

/-- The number of the arguments that belong to the difference `s`. -/
lemma cnt_rel (t : Fin 3 → ℕ) {R : ℕ} (hR0 : 0 < R) (s : ℕ) :
    ((argsOf t R).map fun u => if u = (1 + ((s : ℝ) + R) / 2) / 2 then (1 : ℝ) else 0).sum =
      cnt t s + cnt t (s + 2 * R) + if s = 0 then cnt t s else 0 := by
  have h1 : ∀ i, (1 + ((t i : ℝ) + R) / 2) / 2 = (1 + ((s : ℝ) + R) / 2) / 2 ↔ t i = s := fun i => by
    constructor
    · intro h
      exact_mod_cast (by linarith : (t i : ℝ) = s)
    · rintro rfl; rfl
  have h2 : ∀ i, (1 + |(t i : ℝ) - R| / 2) / 2 = (1 + ((s : ℝ) + R) / 2) / 2 ↔ t i = s + 2 * R ∨ (s = 0 ∧ t i = s) := fun i => by
    have h3 : (1 + |(t i : ℝ) - R| / 2) / 2 = (1 + ((s : ℝ) + R) / 2) / 2 ↔ |(t i : ℤ) - R| = s + R := by
      rw [← @Int.cast_inj ℝ]
      push_cast
      constructor <;> intro h <;> linarith
    rw [h3]
    rcases abs_cases ((t i : ℤ) - R) with ⟨h4, h5⟩ | ⟨h4, h5⟩ <;> rw [h4] <;> omega
  rw [sum_argsOf]
  simp only [h1, h2, cnt, Finset.sum_add_distrib]
  rw [add_assoc]
  congr 1
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [ite_eq_left rfl, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> first | (exfalso; omega) | norm_num
  · simp [hs.ne']

/-- The arguments determine the differences. -/
theorem diffs_of_args {t t' : Fin 3 → ℕ} {R : ℕ} (hR0 : 0 < R) (h : argsOf t R = argsOf t' R) :
    Finset.univ.val.map t = Finset.univ.val.map t' := by
  have key : ∀ n s : ℕ, ∑ i, (t i + t' i) + 1 ≤ s + n → cnt t s = cnt t' s := by
    intro n
    induction n with
    | zero =>
      intro s hs
      have hb : ∀ i, t i + t' i ≤ ∑ i, (t i + t' i) := fun i => Finset.single_le_sum (f := fun i => t i + t' i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [cnt, cnt]
      refine Finset.sum_congr rfl fun i _ => ?_
      have := hb i
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    | succ n ih =>
      intro s hs
      have h1 := cnt_rel t hR0 s
      rw [h, cnt_rel t' hR0 s, ih (s + 2 * R) (by omega)] at h1
      split_ifs at h1 <;> linarith
  ext s
  have h1 : ∀ t : Fin 3 → ℕ, ((Multiset.count s (Finset.univ.val.map t) : ℕ) : ℝ) = cnt t s := fun t => by
    rw [Multiset.count_map, cnt, ← Finset.filter_val, Finset.card_val, Finset.card_filter]
    push_cast
    exact Finset.sum_congr rfl fun i _ => by simp only [eq_comm]
  have h2 := key _ s (Nat.le_add_left _ _)
  rw [← h1, ← h1] at h2
  exact_mod_cast h2

/-- The six coefficients determine the differences. -/
theorem diffs_of_coeffOf {t t' : Fin 3 → ℕ} {R : ℕ} (hR0 : 0 < R) (h : ∀ j < 6, coeffOf t R j = coeffOf t' R j) :
    Finset.univ.val.map t = Finset.univ.val.map t' := by
  refine diffs_of_args hR0 (multiset_eq_of_polygamma_sums (by rw [card_argsOf, card_argsOf]) (argsOf_pos t R) (argsOf_pos t' R) fun j hj => ?_)
  rw [card_argsOf] at hj
  have h1 := h j hj
  have hr : (0 : ℝ) < R := by exact_mod_cast hR0
  rw [coeffOf, coeffOf, div_left_inj' (by positivity)] at h1
  have h2 := mul_left_cancel₀ (pow_ne_zero j (by norm_num : (-1 : ℝ) ≠ 0)) h1
  exact mul_left_cancel₀ (by positivity : (1 / 2 * (1 / 4) ^ j : ℝ) ≠ 0) (by linarith)

end SixCoefficients.Corr
