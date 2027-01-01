/-
"The Three Pairings on One State": the overlap bound of Lemma 3.1 for functions of two overlapping pair spins that are supported at small spins
or near the maximal spin.
-/
import ThreePairings.WordOp

namespace ThreePairings.Word

open Matrix Finset VolumeGap ConservedQuantity

variable {n : ℕ} {a : Fin n → ℕ} {I K L : Fin n}

lemma pairFun_eq_proj (hIK : I ≠ K) {f : ℝ → ℂ} {A : Finset ℕ} (hA : ∀ x : ℕ, x ≤ a I + a K → f ((x : ℝ) / 2) ≠ 0 → x ∈ A) :
    pairFun a I K f = pairProj a I K A * pairFun a I K f ∧ pairFun a I K f = pairFun a I K f * pairProj a I K A := by
  unfold pairProj
  constructor <;> rw [pairFun_mul] <;> refine pairFun_congr a I K fun i => ?_ <;> obtain ⟨x, -, h1, -, h2⟩ := sval_spec hIK i <;> rw [h2]
  · by_cases h : f ((x : ℝ) / 2) = 0
    · rw [h, mul_zero]
    · rw [ite_eq_left ⟨x, hA x h1 h, rfl⟩, one_mul]
  · by_cases h : f ((x : ℝ) / 2) = 0
    · rw [h, zero_mul]
    · rw [ite_eq_left ⟨x, hA x h1 h, rfl⟩, mul_one]

theorem overlap_pair (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {f g : ℝ → ℂ} (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ l, ‖g l‖ ≤ 1) {A B : Finset ℕ}
    (hA : ∀ x : ℕ, x ≤ a I + a K → f ((x : ℝ) / 2) ≠ 0 → x ∈ A) (hB : ∀ x : ℕ, x ≤ a K + a L → g ((x : ℝ) / 2) ≠ 0 → x ∈ B) (v : Sp a) :
    ‖toEuclideanLin (pairFun a K L g) (toEuclideanLin (pairFun a I K f) v)‖ ≤
      √((pairRank (a I) (a K) A : ℝ) * pairRank (a K) (a L) B / ((a I + 1) * (a L + 1))) * ‖v‖ := by
  rw [(pairFun_eq_proj hIK hA).1, (pairFun_eq_proj hKL hB).2, act_mul, act_mul]
  refine (norm_pairFun_le_const a K L (C := 1) (fun i => hg _) zero_le_one _).trans ?_
  rw [one_mul, ← act_mul]
  have h1 := (toEuclideanCLM (n := SpinIndex a) (𝕜 := ℂ) (pairProj a K L B * pairProj a I K A)).le_opNorm (toEuclideanLin (pairFun a I K f) v)
  have h2 := norm_pairFun_le_const a I K (C := 1) (fun i => hf _) zero_le_one v
  rw [one_mul] at h2
  exact h1.trans (mul_le_mul (overlap_le a hIK hKL hIL A B) h2 (norm_nonneg _) (Real.sqrt_nonneg _))

lemma rank_low (s t : ℕ) {x : ℝ} (hx : 0 ≤ x) : (pairRank s t (range (⌊2 * x⌋₊ + 1)) : ℝ) ≤ (2 * x + 1) ^ 2 := by
  have h1 : pairRank s t (range (⌊2 * x⌋₊ + 1)) ≤ (⌊2 * x⌋₊ + 1) * (⌊2 * x⌋₊ + 1) := by
    unfold pairRank
    refine (sum_le_sum_of_subset (filter_subset _ _)).trans ?_
    refine (sum_le_card_nsmul _ _ (⌊2 * x⌋₊ + 1) fun y hy => ?_).trans (by simp)
    have := mem_range.1 hy; omega
  have h2 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have h3 : (pairRank s t (range (⌊2 * x⌋₊ + 1)) : ℝ) ≤ (⌊2 * x⌋₊ + 1) * (⌊2 * x⌋₊ + 1) := by exact_mod_cast h1
  nlinarith [Nat.cast_nonneg (α := ℝ) ⌊2 * x⌋₊]

lemma rank_high (s t : ℕ) {x : ℝ} (hx : 0 ≤ x) : (pairRank s t (Icc (s + t - ⌊2 * x⌋₊) (s + t)) : ℝ) ≤ (2 * x + 1) * (s + t + 1) := by
  have h1 : pairRank s t (Icc (s + t - ⌊2 * x⌋₊) (s + t)) ≤ (⌊2 * x⌋₊ + 1) * (s + t + 1) := by
    unfold pairRank
    refine (sum_le_sum_of_subset (filter_subset _ _)).trans ?_
    refine (sum_le_card_nsmul _ _ (s + t + 1) fun y hy => ?_).trans ?_
    · have := (mem_Icc.1 hy).2; omega
    · rw [Nat.card_Icc, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
  have h2 : (⌊2 * x⌋₊ : ℝ) ≤ 2 * x := Nat.floor_le (by positivity)
  have h3 : (pairRank s t (Icc (s + t - ⌊2 * x⌋₊) (s + t)) : ℝ) ≤ (⌊2 * x⌋₊ + 1) * (s + t + 1) := by exact_mod_cast h1
  exact h3.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Two small spins. -/
theorem overlap_low (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {f g : ℝ → ℂ} (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ l, ‖g l‖ ≤ 1) {x y m : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hm : 0 < m) (h1 : m ≤ a I + 1) (h2 : m ≤ a L + 1) (hfx : ∀ l, f l ≠ 0 → l ≤ x) (hgy : ∀ l, g l ≠ 0 → l ≤ y) (v : Sp a) :
    ‖toEuclideanLin (pairFun a K L g) (toEuclideanLin (pairFun a I K f) v)‖ ≤ (2 * x + 1) * (2 * y + 1) / m * ‖v‖ := by
  refine (overlap_pair hIK hKL hIL hf hg (A := range (⌊2 * x⌋₊ + 1)) (B := range (⌊2 * y⌋₊ + 1)) (fun z _ h => ?_) (fun z _ h => ?_) v).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · have := hfx _ h
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
  · have := hgy _ h
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
  · refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [div_pow]
    refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith)
    rw [mul_pow]
    exact mul_le_mul (rank_low _ _ hx) (rank_low _ _ hy) (by positivity) (by positivity)

/-- A small spin, and a spin near the maximum. -/
theorem overlap_high (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) {f g : ℝ → ℂ} (hf : ∀ l, ‖f l‖ ≤ 1) (hg : ∀ l, ‖g l‖ ≤ 1) {x y m : ℝ} (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hm : 0 < m) (h1 : m ≤ a I + 1) (h2 : m ≤ a L + 1) (hfx : ∀ l, f l ≠ 0 → l ≤ x)
    (hgy : ∀ l, g l ≠ 0 → ((a K : ℝ) + a L) / 2 - y ≤ l) (v : Sp a) :
    ‖toEuclideanLin (pairFun a K L g) (toEuclideanLin (pairFun a I K f) v)‖ ≤
      √((2 * x + 1) ^ 2 * ((2 * y + 1) * (a K + a L + 1)) / m ^ 2) * ‖v‖ := by
  refine (overlap_pair hIK hKL hIL hf hg (A := range (⌊2 * x⌋₊ + 1)) (B := Icc (a K + a L - ⌊2 * y⌋₊) (a K + a L)) (fun z _ h => ?_)
    (fun z hz h => ?_) v).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  · have := hfx _ h
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.le_floor (by linarith)))
  · have h3 := hgy _ h
    refine mem_Icc.2 ⟨?_, hz⟩
    have h4 : a K + a L - z ≤ ⌊2 * y⌋₊ := Nat.le_floor (by rw [Nat.cast_sub hz]; push_cast; linarith)
    omega
  · refine Real.sqrt_le_sqrt (div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith))
    exact mul_le_mul (rank_low _ _ hx) (rank_high _ _ hy) (by positivity) (by positivity)

end ThreePairings.Word
