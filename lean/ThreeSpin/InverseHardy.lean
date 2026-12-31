/-
Helper for Proposition 5.1 of "The Three-Spin Limit of the Five-Valent Volume Operator" (`m = 2`): the
discrete Hardy bound for a vector on the exterior of the first row.

* `Tf f g₀`: the moduli `|f|` as a function of `g ∈ ℤ`, `g = j - g₀`;
* `sum_split`: a sum over `[-K, K]` by `n = |g|`;
* `hardy`: `∑_{|g| ≤ n} |f_g|² ≤ (n (n - 1)/4) D`, `D = ∑_g (|f_{g-1}| - |f_{g+1}|)²`;
* `chain_le`: `(α²/4) D ≤ α² ‖f‖² - ‖Y f‖²` for `a + 1 ≤ α`, and the bound of `Y f` near the middle.
-/
import ThreeSpin.InverseInterp

namespace ThreeSpin

open Matrix Finset VolumeGap UniformGap UniformGap.FreeRowAux

lemma sum_split (Φ : ℤ → ℝ) (K : ℕ) : ∑ g ∈ Icc (-(K : ℤ)) K, Φ g =
    Φ 0 + ∑ n ∈ range K, (Φ (n + 1) + Φ (-(n + 1))) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [sum_range_succ, ← add_assoc, ← ih]
    have h : Icc (-((K + 1 : ℕ) : ℤ)) (K + 1 : ℕ) =
        insert ((K : ℤ) + 1) (insert (-((K : ℤ) + 1)) (Icc (-(K : ℤ)) K)) := by
      ext g; simp only [mem_insert, mem_Icc]; push_cast; omega
    rw [h, sum_insert (by simp only [mem_insert, mem_Icc]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    ring

section Hardy

variable {a : ℕ}

/-- The moduli of `f` on `ℤ`. -/
noncomputable def Tf (f : Fin (a + 1) → ℝ) (g₀ : ℤ) (g : ℤ) : ℝ :=
  if h : (g + g₀).toNat < a + 1 ∧ 0 ≤ g + g₀ then |f ⟨(g + g₀).toNat, h.1⟩| else 0

lemma Tf_nonneg (f : Fin (a + 1) → ℝ) (g₀ g : ℤ) : 0 ≤ Tf f g₀ g := by
  unfold Tf; split_ifs
  · exact abs_nonneg _
  · exact le_rfl

lemma Tf_at (f : Fin (a + 1) → ℝ) (g₀ : ℤ) (j : Fin (a + 1)) : Tf f g₀ (j - g₀) = |f j| := by
  have hj := j.2
  unfold Tf
  rw [dite_eq_left ⟨by omega, by omega⟩]
  congr 2
  exact Fin.ext (by dsimp only; omega)

lemma Tf_out {f : Fin (a + 1) → ℝ} {g₀ g : ℤ} (h : ∀ j : Fin (a + 1), g ≠ j - g₀) :
    Tf f g₀ g = 0 := by
  unfold Tf
  rw [dite_eq_right]
  rintro ⟨h1, h2⟩
  exact h ⟨(g + g₀).toNat, h1⟩ (by dsimp only; omega)

/-- A sum over the indices is at most the sum over a set that covers them. -/
lemma idx_sum_le (g₀ : ℤ) (Ψ : ℤ → ℝ) (hΨ : ∀ g, 0 ≤ Ψ g) (I : Finset ℤ)
    (h : ∀ j : Fin (a + 1), Ψ (j - g₀) ≠ 0 → (j : ℤ) - g₀ ∈ I) :
    ∑ j : Fin (a + 1), Ψ (j - g₀) ≤ ∑ g ∈ I, Ψ g := by
  classical
  rw [← sum_filter_ne_zero]
  rw [← sum_image (f := Ψ) (g := fun j : Fin (a + 1) => (j : ℤ) - g₀) (fun j _ k _ hjk =>
    Fin.ext (by dsimp only at hjk; omega))]
  refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun g _ _ => hΨ g
  obtain ⟨j, hj, rfl⟩ := mem_image.1 hg
  exact h j (mem_filter.1 hj).2

lemma Tf_sum_le (f : Fin (a + 1) → ℝ) (g₀ d : ℤ) (I : Finset ℤ) :
    ∑ g ∈ I, Tf f g₀ (g + d) ^ 2 ≤ ∑ j, f j ^ 2 := by
  classical
  calc _ ≤ ∑ g ∈ I, ∑ j : Fin (a + 1), if g = (j : ℤ) - g₀ - d then f j ^ 2 else 0 := by
        refine sum_le_sum fun g _ => ?_
        by_cases h : ∃ j : Fin (a + 1), g + d = j - g₀
        · obtain ⟨j, hj⟩ := h
          rw [hj, Tf_at, sq_abs]
          refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => by split_ifs <;> positivity)
            (mem_univ j))
          rw [ite_eq_left (by omega)]
        · push Not at h
          rw [Tf_out h, zero_pow two_ne_zero]
          exact sum_nonneg fun j _ => by split_ifs <;> positivity
    _ = ∑ j : Fin (a + 1), ∑ g ∈ I, if g = (j : ℤ) - g₀ - d then f j ^ 2 else 0 := sum_comm
    _ ≤ _ := sum_le_sum fun j _ => by
        rw [sum_ite_eq']; split_ifs
        · exact le_rfl
        · positivity

/-- The difference form. -/
noncomputable def Df (f : Fin (a + 1) → ℝ) (g₀ : ℤ) (K : ℕ) : ℝ :=
  ∑ g ∈ Icc (-(K : ℤ)) K, (Tf f g₀ (g - 1) - Tf f g₀ (g + 1)) ^ 2

lemma Df_nonneg (f : Fin (a + 1) → ℝ) (g₀ : ℤ) (K : ℕ) : 0 ≤ Df f g₀ K :=
  sum_nonneg fun _ _ => sq_nonneg _

/-- Walking from a zero in steps of two. -/
lemma walk (S : ℕ → ℝ) (h0 : S 0 = 0) (n : ℕ) :
    S n ^ 2 ≤ n * ∑ i ∈ range n, (S i - S (i + 1)) ^ 2 := by
  have h1 : S n = -∑ i ∈ range n, (S i - S (i + 1)) := by
    rw [sum_range_sub' S n, h0]; ring
  rw [h1, neg_sq]
  have := sum_mul_sq_le_sq_mul_sq (range n) (fun _ => (1 : ℝ)) fun i => S i - S (i + 1)
  simpa using this

variable {f : Fin (a + 1) → ℝ} {g₀ : ℤ}

lemma pair_le (hf : ∀ g, Tf f g₀ g ≠ 0 → g % 2 = 1 ∧ (3 ≤ g ∨ g ≤ -3)) {K n : ℕ} (hn : n < K) :
    Tf f g₀ (n + 1) ^ 2 + Tf f g₀ (-(n + 1)) ^ 2 ≤ (n : ℝ) / 2 * Df f g₀ K := by
  have hD := Df_nonneg f g₀ K
  have z : ∀ g : ℤ, ¬(g % 2 = 1 ∧ (3 ≤ g ∨ g ≤ -3)) → Tf f g₀ g = 0 := fun g h => by
    by_contra h'; exact h (hf g h')
  rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
  swap
  · rw [z _ (by push_cast; omega), z _ (by push_cast; omega)]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    positivity
  set S : ℕ → ℝ := fun i => Tf f g₀ (2 * i + 1) with hS
  set S' : ℕ → ℝ := fun i => Tf f g₀ (-(2 * i + 1)) with hS'
  have w1 := walk S (z (2 * ((0 : ℕ) : ℤ) + 1) (by norm_num)) k
  have w2 := walk S' (z (-(2 * ((0 : ℕ) : ℤ) + 1)) (by norm_num)) k
  have key : ∑ i ∈ range k, (S i - S (i + 1)) ^ 2 + ∑ i ∈ range k, (S' i - S' (i + 1)) ^ 2 ≤
      Df f g₀ K := by
    unfold Df
    rw [sum_split, ← sum_add_distrib]
    refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
    set Φ : ℤ → ℝ := fun g => (Tf f g₀ (g - 1) - Tf f g₀ (g + 1)) ^ 2 with hΦ
    calc _ = ∑ i ∈ range k, (fun n : ℕ => Φ (n + 1) + Φ (-(n + 1))) (2 * i + 1) := by
          refine sum_congr rfl fun i _ => ?_
          simp only [hΦ, hS, hS']
          push_cast
          have e1 : (2 * (i : ℤ) + 1 + 1 - 1) = 2 * i + 1 := by ring
          have e2 : (2 * (i : ℤ) + 1 + 1 + 1) = 2 * (i + 1) + 1 := by ring
          have e3 : (-(2 * (i : ℤ) + 1 + 1) - 1) = -(2 * (i + 1) + 1) := by ring
          have e4 : (-(2 * (i : ℤ) + 1 + 1) + 1) = -(2 * i + 1) := by ring
          rw [e1, e2, e3, e4]; ring
      _ = ∑ n ∈ (range k).image (fun i => 2 * i + 1),
          (fun n : ℕ => Φ (n + 1) + Φ (-(n + 1))) n := by
          rw [sum_image fun i _ j _ h => by omega]
      _ ≤ _ := by
          refine sum_le_sum_of_subset_of_nonneg (fun n hn' => ?_) fun n _ _ =>
            add_nonneg (sq_nonneg _) (sq_nonneg _)
          obtain ⟨i, hi, rfl⟩ := mem_image.1 hn'
          have := mem_range.1 hi
          rw [mem_range]; omega
  have e1 : Tf f g₀ (((2 * k : ℕ) : ℤ) + 1) = S k := by simp only [hS]; push_cast; rfl
  have e2 : Tf f g₀ (-(((2 * k : ℕ) : ℤ) + 1)) = S' k := by simp only [hS']; push_cast; rfl
  rw [e1, e2]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  calc _ ≤ (k : ℝ) * (∑ i ∈ range k, (S i - S (i + 1)) ^ 2 +
        ∑ i ∈ range k, (S' i - S' (i + 1)) ^ 2) := by linarith
    _ ≤ (k : ℝ) * Df f g₀ K := by gcongr
    _ = _ := by push_cast; ring

/-- **The Hardy bound.** -/
theorem hardy (hf : ∀ g, Tf f g₀ g ≠ 0 → g % 2 = 1 ∧ (3 ≤ g ∨ g ≤ -3)) {K n : ℕ} (hn : n ≤ K) :
    ∑ g ∈ Icc (-(n : ℤ)) n, Tf f g₀ g ^ 2 ≤ (n : ℝ) * (n - 1) / 4 * Df f g₀ K := by
  rw [sum_split fun g => Tf f g₀ g ^ 2]
  have h0 : Tf f g₀ 0 = 0 := by by_contra h; have := hf 0 h; omega
  rw [h0, zero_pow two_ne_zero, zero_add]
  have h1 : ∀ n : ℕ, ∑ i ∈ range n, (i : ℝ) / 2 = (n : ℝ) * (n - 1) / 4 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  rw [← h1, sum_mul]
  exact sum_le_sum fun i hi => pair_le hf (by have := mem_range.1 hi; omega)

lemma spinLink_le {α : ℝ} (hα : (a : ℝ) + 1 ≤ α) (j : ℕ) : spinLink a j ≤ α / 2 := by
  have : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  unfold spinLink
  rw [Real.sqrt_le_left (by linarith)]
  nlinarith [sq_nonneg (2 * (j : ℝ) - (a + 1))]

/-- One entry of `Y f`. -/
lemma chain_entry {α : ℝ} (hα : (a : ℝ) + 1 ≤ α) (j : Fin (a + 1)) :
    |(jacobi (a + 1) (spinLink a) *ᵥ f) j| ≤
      α / 2 * (Tf f g₀ (j - g₀ - 1) + Tf f g₀ (j - g₀ + 1)) := by
  set X : ℕ → ℝ := fun k => if h : k < a + 1 then f ⟨k, h⟩ else 0 with hX
  have hf : f = fun i : Fin (a + 1) => X i := by
    funext i; simp only [hX]; rw [dite_eq_left i.2]
  have hT : ∀ k : ℕ, |X k| = Tf f g₀ ((k : ℤ) - g₀) := fun k => by
    simp only [hX]
    split_ifs with h
    · exact (Tf_at f g₀ ⟨k, h⟩).symm
    · rw [abs_zero, Tf_out]
      intro j; have := j.2; omega
  have h := jacobi_mulVec_apply (n := a + 1) (spinLink a) (X := X)
    (fun k hk => by simp only [hX]; rw [dite_eq_right (by omega)]) j
  rw [← hf] at h
  rw [h]
  have hs : ∀ k, |spinLink a k| ≤ α / 2 := fun k => by
    rw [abs_of_nonneg (by unfold spinLink; exact Real.sqrt_nonneg _)]; exact spinLink_le hα k
  have hα0 : 0 ≤ α / 2 := (abs_nonneg _).trans (hs 0)
  refine (abs_add_le _ _).trans ?_
  rw [mul_add]
  refine add_le_add ?_ ?_
  · split_ifs with h0
    · rw [abs_zero]; exact mul_nonneg hα0 (Tf_nonneg _ _ _)
    · rw [abs_mul, hT, show (((j : ℕ) - 1 : ℕ) : ℤ) - g₀ = j - g₀ - 1 by omega]
      exact mul_le_mul_of_nonneg_right (hs _) (Tf_nonneg _ _ _)
  · rw [abs_mul, hT, show (((j : ℕ) + 1 : ℕ) : ℤ) - g₀ = j - g₀ + 1 by push_cast; ring]
    exact mul_le_mul_of_nonneg_right (hs _) (Tf_nonneg _ _ _)

/-- The difference form is at most the loss of `Y`. -/
theorem chain_le {α : ℝ} (hα : (a : ℝ) + 1 ≤ α) {K : ℕ} (hK : ∀ j : Fin (a + 1),
    (j : ℤ) - g₀ ∈ Icc (-(K : ℤ)) K) : α ^ 2 / 4 * Df f g₀ K ≤
      α ^ 2 * ∑ j, f j ^ 2 - ∑ j, (jacobi (a + 1) (spinLink a) *ᵥ f) j ^ 2 := by
  set T := Tf f g₀
  have h1 : ∑ j, (jacobi (a + 1) (spinLink a) *ᵥ f) j ^ 2 ≤
      ∑ g ∈ Icc (-(K : ℤ)) K, (α / 2 * (T (g - 1) + T (g + 1))) ^ 2 := by
    refine le_trans (sum_le_sum fun j _ => ?_) (idx_sum_le g₀
      (fun g => (α / 2 * (T (g - 1) + T (g + 1))) ^ 2) (fun _ => sq_nonneg _) _ fun j _ => hK j)
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (chain_entry hα j) 2
  have h2 := Tf_sum_le f g₀ (-1) (Icc (-(K : ℤ)) K)
  have h3 := Tf_sum_le f g₀ 1 (Icc (-(K : ℤ)) K)
  have h4 : ∑ g ∈ Icc (-(K : ℤ)) K, (α / 2 * (T (g - 1) + T (g + 1))) ^ 2 + α ^ 2 / 4 * Df f g₀ K =
      α ^ 2 / 2 * (∑ g ∈ Icc (-(K : ℤ)) K, T (g + -1) ^ 2 + ∑ g ∈ Icc (-(K : ℤ)) K, T (g + 1) ^ 2) := by
    unfold Df
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, mul_sum]
    refine sum_congr rfl fun g _ => ?_
    rw [← sub_eq_add_neg]; ring
  have h5 : α ^ 2 / 2 * (∑ g ∈ Icc (-(K : ℤ)) K, T (g + -1) ^ 2 +
      ∑ g ∈ Icc (-(K : ℤ)) K, T (g + 1) ^ 2) ≤ α ^ 2 / 2 * (∑ j, f j ^ 2 + ∑ j, f j ^ 2) := by gcongr
  linarith

/-- The mass of `f` near the middle. -/
theorem mid_le (hf : ∀ g, Tf f g₀ g ≠ 0 → g % 2 = 1 ∧ (3 ≤ g ∨ g ≤ -3)) {K n : ℕ} (hn : n ≤ K) :
    ∑ j : Fin (a + 1), (if -(n : ℤ) ≤ j - g₀ ∧ (j : ℤ) - g₀ ≤ n then f j ^ 2 else 0) ≤
      (n : ℝ) * (n - 1) / 4 * Df f g₀ K := by
  refine le_trans ?_ (hardy hf hn)
  have := idx_sum_le (a := a) g₀ (fun g => if -(n : ℤ) ≤ g ∧ g ≤ n then Tf f g₀ g ^ 2 else 0)
    (fun g => by split_ifs <;> positivity) (Icc (-(n : ℤ)) n) fun j hj => by
      by_contra h
      exact hj (ite_eq_right (by rwa [mem_Icc] at h))
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (this.trans (le_of_eq
    (sum_congr rfl fun g hg => ite_eq_left (mem_Icc.1 hg))))
  rw [Tf_at, sq_abs]

/-- The mass of `Y f` near the middle. -/
theorem mid_chain_le {α : ℝ} (hα : (a : ℝ) + 1 ≤ α)
    (hf : ∀ g, Tf f g₀ g ≠ 0 → g % 2 = 1 ∧ (3 ≤ g ∨ g ≤ -3)) {K n : ℕ} (hn : n + 1 ≤ K) :
    ∑ j : Fin (a + 1), (if -(n : ℤ) ≤ j - g₀ ∧ (j : ℤ) - g₀ ≤ n then
      (jacobi (a + 1) (spinLink a) *ᵥ f) j ^ 2 else 0) ≤
      α ^ 2 * ((n : ℝ) * (n + 1) / 4 * Df f g₀ K) := by
  set T := Tf f g₀
  have hT : ∀ g, 0 ≤ T g := Tf_nonneg f g₀
  have h1 : ∑ j : Fin (a + 1), (if -(n : ℤ) ≤ j - g₀ ∧ (j : ℤ) - g₀ ≤ n then
      (jacobi (a + 1) (spinLink a) *ᵥ f) j ^ 2 else 0) ≤
      ∑ g ∈ Icc (-(n : ℤ)) n, α ^ 2 / 2 * (T (g - 1) ^ 2 + T (g + 1) ^ 2) := by
    have := idx_sum_le (a := a) g₀ (fun g => if -(n : ℤ) ≤ g ∧ g ≤ n then
      α ^ 2 / 2 * (T (g - 1) ^ 2 + T (g + 1) ^ 2) else 0)
      (fun g => by split_ifs <;> positivity) (Icc (-(n : ℤ)) n) fun j hj => by
        by_contra h
        exact hj (ite_eq_right (by rwa [mem_Icc] at h))
    refine le_trans (sum_le_sum fun j _ => ?_) (this.trans (le_of_eq
      (sum_congr rfl fun g hg => ite_eq_left (mem_Icc.1 hg))))
    split_ifs
    · rw [← sq_abs]
      refine (pow_le_pow_left₀ (abs_nonneg _) (chain_entry (g₀ := g₀) hα j) 2).trans ?_
      nlinarith [mul_nonneg (sq_nonneg α) (sq_nonneg (T (j - g₀ - 1) - T (j - g₀ + 1)))]
    · exact le_rfl
  have h2 := hardy hf hn
  have shift : ∀ d : ℤ, (d = 1 ∨ d = -1) → ∑ g ∈ Icc (-(n : ℤ)) n, T (g + d) ^ 2 ≤
      ∑ g ∈ Icc (-((n + 1 : ℕ) : ℤ)) (n + 1 : ℕ), T g ^ 2 := fun d hd => by
    rw [← sum_image (f := fun g => T g ^ 2) (g := fun g => g + d) (fun x _ y _ h => by
      dsimp only at h; omega)]
    refine sum_le_sum_of_subset_of_nonneg (fun g hg => ?_) fun _ _ _ => sq_nonneg _
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hg
    rw [mem_Icc] at hx ⊢; push_cast; omega
  have h3 := shift 1 (Or.inl rfl)
  have h4 := shift (-1) (Or.inr rfl)
  simp only [← sub_eq_add_neg] at h4
  refine h1.trans ?_
  rw [← mul_sum, sum_add_distrib]
  have h5 : ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) - 1) / 4 = (n : ℝ) * (n + 1) / 4 := by push_cast; ring
  rw [h5] at h2
  calc _ ≤ α ^ 2 / 2 * ((n : ℝ) * (n + 1) / 4 * Df f g₀ K + (n : ℝ) * (n + 1) / 4 * Df f g₀ K) := by
        gcongr
        · exact h4.trans h2
        · exact h3.trans h2
    _ = _ := by ring

end Hardy

end ThreeSpin
