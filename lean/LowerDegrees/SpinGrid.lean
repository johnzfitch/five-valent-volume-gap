/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): the sites
`|ℓ - k| ≤ J ≤ ℓ + k` in the indices of the two chains, and the free first row for all three walls.

* `spinIn`, `spinCol`: the walls and the colour of the sources, `2ℓ = 2m + 2i`, `2k = N + 2j`;
* `spin_image`: no output of a source is lost;
* `spin_solution`: a solution with the values of a source vector outside the triangle in the first row can
  be cut down to the sources.
-/
import SharpSlope.FiniteRay

namespace LowerDegrees

open Matrix Finset Module.End UniformGap ThreeSpin SharpSlope UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- The three walls. -/
def spinIn (S m N i j : ℕ) : Prop :=
  S ≤ 2 * m + 2 * i + (N + 2 * j) ∧ 2 * m + 2 * i ≤ S + (N + 2 * j) ∧ N + 2 * j ≤ S + (2 * m + 2 * i)
/-- The colour of the sources, `ℓ + k - J` odd. -/
def spinOdd (S m N i j : ℕ) : Prop := (2 * (m : ℤ) + 2 * i + (N + 2 * j) - S) % 4 = 2
/-- The colour of the outputs. -/
def spinEven (S m N i j : ℕ) : Prop := (2 * (m : ℤ) + 2 * i + (N + 2 * j) - S) % 4 = 0
/-- The sources. -/
def spinSrc (S m N i j : ℕ) : Prop := spinIn S m N i j ∧ spinOdd S m N i j

instance (S m N i j : ℕ) : Decidable (spinIn S m N i j) := by unfold spinIn; infer_instance
instance (S m N i j : ℕ) : Decidable (spinOdd S m N i j) := by unfold spinOdd; infer_instance
instance (S m N i j : ℕ) : Decidable (spinSrc S m N i j) := by unfold spinSrc; infer_instance

/-- The two cases of the theorem: `N` even with `b = a + 2r`, `N = 2(r + m + s)`, or the wall `ℓ - k ≤ J` is
automatic. -/
def spinCase (S a b m N : ℕ) : Prop :=
  (∃ r s : ℕ, b = a + 2 * r ∧ N = 2 * (r + m + s)) ∨ 2 * m + 2 * b ≤ S + N

variable {S a b m N : ℕ}

/-- A vector on the sources. -/
def spinOn (S m N : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : Prop :=
  ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ¬spinSrc S m N i j → ψ i j = 0

theorem spin_ext0 {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (h : spinOn S m N ψ) {i j : ℕ}
    (hs : ¬spinSrc S m N i j) : ext0 ψ i j = 0 := by
  unfold ext0
  split_ifs with h1
  · exact h _ _ hs
  · rfl

/-- **No output of a source is lost.** -/
theorem spin_image {y : ℕ → ℝ} (hc : spinCase S a b m N) (hp : N % 2 = S % 2)
    {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (h : spinOn S m N ψ) (i : Fin (b + 1)) (j : Fin (a + 1))
    (ht : ¬(spinIn S m N i j ∧ spinEven S m N i j)) : genZ y b m a ψ i j = 0 := by
  have hi := i.2
  rw [genZ_nbr]
  have key : ∀ i' j' : ℕ, (i' = i + 1 ∧ j' = j) ∨ (i = i' + 1 ∧ j' = j) ∨ (i' = i ∧ j' = j + 1) ∨
      (i' = i ∧ (j : ℕ) = j' + 1) → ext0 ψ i' j' = 0 := fun i' j' hh => by
    refine spin_ext0 h fun hs => ht ?_
    unfold spinSrc spinIn spinOdd at hs
    unfold spinIn spinEven
    rcases hc with ⟨r, s, hb, hN⟩ | hc
    · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
    · rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  rw [key (i + 1) j (by omega), key i (j + 1) (by omega)]
  split_ifs with h1 h2 h2
  · ring
  · rw [key i (j - 1) (by omega)]; ring
  · rw [key (i - 1) j (by omega)]; ring
  · rw [key (i - 1) j (by omega), key i (j - 1) (by omega)]; ring

/-- An array that solves the equations and vanishes in the first row is zero. -/
theorem spin_unique {n : ℝ} {g : ℕ → ℕ → ℝ} (h0 : ∀ i j, b + 1 ≤ i ∨ a + 1 ≤ j → g i j = 0)
    (h1 : ∀ i j, i < b + 1 → j < a + 1 → idxOp (b + 1) m (starkLink (a + 1) n) g i j = 0)
    (h2 : ∀ j, g 0 j = 0) : ∀ i j, g i j = 0 := by
  have main : ∀ i, ∀ i' ≤ i, ∀ j, g i' j = 0 := by
    intro i
    induction i with
    | zero => intro i' hi' j; obtain rfl : i' = 0 := by omega
              exact h2 j
    | succ i ih =>
      intro i' hi' j
      rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
      · exact ih i' (by omega) j
      obtain rfl : i' = i + 1 := by omega
      by_cases hin : i + 1 < b + 1 ∧ j < a + 1
      swap
      · exact h0 _ _ (by omega)
      have hk := h1 i j (by omega) hin.2
      unfold idxOp chainOp at hk
      beta_reduce at hk
      rw [ih i le_rfl (j + 1), ih i le_rfl (j - 1), ih (i - 1) (by omega) j] at hk
      simp only [mul_zero, ite_self, zero_add, add_zero] at hk
      exact (mul_eq_zero.1 hk).resolve_left
        (starkLink_ne_zero (N := b + 1) (m := m) (Nat.cast_nonneg m) (i + 1) (by omega) hin.1)
  exact fun i j => main i i le_rfl j

/-- **The free first row**: a kernel vector on the source colour that is inside in the first row stays
inside. -/
theorem spin_free {n : ℝ} (hn : n = (N : ℝ) / 2) (hc : spinCase S a b m N) (hp : N % 2 = S % 2)
    {δ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (hker : ∀ i j, genZ (starkLink (a + 1) n) b m a δ i j = 0)
    (hcol : ∀ i j : ℕ, ¬spinOdd S m N i j → ext0 δ i j = 0)
    (h0 : ∀ j, ¬spinSrc S m N 0 j → ext0 δ 0 j = 0) : spinOn S m N δ := by
  -- the two walls that are preserved by the march
  have two : ∀ i : ℕ, ∀ i' ≤ i, ∀ j, (2 * m + 2 * i' + (N + 2 * j) < S ∨ S + (2 * m + 2 * i') < N + 2 * j) →
      ext0 δ i' j = 0 := by
    intro i
    induction i with
    | zero =>
      intro i' hi' j hs
      obtain rfl : i' = 0 := by omega
      exact h0 j fun h => by unfold spinSrc spinIn at h; omega
    | succ i ih =>
      intro i' hi' j hs
      rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
      · exact ih i' (by omega) j hs
      obtain rfl : i' = i + 1 := by omega
      by_cases ho : spinOdd S m N (i + 1) j
      swap
      · exact hcol _ _ ho
      by_cases hin : i + 1 < b + 1 ∧ j < a + 1
      swap
      · exact ext0_out _ hin
      unfold spinOdd at ho
      have hk := hker ⟨i, by omega⟩ ⟨j, hin.2⟩
      rw [genZ_nbr] at hk
      dsimp only at hk
      rw [ih i le_rfl (j + 1) (by omega)] at hk
      have hl := starkLink_ne_zero (N := b + 1) (m := m) (Nat.cast_nonneg m) (i + 1) (by omega) hin.1
      have : starkLink (b + 1) m (i + 1) * ext0 δ (i + 1) j = 0 := by
        split_ifs at hk with h1 h2 h2
        · linarith
        · rw [ih i le_rfl (j - 1) (by omega)] at hk; linarith
        · rw [ih (i - 1) (by omega) j (by omega)] at hk; linarith
        · rw [ih (i - 1) (by omega) j (by omega), ih i le_rfl (j - 1) (by omega)] at hk; linarith
      exact (mul_eq_zero.1 this).resolve_left hl
  intro i j hs
  rw [← ext0_apply δ]
  by_cases ho : spinOdd S m N i j
  swap
  · exact hcol _ _ ho
  by_cases hw : 2 * m + 2 * (i : ℕ) + (N + 2 * j) < S ∨ S + (2 * m + 2 * (i : ℕ)) < N + 2 * j
  · exact two i i le_rfl j hw
  have hw3 : S + (N + 2 * (j : ℕ)) < 2 * m + 2 * i := by
    unfold spinSrc spinIn at hs
    by_contra h3
    exact hs ⟨⟨by omega, by omega, by omega⟩, ho⟩
  have hi := i.2
  rcases hc with ⟨r, s, hb, hN⟩ | hc
  swap
  · omega
  -- the wall `ℓ - k ≤ J`
  have n0 : 0 ≤ n := by rw [hn]; positivity
  choose f f0 f1 f2 f3 using fun j₀ : Fin (a + 1) => march_exists (N := b + 1) (N' := a + 1) (m := m) (n := n)
    (Nat.cast_nonneg m) n0 (by omega) j₀.2
  have key := spin_unique (a := a) (b := b) (m := m) (n := n)
    (g := fun i j => ext0 δ i j - ∑ j₀ : Fin (a + 1), f j₀ i j * ext0 δ 0 j₀) (fun i j h => by
      rw [ext0_out _ (by omega), sum_eq_zero fun j₀ _ => by rw [f0 j₀ i j h, zero_mul], sub_zero])
    (fun i j hi hj => by
      have k1 : idxOp (b + 1) m (starkLink (a + 1) n) (ext0 δ) i j = 0 := by
        rw [← hker ⟨i, hi⟩ ⟨j, hj⟩, genZ_apply]
      have k2 : ∀ j₀, idxOp (b + 1) m (starkLink (a + 1) n) (f j₀) i j = 0 := fun j₀ =>
        f2 j₀ i j hi hj (Or.inr (Or.inl ⟨r, by omega⟩))
      have k3 : idxOp (b + 1) m (starkLink (a + 1) n)
          (fun i j => ext0 δ i j - ∑ j₀ : Fin (a + 1), f j₀ i j * ext0 δ 0 j₀) i j =
          idxOp (b + 1) m (starkLink (a + 1) n) (ext0 δ) i j -
            ∑ j₀, idxOp (b + 1) m (starkLink (a + 1) n) (f j₀) i j * ext0 δ 0 j₀ := by
        have e1 := chainOp_sum univ (starkLink (b + 1) m) (fun (j₀ : Fin (a + 1)) i => f j₀ i j)
          (fun j₀ => ext0 δ 0 j₀) i
        have e2 := chainOp_sum univ (starkLink (a + 1) n) (fun (j₀ : Fin (a + 1)) j => f j₀ i j)
          (fun j₀ => ext0 δ 0 j₀) j
        have sb : ∀ (c X Y : ℕ → ℝ) k, chainOp c (fun k => X k - Y k) k = chainOp c X k - chainOp c Y k :=
          fun c X Y k => by unfold chainOp; split_ifs <;> ring
        unfold idxOp
        beta_reduce at e1 e2 ⊢
        rw [sb, sb, e1, e2]
        simp only [add_mul, sum_add_distrib]
        ring
      rw [k3, k1, sum_eq_zero fun j₀ _ => by rw [k2, zero_mul], sub_zero])
    (fun j => by
      by_cases hj : j < a + 1
      · rw [sum_eq_single ⟨j, hj⟩]
        · rw [f1, ite_eq_left rfl, one_mul, sub_self]
        · intro j₀ _ h
          rw [f1, ite_eq_right (fun h' => h (Fin.ext h'.symm)), zero_mul]
        · exact fun h => absurd (mem_univ _) h
      · rw [ext0_out _ (by omega), sum_eq_zero fun j₀ _ => by rw [f0 j₀ 0 j (by omega), zero_mul], sub_zero])
    i j
  rw [sub_eq_zero.1 key]
  refine sum_eq_zero fun j₀ _ => ?_
  by_cases h : spinSrc S m N 0 j₀
  · rw [f3 j₀ r s (by omega) (by rw [hn, hN]; push_cast; ring) i j (by
      unfold spinSrc spinIn at h; omega), zero_mul]
  · rw [h0 _ h, mul_zero]

/-- **Cutting a solution down to the sources.** -/
theorem spin_solution {n : ℝ} (hn : n = (N : ℝ) / 2) (hc : spinCase S a b m N) (hp : N % 2 = S % 2)
    {ψ₀ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ} (h₀ : spinOn S m N ψ₀)
    (h : genZ (starkLink (a + 1) n) b m a ψ = genZ (starkLink (a + 1) n) b m a ψ₀)
    (h1 : ∀ j : Fin (a + 1), spinOdd S m N 0 j → ¬spinSrc S m N 0 j → ψ 0 j = ψ₀ 0 j) :
    ∃ φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, spinOn S m N φ ∧
      genZ (starkLink (a + 1) n) b m a φ = genZ (starkLink (a + 1) n) b m a ψ₀ ∧
      ∀ i j, φ i j ^ 2 ≤ ψ i j ^ 2 := by
  set y := starkLink (a + 1) n with hy
  set φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ :=
    Matrix.of fun i j => if spinOdd S m N i j then ψ i j else 0 with hφ
  have e1 : ∀ i j : ℕ, spinOdd S m N i j → ext0 φ i j = ext0 ψ i j := fun i j ho => by
    unfold ext0
    split_ifs
    · rw [hφ, of_apply, ite_eq_left ho]
    · rfl
  have e0 : ∀ i j : ℕ, ¬spinOdd S m N i j → ext0 φ i j = 0 := fun i j ho => by
    unfold ext0
    split_ifs
    · rw [hφ, of_apply, ite_eq_right ho]
    · rfl
  have hZ : genZ y b m a φ = genZ y b m a ψ₀ := by
    ext i j
    by_cases ho : spinOdd S m N i j
    · rw [spin_image hc hp h₀ i j (fun ht => by unfold spinOdd at ho; have := ht.2; unfold spinEven at this; omega),
        genZ_nbr]
      have key : ∀ i' j' : ℕ, (i' = i + 1 ∧ j' = j) ∨ (i = i' + 1 ∧ j' = j) ∨
          (i' = i ∧ j' = j + 1) ∨ (i' = i ∧ (j : ℕ) = j' + 1) → ext0 φ i' j' = 0 := fun i' j' hh => by
        refine e0 _ _ fun hs => ?_
        unfold spinOdd at *
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [key (i + 1) j (by omega), key i (j + 1) (by omega)]
      split_ifs with h1 h2 h2
      · ring
      · rw [key i (j - 1) (by omega)]; ring
      · rw [key (i - 1) j (by omega)]; ring
      · rw [key (i - 1) j (by omega), key i (j - 1) (by omega)]; ring
    · rw [← h, genZ_nbr, genZ_nbr]
      have key : ∀ i' j' : ℕ, (i' = i + 1 ∧ j' = j) ∨ (i = i' + 1 ∧ j' = j) ∨
          (i' = i ∧ j' = j + 1) ∨ (i' = i ∧ (j : ℕ) = j' + 1) → ext0 φ i' j' = ext0 ψ i' j' :=
        fun i' j' hh => by
        refine e1 _ _ ?_
        unfold spinOdd at *
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [key (i + 1) j (by omega), key i (j + 1) (by omega)]
      split_ifs with h1 h2 h2
      · ring
      · rw [key i (j - 1) (by omega)]
      · rw [key (i - 1) j (by omega)]
      · rw [key (i - 1) j (by omega), key i (j - 1) (by omega)]
  refine ⟨φ, ?_, hZ, fun i j => ?_⟩
  · have hrow : ∀ i j, ext0 (φ - ψ₀) i j = ext0 φ i j - ext0 ψ₀ i j := fun i j => by
      unfold ext0; split_ifs <;> simp
    have hfree := spin_free hn hc hp (δ := φ - ψ₀) (fun i j => by
        have := congrFun (congrFun hZ i) j
        rw [genZ_nbr, genZ_nbr] at this
        rw [genZ_nbr]
        simp only [hrow]
        split_ifs at this ⊢ <;> linear_combination this)
      (fun i j ho => by rw [hrow, e0 i j ho, spin_ext0 h₀ fun hs => ho hs.2, sub_zero])
      (fun j hs => by
        by_cases ho : spinOdd S m N 0 j
        · rw [hrow, e1 _ _ ho]
          unfold ext0
          split_ifs with hj
          · rw [sub_eq_zero]; exact h1 ⟨j, hj.2⟩ ho hs
          · exact sub_self _
        · rw [hrow, e0 _ _ ho, spin_ext0 h₀ hs, sub_zero])
    intro i j hs
    have := hfree i j hs
    rw [Matrix.sub_apply, h₀ i j hs, sub_zero] at this
    exact this
  · rw [hφ, of_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _

end LowerDegrees
