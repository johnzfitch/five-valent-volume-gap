/-
The columns of the grid at one triple product: the chain `FourEig S a b C μ` of the four doubled spins `S, a, b, C`,
its symmetry in the four spins, and its identification with the matrix `fourMatrix` of the sorted spins. Used for
Theorems 3.1 and 1.3 of "The Volume Gap at Five-Valent Vertices" for the operator.
-/
import VolumeGap.OperatorGrid
import VolumeGap.FourValent

namespace VolumeGap

open Matrix Finset Module.End

/-- `μ` is an eigenvalue of `4 J₁·(J₂ × J₃)` on the chain of the four doubled spins `S, a, b, C`: the column
`2c = C` of the grid with weight one. -/
def FourEig (S a b C : ℕ) (μ : ℝ) : Prop :=
  ∃ w : ℤ → ℝ, (∀ B, (B, (C : ℤ)) ∉ gridSite S a b C 0 → w B = 0) ∧ (∃ B, w B ≠ 0) ∧
    ∀ B, (B, (C : ℤ)) ∈ gridSite S a b C 0 →
      gridX S a b (B + 2, C) * w (B + 2) + gridX S a b (B, C) * w (B - 2) = μ * w B

lemma mem_gridSite_col {S a b c d C : ℕ} {B : ℤ} : (B, (C : ℤ)) ∈ gridSite S a b c d ↔
    ((c : ℤ) - d ≤ C ∧ (d : ℤ) - c ≤ C ∧ C ≤ c + d ∧ ((C : ℤ) - c - d) % 2 = 0) ∧
      (B, (C : ℤ)) ∈ gridSite S a b C 0 := by
  rw [mem_gridSite, mem_gridSite]
  push_cast
  constructor <;> intro h <;> omega

/-- The eigenvalues of the grid with one triple product are those of its columns. The same holds for all
weights when the last spin is `0`. -/
theorem hasEigenvalue_grid_iff_fourEig {α β : ℝ} (hα : 0 < α) {S a b c d : ℕ} (hβ : β = 0 ∨ d = 0) {μ : ℝ} :
    HasEigenvalue (toLin' (gridMatrix α β S a b c d)) μ ↔
      ∃ C : ℕ, ((c : ℤ) - d ≤ C ∧ (d : ℤ) - c ≤ C ∧ C ≤ c + d ∧ ((C : ℤ) - c - d) % 2 = 0) ∧
        FourEig S a b C (μ / α) := by
  rw [hasEigenvalue_gridMatrix_iff]
  -- the second triple product does not act
  have hD : ∀ v : ℤ × ℤ → ℝ, (∀ p, p ∉ gridSite S a b c d → v p = 0) → ∀ p ∈ gridSite S a b c d,
      gridOp α β S a b c d v p =
        α * (gridX S a b (p.1 + 2, p.2) * v (p.1 + 2, p.2) + gridX S a b p * v (p.1 - 2, p.2)) := by
    intro v hv p hp
    rw [gridOp_apply, abs_of_pos hα]
    rcases hβ with rfl | rfl
    · rw [abs_zero]; ring
    · rw [mem_gridSite] at hp
      push_cast at hp
      rw [hv (p.1, p.2 + 2) (by rw [mem_gridSite]; push_cast; omega),
        hv (p.1, p.2 - 2) (by rw [mem_gridSite]; push_cast; omega)]
      ring
  constructor
  · rintro ⟨v, hv, ⟨⟨B₀, C₀⟩, hne⟩, h⟩
    have hmem : (B₀, C₀) ∈ gridSite S a b c d := by by_contra hn; exact hne (hv _ hn)
    have h0 : 0 ≤ C₀ := by rw [mem_gridSite] at hmem; omega
    obtain ⟨C, rfl⟩ := Int.eq_ofNat_of_zero_le h0
    have hC := (mem_gridSite_col.1 hmem).1
    refine ⟨C, hC, fun B => v (B, C), fun B hB => hv _ fun h' => hB (mem_gridSite_col.1 h').2,
      ⟨B₀, hne⟩, fun B hB => ?_⟩
    have hB' := mem_gridSite_col.2 ⟨hC, hB⟩
    have h1 := h _ hB'
    rw [hD v hv _ hB'] at h1
    dsimp only at h1
    rw [div_mul_eq_mul_div, eq_div_iff hα.ne', mul_comm, h1]
  · rintro ⟨C, hC, w, hw, ⟨B₀, hne⟩, h⟩
    obtain ⟨v, hvd⟩ : ∃ v : ℤ × ℤ → ℝ, v = fun p => if p.2 = (C : ℤ) then w p.1 else 0 := ⟨_, rfl⟩
    have hv1 : ∀ B, v (B, C) = w B := fun B => by rw [hvd]; exact ite_eq_left rfl
    have hv : ∀ p, p ∉ gridSite S a b c d → v p = 0 := by
      rintro ⟨B, D⟩ hp
      by_cases hDC : D = C
      · subst hDC
        rw [hv1]
        exact hw B fun h' => hp (mem_gridSite_col.2 ⟨hC, h'⟩)
      · rw [hvd]; exact ite_eq_right hDC
    refine ⟨v, hv, ⟨(B₀, C), by rwa [hv1]⟩, ?_⟩
    rintro ⟨B, D⟩ hp
    rw [hD v hv _ hp]
    dsimp only
    by_cases hDC : D = C
    · subst hDC
      rw [hv1, hv1, hv1, h B (mem_gridSite_col.1 hp).2, ← mul_assoc, mul_div_cancel₀ _ hα.ne']
    · have : ∀ B', v (B', D) = 0 := fun B' => by rw [hvd]; exact ite_eq_right hDC
      rw [this, this, this]; ring

/-! ### The symmetry in the four spins -/

lemma gridX_eq_heron (S a b : ℕ) (B C : ℤ) : gridX S a b (B, C) =
    √(heron (a / 2) (b / 2) (B / 2) / (4 * ((B : ℝ) / 2) ^ 2 - 1)) * √(heron (S / 2) (C / 2) (B / 2)) := by
  unfold gridX pairLinkSq heron gridF gridG
  dsimp only
  congr 2
  · congr 1; ring
  · ring

lemma heron_comm (a b k : ℝ) : heron a b k = heron b a k := by unfold heron; ring

lemma fourEig_swap03 {S a b C : ℕ} {μ : ℝ} (h : FourEig S a b C μ) : FourEig C a b S μ := by
  obtain ⟨w, h1, h2, h3⟩ := h
  have hs : ∀ B, (B, (S : ℤ)) ∈ gridSite C a b S 0 ↔ (B, (C : ℤ)) ∈ gridSite S a b C 0 := fun B => by
    rw [mem_gridSite, mem_gridSite]; push_cast; constructor <;> intro h <;> omega
  have hX : ∀ B : ℤ, gridX C a b (B, S) = gridX S a b (B, C) := fun B => by
    rw [gridX_eq_heron, gridX_eq_heron, Int.cast_natCast, Int.cast_natCast, heron_comm (C / 2)]
  refine ⟨w, fun B hB => h1 B fun h' => hB ((hs B).2 h'), h2, fun B hB => ?_⟩
  rw [hX, hX]
  exact h3 B ((hs B).1 hB)

lemma fourEig_iff_equal {S a b C : ℕ} {μ : ℝ} :
    FourEig S a b C μ ↔ HasEigenvalue (toLin' (gridMatrix 1 1 S a b C 0)) μ := by
  rw [hasEigenvalue_grid_iff_fourEig one_pos (Or.inr rfl), div_one]
  constructor
  · exact fun h => ⟨C, by push_cast; omega, h⟩
  · rintro ⟨D, hD, h⟩
    obtain rfl : D = C := by push_cast at hD; omega
    exact h

lemma fourEig_swap12 {S a b C : ℕ} {μ : ℝ} (h : FourEig S a b C μ) : FourEig S b a C μ := by
  rw [fourEig_iff_equal] at h ⊢
  exact (gridMatrix_perm 1 S ![a, b, C, 0] (Equiv.swap 0 1) μ).2 h

lemma fourEig_swap23 {S a b C : ℕ} {μ : ℝ} (h : FourEig S a b C μ) : FourEig S a C b μ := by
  rw [fourEig_iff_equal] at h ⊢
  exact (gridMatrix_perm 1 S ![a, b, C, 0] (Equiv.swap 1 2) μ).2 h

/-- The spectrum of the four-valent chain does not depend on the order of the four spins. -/
theorem fourEig_perm (σ : Equiv.Perm (Fin 4)) (μ : ℝ) : ∀ a : Fin 4 → ℕ,
    FourEig (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) μ ↔ FourEig (a 0) (a 1) (a 2) (a 3) μ := by
  have hσ : σ ∈ Subgroup.closure ({finRotate 4, Equiv.swap 0 (finRotate 4 0)} :
      Set (Equiv.Perm (Fin 4))) := by
    rw [Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0]
    trivial
  induction hσ using Subgroup.closure_induction with
  | mem σ hσ =>
    intro a
    rcases hσ with rfl | hσ
    · change FourEig (a 1) (a 2) (a 3) (a 0) μ ↔ _
      exact ⟨fun h => fourEig_swap12 (fourEig_swap23 (fourEig_swap03 h)),
        fun h => fourEig_swap03 (fourEig_swap23 (fourEig_swap12 h))⟩
    · rw [Set.mem_singleton_iff] at hσ
      subst hσ
      change FourEig (a 1) (a 0) (a 2) (a 3) μ ↔ _
      have key : ∀ {S x y C : ℕ}, FourEig S x y C μ → FourEig x S y C μ := fun h =>
        fourEig_swap12 (fourEig_swap23 (fourEig_swap03 (fourEig_swap23 (fourEig_swap12 h))))
      exact ⟨key, key⟩
  | one => intro a; rfl
  | mul σ τ _ _ h1 h2 => intro a; exact (h2 (a ∘ σ)).trans (h1 a)
  | inv σ _ h =>
    intro a
    have := h (a ∘ (σ⁻¹ : Equiv.Perm (Fin 4)))
    have e : ∀ i, (a ∘ (σ⁻¹ : Equiv.Perm (Fin 4))) (σ i) = a i := fun i =>
      congrArg a (σ.symm_apply_apply i)
    rw [e, e, e, e] at this
    exact this.symm

/-! ### The sorted spins -/

/-- A nonzero eigenvalue needs two sites. -/
lemma FourEig.two_sites {S a b C : ℕ} {μ : ℝ} (h : FourEig S a b C μ) (h0 : μ ≠ 0) :
    ∃ B, (B, (C : ℤ)) ∈ gridSite S a b C 0 ∧ (B + 2, (C : ℤ)) ∈ gridSite S a b C 0 := by
  obtain ⟨w, h1, ⟨B, hB⟩, h3⟩ := h
  have hm : (B, (C : ℤ)) ∈ gridSite S a b C 0 := by by_contra hn; exact hB (h1 B hn)
  by_cases h4 : (B + 2, (C : ℤ)) ∈ gridSite S a b C 0
  · exact ⟨B, hm, h4⟩
  by_cases h5 : (B - 2, (C : ℤ)) ∈ gridSite S a b C 0
  · exact ⟨B - 2, h5, by rwa [sub_add_cancel]⟩
  have := h3 B hm
  rw [h1 _ h4, h1 _ h5, mul_zero, mul_zero, add_zero] at this
  exact absurd this.symm (mul_ne_zero h0 hB)

namespace Sorted4

variable (s : Sorted4)

/-- The doubled lowest pair spin. -/
def low : ℕ := max (s.a₂ - s.a₁) (s.a₄ - s.a₃)

lemma mem_site {B : ℤ} : (B, (s.a₄ : ℤ)) ∈ gridSite s.a₃ s.a₁ s.a₂ s.a₄ 0 ↔
    ∃ i : ℕ, i < s.dim4 ∧ B = s.low + 2 * i := by
  have h1 := s.h₁₂
  have h2 := s.h₂₃
  have h3 := s.h₃₄
  obtain ⟨t, h4⟩ := s.even
  have h5 := s.dim
  rw [mem_gridSite]
  unfold dim4 low
  push_cast
  constructor
  · intro h
    exact ⟨((B - max (s.a₂ - s.a₁ : ℕ) (s.a₄ - s.a₃ : ℕ)) / 2).toNat, by omega, by omega⟩
  · rintro ⟨i, hi, rfl⟩
    omega

lemma link_eq {i : ℕ} (hi : i ≤ s.dim4) :
    gridX s.a₃ s.a₁ s.a₂ (s.low + 2 * i, s.a₄) = 4 * s.link i := by
  have h1 := s.h₁₂
  have h3 := s.h₃₄
  obtain ⟨t, h4⟩ := s.even
  have h5 := s.dim
  have hp : 0 ≤ pairLinkSq s.a₁ s.a₂ (((s.low + 2 * i : ℤ) : ℝ) / 2) := by
    unfold dim4 at hi
    unfold low
    refine pairLinkSq_nonneg ?_ ?_ ?_ <;> omega
  have e : (((s.low + 2 * i : ℤ) : ℝ) / 2) = s.mg + i := by
    unfold mg low; push_cast; ring
  have e2 : pairLinkSq s.a₁ s.a₂ (((s.low + 2 * i : ℤ) : ℝ) / 2) =
      heron s.j₁ s.j₂ (s.mg + i) / (4 * (s.mg + i) ^ 2 - 1) := by
    rw [e]; unfold pairLinkSq heron j₁ j₂; congr 1; ring
  rw [e2] at hp
  rw [gridX_eq_heron, e]
  change √(heron s.j₁ s.j₂ (s.mg + i) / (4 * (s.mg + i) ^ 2 - 1)) *
    √(heron (s.a₃ / 2) (((s.a₄ : ℕ) : ℤ) / 2) (s.mg + i)) = _
  rw [Int.cast_natCast]
  change _ * √(heron s.j₃ s.j₄ (s.mg + i)) = _
  have h16 : (4 : ℝ) = √16 := by rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_mul hp, link]
  conv_rhs => rw [h16, ← Real.sqrt_mul (by norm_num)]
  congr 1
  rw [fourSq, mul_div_assoc', mul_div_mul_left _ _ (by norm_num : (16 : ℝ) ≠ 0), div_mul_eq_mul_div]

/-- The chain of the sorted spins, with the two smallest coupled, is `4` times the four-valent matrix. -/
theorem fourEig_iff {μ : ℝ} :
    FourEig s.a₃ s.a₁ s.a₂ s.a₄ μ ↔ HasEigenvalue (toLin' (fourMatrix s)) (μ / 4) := by
  rw [hasEigenvalue_iff_mulVec]
  have hd := s.two_le_dim4
  constructor
  · rintro ⟨w, h1, ⟨B, hB⟩, h3⟩
    obtain ⟨X, hXd⟩ : ∃ X : ℕ → ℝ, X = fun i : ℕ => w (s.low + 2 * i) := ⟨_, rfl⟩
    have hX : ∀ k, s.dim4 ≤ k → X k = 0 := fun k hk => by
      rw [hXd]
      refine h1 _ fun h => ?_
      obtain ⟨i, hi, h2⟩ := s.mem_site.1 h
      omega
    obtain ⟨i, hi, rfl⟩ := s.mem_site.1 (by by_contra hn; exact hB (h1 B hn))
    refine ⟨fun j => X j, fun h => hB ?_, ?_⟩
    · have := congrFun h ⟨i, hi⟩
      simpa [hXd] using this
    · funext j
      have h4 := h3 _ (s.mem_site.2 ⟨j, j.2, rfl⟩)
      rw [fourMatrix, jacobi_mulVec_ext s.link_zero hX]
      have e1 : (s.low + 2 * ((j : ℕ) : ℤ) + 2) = s.low + 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e1, s.link_eq j.2.le, s.link_eq (i := j + 1) j.2] at h4
      have e2 : s.link j * w (s.low + 2 * ((j : ℕ) : ℤ) - 2) = s.link j * X (j - 1) := by
        rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
        · rw [h0, s.link_zero, zero_mul, zero_mul]
        · rw [hXd]
          dsimp only
          congr 2
          omega
      have e3 : w (s.low + 2 * ((j + 1 : ℕ) : ℤ)) = X (j + 1) := by rw [hXd]
      have e4 : w (s.low + 2 * ((j : ℕ) : ℤ)) = X j := by rw [hXd]
      rw [e3, e4] at h4
      rw [← e2, Pi.smul_apply, smul_eq_mul]
      linear_combination h4 / 4
  · rintro ⟨x, hx0, hx⟩
    obtain ⟨X, hX, rfl⟩ := exists_extension x
    obtain ⟨w, hwd⟩ : ∃ w : ℤ → ℝ, w = fun B => if (B, (s.a₄ : ℤ)) ∈ gridSite s.a₃ s.a₁ s.a₂ s.a₄ 0 then
      X ((B - s.low) / 2).toNat else 0 := ⟨_, rfl⟩
    have hw1 : ∀ B, (B, (s.a₄ : ℤ)) ∉ gridSite s.a₃ s.a₁ s.a₂ s.a₄ 0 → w B = 0 := fun B hB => by
      rw [hwd]; exact ite_eq_right hB
    have hw : ∀ i : ℕ, w (s.low + 2 * i) = X i := by
      intro i
      by_cases hi : i < s.dim4
      · rw [hwd]
        beta_reduce
        rw [ite_eq_left (s.mem_site.2 ⟨i, hi, rfl⟩)]
        congr 1
        omega
      · rw [hX i (by omega)]
        refine hw1 _ fun h => ?_
        obtain ⟨j, hj, h2⟩ := s.mem_site.1 h
        omega
    refine ⟨w, hw1, ?_, ?_⟩
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 hx0
      exact ⟨s.low + 2 * (j : ℕ), by rw [hw]; exact hj⟩
    · intro B hB
      obtain ⟨j, hj, rfl⟩ := s.mem_site.1 hB
      have h4 := congrFun hx ⟨j, hj⟩
      rw [fourMatrix, jacobi_mulVec_ext s.link_zero hX, Pi.smul_apply, smul_eq_mul] at h4
      dsimp only at h4
      have e1 : ((s.low : ℤ) + 2 * (j : ℤ) + 2) = s.low + 2 * ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      have e2 : s.link j * w (s.low + 2 * (j : ℤ) - 2) = s.link j * X (j - 1) := by
        rcases Nat.eq_zero_or_pos j with h0 | h0
        · rw [h0, s.link_zero, zero_mul, zero_mul]
        · rw [← hw (j - 1)]
          congr 2
          omega
      rw [e1, s.link_eq hj.le, s.link_eq (i := j + 1) hj, hw, hw]
      linear_combination 4 * h4 + 4 * e2

end Sorted4

/-- Every nonzero eigenvalue of a chain is one of the four-valent matrix of the sorted spins. -/
theorem FourEig.exists_sorted {a : Fin 4 → ℕ} {μ : ℝ} (h : FourEig (a 0) (a 1) (a 2) (a 3) μ) (h0 : μ ≠ 0) :
    ∃ (s : Sorted4) (σ : Equiv.Perm (Fin 4)), a ∘ σ = ![s.a₁, s.a₂, s.a₃, s.a₄] ∧
      HasEigenvalue (toLin' (fourMatrix s)) (μ / 4) := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm (Fin 4), Monotone (a ∘ σ) := ⟨Tuple.sort a, Tuple.monotone_sort a⟩
  have m1 : a (σ 0) ≤ a (σ 1) := hσ (by decide)
  have m2 : a (σ 1) ≤ a (σ 2) := hσ (by decide)
  have m3 : a (σ 2) ≤ a (σ 3) := hσ (by decide)
  have h1 : FourEig (a (σ 2)) (a (σ 0)) (a (σ 1)) (a (σ 3)) μ :=
    fourEig_swap23 (fourEig_swap12 (fourEig_swap23 (fourEig_swap12 (fourEig_swap03 (fourEig_swap23
      ((fourEig_perm σ μ a).2 h))))))
  obtain ⟨B, h2, h3⟩ := h1.two_sites h0
  rw [mem_gridSite] at h2 h3
  push_cast at h2 h3
  refine ⟨⟨a (σ 0), a (σ 1), a (σ 2), a (σ 3), by omega, m1, m2, m3, ?_, by omega⟩, σ, ?_, ?_⟩
  · rw [Nat.even_iff]; omega
  · ext i; fin_cases i <;> rfl
  · exact (Sorted4.fourEig_iff _).1 h1

end VolumeGap
