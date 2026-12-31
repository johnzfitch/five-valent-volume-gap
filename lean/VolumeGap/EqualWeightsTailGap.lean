/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the gap from inequalities between the coefficients of the two
chains.
-/
import VolumeGap.EqualWeightsLattice
import VolumeGap.EqualWeightsTailDefs

namespace VolumeGap

open Finset

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- `n²` and `m²` of a pair of legs. -/
noncomputable def nSq (a b : ℕ) : ℝ := (((a : ℝ) + b) / 2 + 1) ^ 2
noncomputable def mSq (a b : ℕ) : ℝ := (((a : ℝ) - b) / 2) ^ 2

lemma pairLinkSq_tP (a b : ℕ) (L : ℝ) : pairLinkSq a b L = tP (nSq a b) (mSq a b) L / (4 * L ^ 2 - 1) := rfl

lemma gridX_sq_of {p : ℤ × ℤ} (h1 : (a₂ : ℤ) - a₃ ≤ p.1)
    (h2 : (a₃ : ℤ) - a₂ ≤ p.1) (h3 : p.1 ≤ a₂ + a₃ + 2) (h4 : -(S : ℤ) ≤ p.1 - p.2)
    (h5 : p.1 - p.2 ≤ S + 2) (h6 : (S : ℤ) ≤ p.1 + p.2) :
    gridX S a₂ a₃ p ^ 2 = tP (nSq a₂ a₃) (mSq a₂ a₃) (p.1 / 2) / (4 * ((p.1 : ℝ) / 2) ^ 2 - 1) *
      (gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2)) := by
  obtain ⟨x1, x2, x3⟩ := gridX_factors_nonneg h1 h2 h3 h4 h5 h6
  rw [gridX, mul_pow, Real.sq_sqrt x1, Real.sq_sqrt (mul_nonneg x2 x3), pairLinkSq_tP]

lemma gridD_sq_of {p : ℤ × ℤ} (h1 : (a₄ : ℤ) - a₅ ≤ p.2)
    (h2 : (a₅ : ℤ) - a₄ ≤ p.2) (h3 : p.2 ≤ a₄ + a₅ + 2) (h4 : -(S : ℤ) ≤ p.2 - p.1)
    (h5 : p.2 - p.1 ≤ S + 2) (h6 : (S : ℤ) ≤ p.1 + p.2) :
    gridD S a₄ a₅ p ^ 2 = tP (nSq a₄ a₅) (mSq a₄ a₅) (p.2 / 2) / (4 * ((p.2 : ℝ) / 2) ^ 2 - 1) *
      (gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2)) := by
  obtain ⟨x1, x2, x3⟩ := gridD_factors_nonneg h1 h2 h3 h4 h5 h6
  rw [gridD, mul_pow, Real.sq_sqrt x1, Real.sq_sqrt (mul_nonneg x2 x3), pairLinkSq_tP]

/-- The columns of the two chains, in the variable `c = b₁₂`. -/
def ColA (S a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : Prop := (B, B + S - 2) ∈ gridSite S a₂ a₃ a₄ a₅
def ColX (S a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : Prop := (B, B + S - 6) ∈ gridSite S a₂ a₃ a₄ a₅

section
variable (hS : S = 3 ∨ S = 4) {B : ℤ}
include hS

/-- The `D`-link of the first rows at a column. -/
lemma first_q (h : ColA S a₂ a₃ a₄ a₅ B) : (2 * gridD S a₄ a₅ (B, B + S)) ^ 2 =
    8 * (S / 2 : ℝ) * (tE0 (S / 2) (B / 2) * tP (nSq a₄ a₅) (mSq a₄ a₅) (B / 2 + S / 2)) := by
  have hB := mem_gridSite.1 h
  dsimp only at hB
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
  rw [mul_pow, gridD_sq_of] <;> [skip; (dsimp only; omega); (dsimp only; omega); (dsimp only; omega);
    (dsimp only; omega); (dsimp only; omega); (dsimp only; omega)]
  dsimp only
  push_cast
  rw [show ((B : ℝ) + S) / 2 = B / 2 + S / 2 by ring]
  generalize tP _ _ _ = T
  unfold tE0 gridF gridG
  obtain ⟨y, hy, hy0⟩ : ∃ y : ℝ, (B : ℝ) = 1 + y ∧ 0 ≤ y := ⟨B - 1, by ring, by linarith⟩
  rw [hy]
  rcases hS with rfl | rfl <;> push_cast
  · rw [show 4 * ((1 + y) / 2 + 3 / 2) ^ 2 - 1 = (3 + y) * (5 + y) by ring,
      show 2 * ((1 + y) / 2) + 2 * (3 / 2) - 1 = 3 + y by ring]
    field_simp; ring
  · rw [show 4 * ((1 + y) / 2 + 4 / 2) ^ 2 - 1 = (4 + y) * (6 + y) by ring,
      show 2 * ((1 + y) / 2) + 2 * (4 / 2) - 1 = 4 + y by ring]
    field_simp; ring

/-- The links of the first rows below a column which is not the lowest of the triangle. -/
lemma first_links (h : ColA S a₂ a₃ a₄ a₅ (B + 2)) (h2 : 0 ≤ B) :
    (2 * gridD S a₄ a₅ (B, B + S)) ^ 2 =
      8 * (S / 2 : ℝ) * (tE0 (S / 2) (B / 2) * tP (nSq a₄ a₅) (mSq a₄ a₅) (B / 2 + S / 2)) ∧
    (2 * gridX S a₂ a₃ (B + 2, B + S)) ^ 2 =
      8 * (S / 2 : ℝ) * (tR0 (S / 2) (B / 2) * tP (nSq a₂ a₃) (mSq a₂ a₃) (B / 2 + 1)) := by
  have hB := mem_gridSite.1 h
  dsimp only at hB
  have hb : (0 : ℝ) ≤ B := by exact_mod_cast h2
  constructor
  · rw [mul_pow, gridD_sq_of] <;> [skip; (dsimp only; omega); (dsimp only; omega); (dsimp only; omega);
      (dsimp only; omega); (dsimp only; omega); (dsimp only; omega)]
    dsimp only
    push_cast
    rw [show ((B : ℝ) + S) / 2 = B / 2 + S / 2 by ring]
    generalize tP _ _ _ = T
    unfold tE0 gridF gridG
    obtain ⟨y, hy⟩ : ∃ y : ℝ, (B : ℝ) = y := ⟨B, rfl⟩
    rw [hy] at hb ⊢
    rcases hS with rfl | rfl <;> push_cast
    · rw [show 4 * (y / 2 + 3 / 2) ^ 2 - 1 = (2 + y) * (4 + y) by ring,
        show 2 * (y / 2) + 2 * (3 / 2) - 1 = 2 + y by ring]
      field_simp; ring
    · rw [show 4 * (y / 2 + 4 / 2) ^ 2 - 1 = (3 + y) * (5 + y) by ring,
        show 2 * (y / 2) + 2 * (4 / 2) - 1 = 3 + y by ring]
      field_simp; ring
  · rw [mul_pow, gridX_sq_of] <;> [skip; (dsimp only; omega); (dsimp only; omega); (dsimp only; omega);
      (dsimp only; omega); (dsimp only; omega); (dsimp only; omega)]
    dsimp only
    push_cast
    rw [show ((B : ℝ) + 2) / 2 = B / 2 + 1 by ring]
    generalize tP _ _ _ = T
    unfold tR0 gridF gridG
    obtain ⟨y, hy⟩ : ∃ y : ℝ, (B : ℝ) = y := ⟨B, rfl⟩
    rw [hy] at hb ⊢
    rw [show 4 * (y / 2 + 1) ^ 2 - 1 = (1 + y) * (3 + y) by ring, show 2 * (y / 2) + 3 = 3 + y by ring]
    rcases hS with rfl | rfl <;> push_cast <;> field_simp <;> ring

/-- The `D`-link of the second rows at a column of the second chain. -/
lemma second_q (h2 : 3 ≤ B) (h1 : (a₄ : ℤ) - a₅ ≤ B + S - 4) (h1' : (a₅ : ℤ) - a₄ ≤ B + S - 4)
    (h3 : B + S - 4 ≤ a₄ + a₅ + 2) :
    (2 * gridD S a₄ a₅ (B, B + S - 4)) ^ 2 =
      24 * (S / 2 - 1 : ℝ) * (tE1 (S / 2) (B / 2) * tP (nSq a₄ a₅) (mSq a₄ a₅) (B / 2 + (S / 2 - 2))) := by
  have hb : (3 : ℝ) ≤ B := by exact_mod_cast h2
  rw [mul_pow, gridD_sq_of] <;> [skip; (dsimp only; omega); (dsimp only; omega); (dsimp only; omega);
    (dsimp only; omega); (dsimp only; omega); (dsimp only; omega)]
  dsimp only
  push_cast
  rw [show ((B : ℝ) + S - 4) / 2 = B / 2 + (S / 2 - 2) by ring]
  generalize tP _ _ _ = T
  obtain ⟨y, hy, hy0⟩ : ∃ y : ℝ, (B : ℝ) = 3 + y ∧ 0 ≤ y := ⟨B - 3, by ring, by linarith⟩
  rw [hy]
  unfold gridF gridG
  rcases hS with rfl | rfl <;> push_cast
  · rw [tE1_three, show 4 * ((3 + y) / 2 + (3 / 2 - 2)) ^ 2 - 1 = (1 + y) * (3 + y) by ring]
    field_simp; ring
  · rw [show (4 : ℝ) / 2 = 2 by norm_num, tE1_two, show 4 * ((3 + y) / 2 + (2 - 2)) ^ 2 - 1 = (2 + y) * (4 + y) by ring,
      show 2 * ((3 + y) / 2) - 1 = 2 + y by ring]
    field_simp; ring

/-- The `X`-link of the second rows below a column of the second chain. -/
lemma second_p (h : ColX S a₂ a₃ a₄ a₅ (B + 2)) :
    (2 * gridX S a₂ a₃ (B + 2, B + S - 4)) ^ 2 =
      24 * (S / 2 - 1 : ℝ) * (tR1 (S / 2) (B / 2) * tP (nSq a₂ a₃) (mSq a₂ a₃) (B / 2 + 1)) := by
  have hB := mem_gridSite.1 h
  dsimp only at hB
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
  rw [mul_pow, gridX_sq_of] <;> [skip; (dsimp only; omega); (dsimp only; omega); (dsimp only; omega);
    (dsimp only; omega); (dsimp only; omega); (dsimp only; omega)]
  dsimp only
  push_cast
  rw [show ((B : ℝ) + 2) / 2 = B / 2 + 1 by ring]
  generalize tP _ _ _ = T
  unfold tR1 gridF gridG
  obtain ⟨y, hy⟩ : ∃ y : ℝ, (B : ℝ) = y := ⟨B, rfl⟩
  rw [hy] at hb ⊢
  rw [show 4 * (y / 2 + 1) ^ 2 - 1 = (1 + y) * (3 + y) by ring, show 2 * (y / 2) + 3 = 3 + y by ring,
    show 2 * (y / 2) + 1 = 1 + y by ring]
  rcases hS with rfl | rfl <;> push_cast <;> field_simp <;> ring

/-- The square of the coupling on the diagonal. -/
lemma coupling_diag (h : ColA S a₂ a₃ a₄ a₅ B) :
    (2 * gridX S a₂ a₃ (B + 2, B + 2 + S - 4)) ^ 2 + (2 * gridD S a₄ a₅ (B, B + S - 2)) ^ 2 =
      (S - 1 : ℝ) / (S / 2) * ((2 * gridD S a₄ a₅ (B, B + S)) ^ 2 + (2 * gridX S a₂ a₃ (B - 2 + 2, B - 2 + S)) ^ 2) +
        8 * (S / 2 : ℝ) * tLam (S / 2) (nSq a₂ a₃) (mSq a₂ a₃) (nSq a₄ a₅) (mSq a₄ a₅) (B / 2) := by
  obtain ⟨e1, e2, e3, e4⟩ := gridLinks_sq h
  have hB := mem_gridSite.1 h
  dsimp only at hB
  have hb : (1 : ℝ) ≤ B := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
  dsimp only at e1 e2 e3 e4
  rw [show B + (S : ℤ) - 2 + 2 = B + S by ring] at e4
  rw [show B + 2 + (S : ℤ) - 4 = B + S - 2 by ring, show B - 2 + 2 = B by ring, show B - 2 + (S : ℤ) = B + S - 2 by ring,
    mul_pow, mul_pow, mul_pow, mul_pow, e1, e2, e3, e4]
  simp only [pairLinkSq_tP]
  have hT2 : (B : ℝ) = 1 → tP (nSq a₂ a₃) (mSq a₂ a₃) ((B : ℝ) / 2) = 0 := by
    intro h1
    have h2 : B = 1 := by exact_mod_cast h1
    have h3 : (a₂ : ℤ) = a₃ + 1 ∨ (a₂ : ℤ) = a₃ - 1 := by omega
    have h4 : mSq a₂ a₃ = 1 / 4 := by
      unfold mSq
      rcases h3 with h3 | h3
      · have : (a₂ : ℝ) = a₃ + 1 := by exact_mod_cast h3
        rw [this]; ring
      · have : (a₂ : ℝ) = a₃ - 1 := by exact_mod_cast h3
        rw [this]; ring
    rw [h1, h4]; unfold tP; norm_num
  push_cast
  rw [show ((B : ℝ) + S - 2) / 2 + 1 = B / 2 + S / 2 by ring, show ((B : ℝ) + S - 2) / 2 = B / 2 + S / 2 - 1 by ring]
  unfold tLam gridF gridG
  generalize tP _ _ ((B : ℝ) / 2 + 1) = T1
  generalize tP _ _ ((B : ℝ) / 2 + S / 2) = T3
  generalize tP _ _ ((B : ℝ) / 2 + S / 2 - 1) = T4
  generalize tP _ _ ((B : ℝ) / 2) = T2 at hT2 ⊢
  have hB2 : (B : ℝ) = 1 ∨ (2 : ℝ) ≤ B := by
    rcases (show B = 1 ∨ 2 ≤ B by omega) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  rcases hB2 with h1 | h1
  · rw [hT2 h1, h1]
    rcases hS with rfl | rfl <;> push_cast <;> ring
  · obtain ⟨y, hy, hy0⟩ : ∃ y : ℝ, (B : ℝ) = 2 + y ∧ 0 ≤ y := ⟨B - 2, by ring, by linarith⟩
    rw [hy, show 4 * ((2 + y) / 2 + 1) ^ 2 - 1 = (3 + y) * (5 + y) by ring,
      show 4 * ((2 + y) / 2) ^ 2 - 1 = (1 + y) * (3 + y) by ring, show 2 * ((2 + y) / 2) + 1 = 3 + y by ring,
      show 2 * ((2 + y) / 2) + 3 = 5 + y by ring]
    rcases hS with rfl | rfl <;> push_cast
    · rw [show 4 * ((2 + y) / 2 + 3 / 2) ^ 2 - 1 = (4 + y) * (6 + y) by ring,
        show 4 * ((2 + y) / 2 + 3 / 2 - 1) ^ 2 - 1 = (2 + y) * (4 + y) by ring,
        show 2 * ((2 + y) / 2) + 2 * (3 / 2) - 1 = 4 + y by ring,
        show 2 * ((2 + y) / 2) + 2 * (3 / 2) - 3 = 2 + y by ring]
      field_simp; ring
    · rw [show 4 * ((2 + y) / 2 + 4 / 2) ^ 2 - 1 = (5 + y) * (7 + y) by ring,
        show 4 * ((2 + y) / 2 + 4 / 2 - 1) ^ 2 - 1 = (3 + y) * (5 + y) by ring,
        show 2 * ((2 + y) / 2) + 2 * (4 / 2) - 1 = 5 + y by ring,
        show 2 * ((2 + y) / 2) + 2 * (4 / 2) - 3 = 3 + y by ring]
      field_simp; ring

/-- The product of the two coupling links in a second row. -/
lemma coupling_cross : 2 * gridX S a₂ a₃ (B + 2, B + 2 + S - 4) * (2 * gridD S a₄ a₅ (B + 2, B + 2 + S - 2)) =
    (S - 1 : ℝ) / (S / 2) * (2 * gridD S a₄ a₅ (B, B + S) * (2 * gridX S a₂ a₃ (B + 2, B + S))) := by
  have := gridX_mul_gridD_plaquette S a₂ a₃ a₄ a₅ (t := (B, B + S - 2)) (by dsimp only; omega) (by dsimp only; omega)
  dsimp only at this
  rw [show B + (S : ℤ) - 2 + 2 = B + S by ring] at this
  rw [show B + 2 + (S : ℤ) - 4 = B + S - 2 by ring, show B + 2 + (S : ℤ) - 2 = B + S by ring]
  generalize gridX S a₂ a₃ (B + 2, B + S - 2) = z1 at *
  generalize gridX S a₂ a₃ (B + 2, B + S) = z2 at *
  generalize gridD S a₄ a₅ (B + 2, B + S) = z3 at *
  generalize gridD S a₄ a₅ (B, B + S) = z4 at *
  unfold gridF at this
  push_cast at this
  rcases hS with rfl | rfl <;> push_cast at this ⊢
  · linear_combination 4 / 3 * this
  · linear_combination this

end

end VolumeGap
