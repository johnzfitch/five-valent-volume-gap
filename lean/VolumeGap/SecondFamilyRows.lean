/-
"The Volume Gap at Five-Valent Vertices", Theorem 7.4, second family `(1; j, j, j, j)`: the sites of the grid,
its rows on the walls and the test vector on the middle diagonal. `K = 2j`, `n = K + 1`.
-/
import VolumeGap.LargestSpin

namespace VolumeGap

open Matrix Finset Module.End

/-- The sites of the grid at `(1; j, j, j, j)`: the middle diagonal and the two walls. -/
lemma sum_gridSite_one (K : ℕ) (f : ℤ × ℤ → ℝ) :
    ∑ p ∈ gridSite 2 K K K K, f p = ∑ i ∈ range K, f (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) +
      ∑ i ∈ range K, f (2 * (i : ℤ) + 2, 2 * (i : ℤ)) + ∑ i ∈ range K, f (2 * (i : ℤ), 2 * (i : ℤ) + 2) := by
  have h : gridSite 2 K K K K = ((range K).image (fun i : ℕ => ((2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) : ℤ × ℤ)) ∪
      (range K).image (fun i : ℕ => ((2 * (i : ℤ) + 2, 2 * (i : ℤ)) : ℤ × ℤ))) ∪
      (range K).image (fun i : ℕ => ((2 * (i : ℤ), 2 * (i : ℤ) + 2) : ℤ × ℤ)) := by
    ext ⟨b, c⟩
    simp only [mem_gridSite, mem_union, mem_image, mem_range, Prod.mk.injEq]
    push_cast
    constructor
    · intro h
      rcases lt_trichotomy b c with hbc | hbc | hbc
      · exact Or.inr ⟨(b / 2).toNat, by omega, by omega, by omega⟩
      · exact Or.inl (Or.inl ⟨(b / 2 - 1).toNat, by omega, by omega, by omega⟩)
      · exact Or.inl (Or.inr ⟨(c / 2).toNat, by omega, by omega, by omega⟩)
    · rintro ((⟨i, hi, h1, h2⟩ | ⟨i, hi, h1, h2⟩) | ⟨i, hi, h1, h2⟩) <;> omega
  rw [h, sum_union, sum_union, sum_image, sum_image, sum_image]
  · intro i _ j _ hij; simp only [Prod.mk.injEq] at hij; omega
  · intro i _ j _ hij; simp only [Prod.mk.injEq] at hij; omega
  · intro i _ j _ hij; simp only [Prod.mk.injEq] at hij; omega
  · rw [disjoint_left]
    rintro ⟨b, c⟩
    simp only [mem_image, mem_range, Prod.mk.injEq]
    rintro ⟨i, -, h1, h2⟩ ⟨j, -, h3, h4⟩
    omega
  · rw [disjoint_left]
    rintro ⟨b, c⟩
    simp only [mem_image, mem_range, Prod.mk.injEq, mem_union]
    rintro (⟨i, -, h1, h2⟩ | ⟨i, -, h1, h2⟩) ⟨j, -, h3, h4⟩ <;> omega

variable {K : ℕ} {v : ℤ × ℤ → ℝ}

/-- The row at the wall site `(i + 1, i)`. -/
lemma gridOp_wall (h1 : ∀ b c, b - c = 4 → v (b, c) = 0) (i : ℤ) :
    gridOp 2 2 2 K K K K v (2 * i + 2, 2 * i) = 2 * (gridX 2 K K (2 * i + 2, 2 * i) * v (2 * i, 2 * i) +
      gridD 2 K K (2 * i + 2, 2 * i + 2) * v (2 * i + 2, 2 * i + 2)) := by
  rw [gridOp_apply]
  dsimp only
  rw [h1 (2 * i + 2 + 2) (2 * i) (by ring), h1 (2 * i + 2) (2 * i - 2) (by ring), add_sub_cancel_right,
    abs_two]
  ring

/-- The row at the wall site `(i, i + 1)`. -/
lemma gridOp_wall' (h1 : ∀ b c, c - b = 4 → v (b, c) = 0) (i : ℤ) :
    gridOp 2 2 2 K K K K v (2 * i, 2 * i + 2) = 2 * (gridX 2 K K (2 * i + 2, 2 * i) * v (2 * i, 2 * i) +
      gridD 2 K K (2 * i + 2, 2 * i + 2) * v (2 * i + 2, 2 * i + 2)) := by
  rw [gridOp_apply]
  dsimp only
  rw [h1 (2 * i) (2 * i + 2 + 2) (by ring), h1 (2 * i - 2) (2 * i + 2) (by ring), add_sub_cancel_right,
    abs_two]
  simp only [gridD_eq_gridX_swap, Prod.swap_prod_mk]
  ring

/-- `z_l² = (2l + 1)/(l (l + 1))`. -/
noncomputable def oneWeight (l : ℕ) : ℝ := √((2 * (l : ℝ) + 1) / (l * (l + 1)))

lemma one_pairLink (l : ℝ) : pairLinkSq K K l = (((K : ℝ) + 1) ^ 2 - l ^ 2) * l ^ 2 / (4 * l ^ 2 - 1) := by
  unfold pairLinkSq; ring

/-- The two weighted links of the wall site `(i + 2, i + 1)` are equal. -/
lemma one_row {i : ℕ} (hi : i + 2 ≤ K) :
    gridX 2 K K (2 * ((i + 1 : ℕ) : ℤ) + 2, 2 * ((i + 1 : ℕ) : ℤ)) * oneWeight (i + 1) =
        √(4 * (((K : ℝ) + 1) ^ 2 - ((i : ℝ) + 2) ^ 2) * (i + 2)) ∧
      gridD 2 K K (2 * ((i + 1 : ℕ) : ℤ) + 2, 2 * ((i + 1 : ℕ) : ℤ) + 2) * oneWeight (i + 1 + 1) =
        √(4 * (((K : ℝ) + 1) ^ 2 - ((i : ℝ) + 2) ^ 2) * (i + 2)) := by
  have hK : (i : ℝ) + 2 ≤ K := by exact_mod_cast hi
  have h0 : (0 : ℝ) ≤ i := i.cast_nonneg
  have hn : 0 ≤ ((K : ℝ) + 1) ^ 2 - ((i : ℝ) + 2) ^ 2 := by nlinarith
  have h4 : (4 * ((i : ℝ) + 2) ^ 2 - 1) = (2 * i + 3) * (2 * i + 5) := by ring
  have hp : 0 ≤ pairLinkSq K K ((i : ℝ) + 2) := by rw [one_pairLink, h4]; positivity
  constructor
  · unfold gridX oneWeight
    dsimp only
    push_cast
    rw [show ((2 : ℝ) * (i + 1) + 2) / 2 = i + 2 by ring, mul_assoc,
      show gridF (2 / 2) ((2 * ((i : ℝ) + 1) + 2 - 2 * (i + 1)) / 2 - 1 / 2) *
        gridG (2 / 2) ((2 * ((i : ℝ) + 1) + 2 + 2 * (i + 1)) / 2) = 4 * (2 * i + 5) * (i + 1) by
          unfold gridF gridG; ring,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hp, one_pairLink, h4]
    congr 1
    field_simp
    ring
  · unfold gridD oneWeight
    dsimp only
    push_cast
    rw [show ((2 : ℝ) * (i + 1) + 2) / 2 = i + 2 by ring, mul_assoc,
      show gridF (2 / 2) ((2 * ((i : ℝ) + 1) + 2 - (2 * (i + 1) + 2)) / 2 + 1 / 2) *
        gridG (2 / 2) ((2 * ((i : ℝ) + 1) + 2 + (2 * (i + 1) + 2)) / 2) = 4 * (i + 3) * (2 * i + 3) by
          unfold gridF gridG; ring,
      ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hp, one_pairLink, h4]
    congr 1
    field_simp
    ring

/-- A vector in the kernel of the grid matrix vanishes on the middle diagonal. -/
lemma one_ker_diag (hv : ∀ p, p ∉ gridSite 2 K K K K → v p = 0)
    (h : ∀ p ∈ gridSite 2 K K K K, gridOp 2 2 2 K K K K v p = 0) (i : ℕ) :
    v (2 * (i : ℤ), 2 * (i : ℤ)) = 0 := by
  induction i with
  | zero => exact hv _ (by simp [mem_gridSite])
  | succ i ih =>
    by_cases hi : i < K
    · have h1 : ((2 * (i : ℤ) + 2, 2 * (i : ℤ)) : ℤ × ℤ) ∈ gridSite 2 K K K K := by
        rw [mem_gridSite]; push_cast; omega
      have h2 : ((2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) : ℤ × ℤ) ∈ gridSite 2 K K K K := by
        rw [mem_gridSite]; push_cast; omega
      have h3 := h _ h1
      rw [gridOp_wall (fun b c hbc => hv _ (by rw [mem_gridSite]; push_cast; omega)), ih, mul_zero,
        zero_add] at h3
      have h4 : 0 < gridD 2 K K (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) :=
        gridD_pos_of_mem h2 (by simpa using h1)
      have h5 : v (2 * (i : ℤ) + 2, 2 * (i : ℤ) + 2) = 0 := by
        rcases mul_eq_zero.1 h3 with h6 | h6
        · norm_num at h6
        · exact (mul_eq_zero.1 h6).resolve_left h4.ne'
      push_cast
      rw [mul_add, mul_one]
      exact h5
    · exact hv _ (by rw [mem_gridSite]; push_cast; omega)

end VolumeGap
