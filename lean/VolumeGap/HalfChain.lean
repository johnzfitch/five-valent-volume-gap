/-
"The Volume Gap at Five-Valent Vertices": the grid of Proposition 4.4 for `j₁ = 1/2` is a chain.

For `S = 2 j₁ = 1` the strip `|b - c| ≤ 1/2` is one zigzag path. Its sites are numbered by the
larger of the two doubled labels, `l = max (2b, 2c)`, which runs over `m, …, n - 1` with
`m = max (|a₂ - a₃|, |a₄ - a₅|)` and `n = min (a₂ + a₃, a₄ + a₅) + 2`. The link that arrives at the
label `l` belongs to the pair whose labels have the parity of `l`, and its square is
`(weight)² (n_P² - l²)(l² - m_P²) / 16` with the doubled `n_P`, `m_P` (Section 6.4 of the paper).

`halfGrid_eq_jacobi` is the statement for all spins; Proposition 5.2 is a special case.
-/
import VolumeGap.EvenChain
import VolumeGap.Grid

namespace VolumeGap

open Matrix Finset Module.End

/-- `|a - b|` for the doubled spins of a pair, as a natural number: the doubled `m_P`. -/
def pairLow (a b : ℕ) : ℕ := (a - b) + (b - a)

/-- `a + b + 2` for the doubled spins of a pair: the doubled `n_P`. -/
def pairHigh (a b : ℕ) : ℕ := a + b + 2

/-- The lowest label of the chain at `j₁ = 1/2`: the doubled `max (m₁, m₂)`. -/
def halfLow (a₂ a₃ a₄ a₅ : ℕ) : ℕ := max (pairLow a₂ a₃) (pairLow a₄ a₅)

/-- One more than the highest label of the chain at `j₁ = 1/2`: the doubled `min (n₁, n₂)`. -/
def halfHigh (a₂ a₃ a₄ a₅ : ℕ) : ℕ := min (pairHigh a₂ a₃) (pairHigh a₄ a₅)

/-- The link of a pair at the label `l`, with weight one: `√((n_P² - l²)(l² - m_P²)) / 4`. -/
noncomputable def halfPairLink (a b l : ℕ) : ℝ :=
  √((((a : ℝ) + b + 2) ^ 2 - (l : ℝ) ^ 2) * ((l : ℝ) ^ 2 - ((a : ℝ) - b) ^ 2)) / 4

/-- The link of the chain at the label `l`: it belongs to the first pair if `l` has the parity of
`a₂ + a₃`, and to the second pair otherwise. -/
noncomputable def halfLink (α β : ℝ) (a₂ a₃ a₄ a₅ l : ℕ) : ℝ :=
  if (l + a₂ + a₃) % 2 = 0 then |α| * halfPairLink a₂ a₃ l else |β| * halfPairLink a₄ a₅ l

/-- The site of the grid with the larger label `l`. -/
def halfSite (a₂ a₃ l : ℕ) : ℤ × ℤ :=
  if (l + a₂ + a₃) % 2 = 0 then ((l : ℤ), (l : ℤ) - 1) else ((l : ℤ) - 1, (l : ℤ))

variable {a₂ a₃ a₄ a₅ : ℕ}

lemma halfSite_mem (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0) {l : ℕ}
    (h1 : halfLow a₂ a₃ a₄ a₅ ≤ l) (h2 : l < halfHigh a₂ a₃ a₄ a₅) :
    halfSite a₂ a₃ l ∈ gridSite 1 a₂ a₃ a₄ a₅ := by
  simp only [halfLow, halfHigh, pairLow, pairHigh] at h1 h2
  rw [mem_gridSite, halfSite]
  split_ifs with h <;> dsimp only <;> omega

/-- Every site of the grid at `j₁ = 1/2` has a label in the range. -/
lemma exists_halfSite {p : ℤ × ℤ} (hp : p ∈ gridSite 1 a₂ a₃ a₄ a₅) :
    ∃ l, halfLow a₂ a₃ a₄ a₅ ≤ l ∧ l < halfHigh a₂ a₃ a₄ a₅ ∧ halfSite a₂ a₃ l = p := by
  obtain ⟨⟨h1, h2, h3, h4⟩, ⟨h5, h6, h7, h8⟩, h9, h10, h11, h12⟩ := mem_gridSite.1 hp
  obtain ⟨x, y⟩ := p
  dsimp only at *
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega)
  obtain ⟨y, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
  have hlow : ∀ l, x ≤ l → y ≤ l → halfLow a₂ a₃ a₄ a₅ ≤ l := fun l hx hy =>
    max_le (by unfold pairLow; omega) (by unfold pairLow; omega)
  have hhigh : ∀ l, l ≤ x + 1 → l ≤ y + 1 → l < halfHigh a₂ a₃ a₄ a₅ := fun l hx hy =>
    lt_min (by unfold pairHigh; omega) (by unfold pairHigh; omega)
  rcases (show x = y + 1 ∨ y = x + 1 by omega) with h | h
  · refine ⟨x, hlow x le_rfl (by omega), hhigh x (by omega) (by omega), ?_⟩
    rw [halfSite, ite_eq_left (by omega), h]
    simp
  · refine ⟨y, hlow y (by omega) le_rfl, hhigh y (by omega) (by omega), ?_⟩
    rw [halfSite, ite_eq_right (by omega), h]
    simp

lemma halfSite_injective (a₂ a₃ : ℕ) : Function.Injective (halfSite a₂ a₃) := fun k l h => by
  simp only [halfSite] at h
  split_ifs at h <;> rw [Prod.mk.injEq] at h <;> omega

/-- The numbering of the sites of the grid at `j₁ = 1/2` by `0, …, n - m - 1`. -/
noncomputable def halfEquiv (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0) :
    Fin (halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅) ≃ gridSite 1 a₂ a₃ a₄ a₅ :=
  Equiv.ofBijective
    (fun i => ⟨halfSite a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + i),
      halfSite_mem hpar (Nat.le_add_right _ _) (Nat.add_lt_of_lt_sub' i.2)⟩) <| by
    constructor
    · intro i j hij
      exact Fin.ext (Nat.add_left_cancel (halfSite_injective a₂ a₃ (congrArg Subtype.val hij)))
    · rintro ⟨p, hp⟩
      obtain ⟨l, h1, h2, h3⟩ := exists_halfSite hp
      refine ⟨⟨l - halfLow a₂ a₃ a₄ a₅, Nat.sub_lt_sub_right h1 h2⟩, Subtype.ext ?_⟩
      dsimp only
      rw [Nat.add_sub_cancel' h1, h3]

lemma halfEquiv_apply (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0)
    (i : Fin (halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅)) :
    (halfEquiv hpar i : ℤ × ℤ) = halfSite a₂ a₃ (halfLow a₂ a₃ a₄ a₅ + i) := rfl

/-- The `X`-link of the grid at `j₁ = 1/2` between `(l - 2, l - 1)` and `(l, l - 1)`. -/
lemma gridX_half (a b : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    gridX 1 a b ((l : ℤ), (l : ℤ) - 1) = halfPairLink a b l := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have h0 : (l : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hG : 0 ≤ gridF (((1 : ℕ) : ℝ) / 2) ((((l : ℤ) : ℝ) - ((l : ℤ) - 1 : ℤ)) / 2 - 1 / 2) *
      gridG (((1 : ℕ) : ℝ) / 2) ((((l : ℤ) : ℝ) + ((l : ℤ) - 1 : ℤ)) / 2) := by
    unfold gridF gridG
    push_cast
    nlinarith
  unfold gridX halfPairLink
  rw [← Real.sqrt_mul' _ hG, show (4 : ℝ) = √(4 ^ 2) by rw [Real.sqrt_sq (by norm_num)],
    ← Real.sqrt_div' _ (by positivity)]
  congr 1
  unfold pairLinkSq gridF gridG
  push_cast
  rw [show 4 * ((l : ℝ) / 2) ^ 2 - 1 = (l : ℝ) ^ 2 - 1 by ring]
  field_simp
  ring

/-- The `D`-link of the grid at `j₁ = 1/2` between `(l - 1, l - 2)` and `(l - 1, l)`. -/
lemma gridD_half (a b : ℕ) {l : ℕ} (hl : 2 ≤ l) :
    gridD 1 a b ((l : ℤ) - 1, (l : ℤ)) = halfPairLink a b l := by
  rw [gridD_eq_gridX_swap]
  exact gridX_half a b hl

/-- **The grid at `j₁ = 1/2` is a chain**, for all spins with an integral sum: numbered by the
larger label, the matrix of Proposition 4.4 is the zero-diagonal Jacobi matrix with the links
`halfLink α β a₂ a₃ a₄ a₅ l`, `m < l < n`. -/
theorem halfGrid_eq_jacobi (α β : ℝ) (hpar : (1 + a₂ + a₃ + a₄ + a₅) % 2 = 0) :
    (gridMatrix α β 1 a₂ a₃ a₄ a₅).submatrix (halfEquiv hpar) (halfEquiv hpar) =
      jacobi (halfHigh a₂ a₃ a₄ a₅ - halfLow a₂ a₃ a₄ a₅)
        fun k => halfLink α β a₂ a₃ a₄ a₅ (halfLow a₂ a₃ a₄ a₅ + k) := by
  have hm : 1 ≤ halfLow a₂ a₃ a₄ a₅ := by simp only [halfLow, pairLow]; omega
  ext i j
  rw [submatrix_apply, gridMatrix, halfEquiv_apply, halfEquiv_apply, gridEntry]
  generalize halfLow a₂ a₃ a₄ a₅ = m at hm i j ⊢
  simp only [jacobi, halfLink]
  -- the link that arrives at the label `m + k`, `k ≥ 1`
  have key : ∀ k : ℕ, 1 ≤ k → ∀ p q : ℤ × ℤ, p = halfSite a₂ a₃ (m + k) →
      q = halfSite a₂ a₃ (m + k - 1) →
      linkKernel (fun p => |α| * gridX 1 a₂ a₃ p) (fun p => |β| * gridD 1 a₄ a₅ p) q p =
        if (m + k + a₂ + a₃) % 2 = 0 then |α| * halfPairLink a₂ a₃ (m + k)
        else |β| * halfPairLink a₄ a₅ (m + k) := by
    rintro k hk p q rfl rfl
    unfold halfSite
    by_cases h : (m + k + a₂ + a₃) % 2 = 0
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega), ← gridX_half a₂ a₃ (by omega)]
      unfold linkKernel
      dsimp only
      rw [ite_eq_left (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_left (by omega), ← gridD_half a₄ a₅ (by omega)]
      unfold linkKernel
      dsimp only
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega)]
  by_cases h1 : (j : ℕ) = i + 1
  · rw [ite_eq_left h1]
    exact key j (by omega) _ _ rfl (by rw [h1]; rfl)
  · by_cases h2 : (i : ℕ) = j + 1
    · rw [ite_eq_right h1, ite_eq_left h2, linkKernel_symm]
      exact key i (by omega) _ _ rfl (by rw [h2]; rfl)
    · rw [ite_eq_right h1, ite_eq_right h2]
      by_cases h3 : (i : ℕ) = j
      · unfold linkKernel
        rw [h3]
        split_ifs <;> first | rfl | omega
      · unfold linkKernel halfSite
        split_ifs <;> first | rfl | (dsimp only at *; omega)

end VolumeGap
