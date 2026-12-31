/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`): the two zigzags of `T` at `j₁ = 3/2`, the
table of the squared links, and Proposition E.3 (the coupling identity). The final statements are in `AppE.lean`.
-/
import VolumeGap.RemainingZigzag
import VolumeGap.AppEBlock

namespace VolumeGap

open Matrix Finset

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- `D₀`: the block of `T` from the columns `C_b = (b, b + 1/2)` to the rows `R_b = (b, b + 3/2)` of zigzag `0`. The
diagonals `d = b - c` are doubled: `-1` and `-3`. -/
noncomputable abbrev zigD₀ (a₂ a₃ a₄ a₅ : ℕ) := zBlock 3 a₂ a₃ a₄ a₅ (-1) (-3)

/-- `D₁`: the block of `T` from the columns `C'_b = (b, b - 3/2)` to the rows `R'_b = (b, b - 1/2)` of zigzag `1`. -/
noncomputable abbrev zigD₁ (a₂ a₃ a₄ a₅ : ℕ) := zBlock 3 a₂ a₃ a₄ a₅ 3 1

/-- `N`: the coupling, from the columns of zigzag `0` to the rows of zigzag `1`. -/
noncomputable abbrev zigN (a₂ a₃ a₄ a₅ : ℕ) := zBlock 3 a₂ a₃ a₄ a₅ (-1) 1

/-- `P(L) = (n² - L²)(L² - m²)` of the pair with the doubled spins `a`, `b`: `n = (a + b)/2 + 1`, `m = |a - b|/2`. -/
noncomputable def pairP (a b : ℕ) (L : ℝ) : ℝ :=
  ((((a : ℝ) + b) / 2 + 1) ^ 2 - L ^ 2) * (L ^ 2 - (((a : ℝ) - b) / 2) ^ 2)

lemma pairLinkSq_eq_pairP (a b : ℕ) (L : ℝ) : pairLinkSq a b L = pairP a b L / (4 * L ^ 2 - 1) := rfl

/-! The six links of the table of Appendix E, as entries of `T`. The argument `B` is the doubled label `2b`. -/

/-- `q_b`, between `C_b` and `R_b`. -/
noncomputable def lkQ₀ (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : ℝ := tEntry 3 a₂ a₃ a₄ a₅ (B, B + 3) (B, B + 1)
/-- `p_b`, between `R_b` and `C_{b+1}`. -/
noncomputable def lkP₀ (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : ℝ := tEntry 3 a₂ a₃ a₄ a₅ (B, B + 3) (B + 2, B + 3)
/-- `q'_b`, between `C'_b` and `R'_b`. -/
noncomputable def lkQ₁ (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : ℝ := tEntry 3 a₂ a₃ a₄ a₅ (B, B - 1) (B, B - 3)
/-- `p'_b`, between `R'_b` and `C'_{b+1}`. -/
noncomputable def lkP₁ (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : ℝ := tEntry 3 a₂ a₃ a₄ a₅ (B, B - 1) (B + 2, B - 1)
/-- `n⁺_b`, between `R'_b` and `C_b`. -/
noncomputable def lkNp (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : ℝ := tEntry 3 a₂ a₃ a₄ a₅ (B, B - 1) (B, B + 1)
/-- `n⁻_b`, between `R'_b` and `C_{b-1}`. -/
noncomputable def lkNm (a₂ a₃ a₄ a₅ : ℕ) (B : ℤ) : ℝ := tEntry 3 a₂ a₃ a₄ a₅ (B, B - 1) (B - 2, B - 1)

/-- `Λ¹_c` of Proposition E.3; `a₂`, `a₃` are the doubled spins of pair 1. -/
noncomputable def lam1 (a₂ a₃ : ℕ) (c : ℝ) : ℝ :=
  pairP a₂ a₃ (c + 1) * (c * (c + 2)) / ((2 * c + 1) * (2 * c + 3)) - pairP a₂ a₃ c * (2 * c + 3) / (4 * (2 * c + 1))

/-- `Λ²_c` of Proposition E.3; `a₄`, `a₅` are the doubled spins of pair 2. -/
noncomputable def lam2 (a₄ a₅ : ℕ) (c : ℝ) : ℝ :=
  pairP a₄ a₅ (c + 1 / 2) * ((2 * c + 3) * (2 * c - 1)) / (16 * c * (c + 1)) - pairP a₄ a₅ (c + 3 / 2) * c / (4 * (c + 1))

lemma sq_sqrt_mul {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) : (√h * √k / 4) ^ 2 = h * k / 16 := by
  rw [div_pow, mul_pow, Real.sq_sqrt hh, Real.sq_sqrt hk]; norm_num

/-- The square of an `X`-link of `T` with at least one end in the grid. -/
lemma tX_sq {p : ℤ × ℤ} (h : p ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (p.1 - 2, p.2) ∈ gridSite 3 a₂ a₃ a₄ a₅) :
    (gridX 3 a₂ a₃ p / 4) ^ 2 = pairLinkSq a₂ a₃ (p.1 / 2) *
      (gridF (3 / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (3 / 2) ((p.1 + p.2) / 2)) / 16 := by
  rw [mem_gridSite, mem_gridSite] at h
  obtain ⟨h1, h2, h3⟩ := gridX_factors_nonneg (S := 3) (a₂ := a₂) (a₃ := a₃) (p := p) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact sq_sqrt_mul h1 (mul_nonneg h2 h3)

/-- The square of a `D`-link of `T` with at least one end in the grid. -/
lemma tD_sq {p : ℤ × ℤ} (h : p ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (p.1, p.2 - 2) ∈ gridSite 3 a₂ a₃ a₄ a₅) :
    (gridD 3 a₄ a₅ p / 4) ^ 2 = pairLinkSq a₄ a₅ (p.2 / 2) *
      (gridF (3 / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (3 / 2) ((p.1 + p.2) / 2)) / 16 := by
  rw [mem_gridSite, mem_gridSite] at h
  obtain ⟨h1, h2, h3⟩ := gridD_factors_nonneg (S := 3) (a₄ := a₄) (a₅ := a₅) (p := p) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact sq_sqrt_mul h1 (mul_nonneg h2 h3)

/-- At the label `1/2` the pair has `m = 1/2`, so `P(1/2) = 0`. -/
lemma pairP_half {a b : ℕ} (h : (a : ℤ) - b = 1 ∨ (b : ℤ) - a = 1) {L : ℝ} (hL : L = 1 / 2) : pairP a b L = 0 := by
  have h' : ((a : ℝ) - b) ^ 2 = 1 := by
    rcases h with h | h
    · have : (a : ℝ) - b = 1 := by exact_mod_cast h
      rw [this]; norm_num
    · have : (b : ℝ) - a = 1 := by exact_mod_cast h
      rw [show (a : ℝ) - b = -(b - a) by ring, this]; norm_num
  have : L ^ 2 - (((a : ℝ) - b) / 2) ^ 2 = 0 := by rw [div_pow, h', hL]; norm_num
  rw [pairP, this, mul_zero]

variable {B : ℤ}

lemma lkQ₀_eq : lkQ₀ a₂ a₃ a₄ a₅ B = gridD 3 a₄ a₅ (B, B + 3) / 4 := by
  unfold lkQ₀ tEntry linkKernel; dsimp only; split_ifs <;> first | rfl | omega
lemma lkP₀_eq : lkP₀ a₂ a₃ a₄ a₅ B = gridX 3 a₂ a₃ (B + 2, B + 3) / 4 := by
  unfold lkP₀ tEntry linkKernel; dsimp only; split_ifs <;> first | rfl | omega
lemma lkQ₁_eq : lkQ₁ a₂ a₃ a₄ a₅ B = gridD 3 a₄ a₅ (B, B - 1) / 4 := by
  unfold lkQ₁ tEntry linkKernel; dsimp only; split_ifs <;> first | rfl | omega
lemma lkP₁_eq : lkP₁ a₂ a₃ a₄ a₅ B = gridX 3 a₂ a₃ (B + 2, B - 1) / 4 := by
  unfold lkP₁ tEntry linkKernel; dsimp only; split_ifs <;> first | rfl | omega
lemma lkNp_eq : lkNp a₂ a₃ a₄ a₅ B = gridD 3 a₄ a₅ (B, B + 1) / 4 := by
  unfold lkNp tEntry linkKernel; dsimp only; split_ifs <;> first | rfl | omega
lemma lkNm_eq : lkNm a₂ a₃ a₄ a₅ B = gridX 3 a₂ a₃ (B, B - 1) / 4 := by
  unfold lkNm tEntry linkKernel; dsimp only; split_ifs <;> first | rfl | omega

theorem lkQ₀_sq (h : (B, B + 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B, B + 3) ∈ gridSite 3 a₂ a₃ a₄ a₅) {b : ℝ}
    (hb : b = B / 2) : lkQ₀ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₄ a₅ (b + 3 / 2) * (b / (b + 1)) := by
  have hB : 0 ≤ B := by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  rw [lkQ₀_eq, tD_sq (a₂ := a₂) (a₃ := a₃) (h.symm.imp id fun h => by convert h using 2; ring)]
  have hBb : (B : ℝ) = 2 * b := by rw [hb]; ring
  push_cast
  rw [hBb]
  rw [show (2 * b + 3) / 2 = b + 3 / 2 by ring, pairLinkSq_eq_pairP, gridF, gridG]
  generalize pairP a₄ a₅ (b + 3 / 2) = P
  have e1 : 4 * (b + 3 / 2) ^ 2 - 1 = 4 * (b + 1) * (b + 2) := by ring
  rw [e1]
  field_simp
  ring

theorem lkP₀_sq (h : (B, B + 3) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B + 2, B + 3) ∈ gridSite 3 a₂ a₃ a₄ a₅) {b : ℝ}
    (hb : b = B / 2) :
    lkP₀ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₂ a₃ (b + 1) * ((2 * b + 5) / (2 * b + 3)) := by
  rw [lkP₀_eq, tX_sq (a₄ := a₄) (a₅ := a₅) (h.symm.imp id fun h => by convert h using 2; ring)]
  have hB : -1 ≤ B := by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega
  push_cast
  rw [show ((B : ℝ) + 2) / 2 = b + 1 by rw [hb]; ring, pairLinkSq_eq_pairP]
  rcases hB.eq_or_lt with h1 | h1
  · have : pairP a₂ a₃ (b + 1) = 0 := pairP_half (by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega)
      (by rw [hb, ← h1]; norm_num)
    rw [this]; ring
  have hB' : (0 : ℝ) ≤ B := by exact_mod_cast (show 0 ≤ B by omega)
  have hb0 : 0 ≤ b := by rw [hb]; linarith
  have hBb : (B : ℝ) = 2 * b := by rw [hb]; ring
  rw [hBb]
  rw [gridF, gridG]
  generalize pairP a₂ a₃ (b + 1) = P
  have e1 : 4 * (b + 1) ^ 2 - 1 = (2 * b + 1) * (2 * b + 3) := by ring
  rw [e1]
  field_simp
  ring

theorem lkQ₁_sq (h : (B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B, B - 3) ∈ gridSite 3 a₂ a₃ a₄ a₅) {b : ℝ}
    (hb : b = B / 2) : lkQ₁ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₄ a₅ (b - 1 / 2) * ((b + 1) / b) := by
  rw [lkQ₁_eq, tD_sq (a₂ := a₂) (a₃ := a₃) (h.imp id fun h => by convert h using 2; ring)]
  have hB : 2 ≤ B := by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega
  push_cast
  rw [show ((B : ℝ) - 1) / 2 = b - 1 / 2 by rw [hb]; ring, pairLinkSq_eq_pairP]
  rcases hB.eq_or_lt with h1 | h1
  · have : pairP a₄ a₅ (b - 1 / 2) = 0 := pairP_half (by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega)
      (by rw [hb, ← h1]; norm_num)
    rw [this]; ring
  have hB' : (3 : ℝ) ≤ B := by exact_mod_cast (show 3 ≤ B by omega)
  have hb0 : 0 < b - 1 := by rw [hb]; linarith
  have hb1 : 0 < b := by linarith
  have hBb : (B : ℝ) = 2 * b := by rw [hb]; ring
  rw [hBb]
  rw [gridF, gridG]
  generalize pairP a₄ a₅ (b - 1 / 2) = P
  have e1 : 4 * (b - 1 / 2) ^ 2 - 1 = 4 * b * (b - 1) := by ring
  rw [e1]
  field_simp
  ring

theorem lkP₁_sq (h : (B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B + 2, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅) {b : ℝ}
    (hb : b = B / 2) :
    lkP₁ a₂ a₃ a₄ a₅ B ^ 2 = 3 / 16 * pairP a₂ a₃ (b + 1) * ((2 * b - 1) / (2 * b + 1)) := by
  rw [lkP₁_eq, tX_sq (a₄ := a₄) (a₅ := a₅) (h.symm.imp id fun h => by convert h using 2; ring)]
  have hB : 1 ≤ B := by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega
  push_cast
  rw [show ((B : ℝ) + 2) / 2 = b + 1 by rw [hb]; ring, pairLinkSq_eq_pairP]
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 < b := by rw [hb]; linarith
  have hBb : (B : ℝ) = 2 * b := by rw [hb]; ring
  rw [hBb]
  rw [gridF, gridG]
  generalize pairP a₂ a₃ (b + 1) = P
  have e1 : 4 * (b + 1) ^ 2 - 1 = (2 * b + 1) * (2 * b + 3) := by ring
  rw [e1]
  field_simp
  ring

theorem lkNp_sq (h : (B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B, B + 1) ∈ gridSite 3 a₂ a₃ a₄ a₅) {b : ℝ}
    (hb : b = B / 2) :
    lkNp a₂ a₃ a₄ a₅ B ^ 2 = pairP a₄ a₅ (b + 1 / 2) * ((2 * b + 3) * (2 * b - 1)) / (16 * b * (b + 1)) := by
  rw [lkNp_eq, tD_sq (a₂ := a₂) (a₃ := a₃) (h.symm.imp id fun h => by convert h using 2; ring)]
  have hB : 1 ≤ B := by rw [mem_gridSite, mem_gridSite] at h; dsimp only at h; omega
  push_cast
  rw [show ((B : ℝ) + 1) / 2 = b + 1 / 2 by rw [hb]; ring, pairLinkSq_eq_pairP]
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hb0 : 0 < b := by rw [hb]; linarith
  have hBb : (B : ℝ) = 2 * b := by rw [hb]; ring
  rw [hBb]
  rw [gridF, gridG]
  generalize pairP a₄ a₅ (b + 1 / 2) = P
  have e1 : 4 * (b + 1 / 2) ^ 2 - 1 = 4 * b * (b + 1) := by ring
  rw [e1]
  field_simp
  ring

theorem lkNm_sq (h : (B, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅ ∨ (B - 2, B - 1) ∈ gridSite 3 a₂ a₃ a₄ a₅) {b : ℝ}
    (hb : b = B / 2) : lkNm a₂ a₃ a₄ a₅ B ^ 2 = pairP a₂ a₃ b * (b ^ 2 - 1) / (4 * b ^ 2 - 1) := by
  rw [lkNm_eq, tX_sq (a₄ := a₄) (a₅ := a₅) h]
  push_cast
  rw [← hb, pairLinkSq_eq_pairP]
  have hBb : (B : ℝ) = 2 * b := by rw [hb]; ring
  rw [hBb]
  rw [gridF, gridG]
  ring

/-- **Proposition E.3**, the diagonal: the links at the column `(c, c + 1/2)`, `2c = B`. -/
theorem lambda_eq (h : (B, B + 1) ∈ gridSite 3 a₂ a₃ a₄ a₅) {c : ℝ} (hc : c = B / 2) :
    lkNp a₂ a₃ a₄ a₅ B ^ 2 + lkNm a₂ a₃ a₄ a₅ (B + 2) ^ 2 -
        4 / 3 * (lkQ₀ a₂ a₃ a₄ a₅ B ^ 2 + lkP₀ a₂ a₃ a₄ a₅ (B - 2) ^ 2) = lam1 a₂ a₃ c + lam2 a₄ a₅ c := by
  have hB : 1 ≤ B := by rw [mem_gridSite] at h; dsimp only at h; omega
  have hB' : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hc0 : 0 < c := by rw [hc]; linarith
  rw [lkNp_sq (Or.inr h) hc, lkQ₀_sq (Or.inl h) hc,
    lkNm_sq (B := B + 2) (b := c + 1) (Or.inr (by convert h using 2 <;> ring)) (by rw [hc]; push_cast; ring),
    lkP₀_sq (B := B - 2) (b := c - 1) (Or.inr (by convert h using 2 <;> ring)) (by rw [hc]; push_cast; ring),
    sub_add_cancel, lam1, lam2]
  have e1 : 4 * (c + 1) ^ 2 - 1 = (2 * c + 1) * (2 * c + 3) := by ring
  have e2 : 2 * (c - 1) + 5 = 2 * c + 3 := by ring
  have e3 : 2 * (c - 1) + 3 = 2 * c + 1 := by ring
  rw [e1, e2, e3]
  field_simp
  ring

/-- `Λ` of Lemma F.1 at `j₁ = 3/2`, `d = -1/2`, by the four links at the column. -/
lemma zLambda_eq (h : (B, B + 1) ∈ gridSite 3 a₂ a₃ a₄ a₅) :
    zLambda 3 a₂ a₃ a₄ a₅ (B, B + 1) = lkNp a₂ a₃ a₄ a₅ B ^ 2 + lkNm a₂ a₃ a₄ a₅ (B + 2) ^ 2 -
        4 / 3 * (lkQ₀ a₂ a₃ a₄ a₅ B ^ 2 + lkP₀ a₂ a₃ a₄ a₅ (B - 2) ^ 2) := by
  rw [lkNp_eq, lkNm_eq, lkQ₀_eq, lkP₀_eq,
    tD_sq (a₂ := a₂) (a₃ := a₃) (p := (B, B + 1)) (Or.inl h),
    tD_sq (a₂ := a₂) (a₃ := a₃) (p := (B, B + 3)) (Or.inr (by convert h using 2; ring)),
    tX_sq (a₄ := a₄) (a₅ := a₅) (p := (B + 2, B + 2 - 1)) (Or.inr (by convert h using 2 <;> ring)),
    tX_sq (a₄ := a₄) (a₅ := a₅) (p := (B - 2 + 2, B - 2 + 3)) (Or.inl (by convert h using 2 <;> ring)), zLambda]
  push_cast
  rw [show ((B : ℝ) + 2) / 2 = B / 2 + 1 by ring, show ((B : ℝ) + 3) / 2 = (B + 1) / 2 + 1 by ring,
    show ((B : ℝ) - 2 + 2) / 2 = B / 2 by ring]
  generalize pairLinkSq a₂ a₃ (B / 2 + 1) = A1
  generalize pairLinkSq a₂ a₃ (B / 2) = A2
  generalize pairLinkSq a₄ a₅ ((B + 1) / 2 + 1) = A3
  generalize pairLinkSq a₄ a₅ ((B + 1) / 2) = A4
  unfold gridF gridG
  ring

/-- **Proposition E.3**, the matrix identity. -/
theorem coupling_identity (a₂ a₃ a₄ a₅ : ℕ) :
    (zigN a₂ a₃ a₄ a₅)ᵀ * zigN a₂ a₃ a₄ a₅ = (4 / 3 : ℝ) • ((zigD₀ a₂ a₃ a₄ a₅)ᵀ * zigD₀ a₂ a₃ a₄ a₅) +
      diagonal fun c : gridDiag 3 a₂ a₃ a₄ a₅ (-1) =>
        lam1 a₂ a₃ ((c : ℤ × ℤ).1 / 2) + lam2 a₄ a₅ ((c : ℤ × ℤ).1 / 2) := by
  have h := zBlock_gram_sub 3 a₂ a₃ a₄ a₅ (-1) (by norm_num)
  have e : gridF ((3 : ℕ) / 2) (((-1 : ℤ) : ℝ) / 2 + 1 / 2) / gridF ((3 : ℕ) / 2) (((-1 : ℤ) : ℝ) / 2 - 1 / 2) = 4 / 3 := by
    unfold gridF; norm_num
  rw [e, sub_eq_iff_eq_add'] at h
  refine h.trans (congrArg _ (congrArg _ (funext fun c => ?_)))
  obtain ⟨⟨B, C⟩, hc⟩ := c
  obtain ⟨h1, h2⟩ := mem_filter.1 hc
  dsimp only at h2 ⊢
  obtain rfl : C = B + 1 := by omega
  rw [zLambda_eq h1, lambda_eq h1 rfl]

end VolumeGap
