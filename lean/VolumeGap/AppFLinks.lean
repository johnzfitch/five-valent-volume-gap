/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`), Lemma F.3 (chains): the links of the chains
`W₋ = Z(-1, -2)` and `M₊ = Z(1, 0)` of the slice `j₁ = 2`, their mirror images, the explicit `Λ`, and the types.

All labels are doubled: a row or a column is a point `(2b, 2c)`, the diagonals `d = ±1, ±2, 0` are `±2, ±4, 0`.
-/
import VolumeGap.AppFOwn

namespace VolumeGap

open Matrix Finset

/-- `n = j + j' + 1` of a pair of legs with the doubled spins `a`, `b`. -/
noncomputable def pairN (a b : ℕ) : ℝ := ((a : ℝ) + b) / 2 + 1

/-- `m = |j - j'|` of a pair of legs with the doubled spins `a`, `b`. -/
noncomputable def pairM (a b : ℕ) : ℝ := |(a : ℝ) - b| / 2

/-- `P(L) = (n² - L²)(L² - m²)`; with `(n₂, m₂)` it is the paper's `Q(L)`. -/
def chainP (n m L : ℝ) : ℝ := (n ^ 2 - L ^ 2) * (L ^ 2 - m ^ 2)

/-- `q_b² = Q(b + 2) b / (2 (2b + 3))`. -/
noncomputable def wallQ (n₂ m₂ b : ℝ) : ℝ := chainP n₂ m₂ (b + 2) * b / (2 * (2 * b + 3))

/-- `p_b² = P(b + 1) (b + 3) / (2 (2b + 3))`. -/
noncomputable def wallP (n₁ m₁ b : ℝ) : ℝ := chainP n₁ m₁ (b + 1) * (b + 3) / (2 * (2 * b + 3))

/-- `α_e² = (3/4) Q(e) (e - 1)(2e + 3) / ((2e - 1)(2e + 1))`. -/
noncomputable def midA (n₂ m₂ e : ℝ) : ℝ :=
  3 / 4 * chainP n₂ m₂ e * (e - 1) * (2 * e + 3) / ((2 * e - 1) * (2 * e + 1))

/-- `β_e² = (3/4) P(e + 1) (e + 2)(2e - 1) / ((2e + 1)(2e + 3))`. -/
noncomputable def midB (n₁ m₁ e : ℝ) : ℝ :=
  3 / 4 * chainP n₁ m₁ (e + 1) * (e + 2) * (2 * e - 1) / ((2 * e + 1) * (2 * e + 3))

/-- `K(c) = c (2c² + 6c + 5)`. -/
def lamK (c : ℝ) : ℝ := c * (2 * c ^ 2 + 6 * c + 5)

/-- `N_c` of Lemma F.3. -/
def lamN (n₁ m₁ n₂ m₂ c : ℝ) : ℝ :=
  (n₁ ^ 2 + m₁ ^ 2 - n₂ ^ 2 - m₂ ^ 2) * lamK c + 2 * n₁ ^ 2 * m₁ ^ 2 * (c + 3) - 2 * n₂ ^ 2 * m₂ ^ 2 * (c - 1) -
    2 * (n₂ ^ 2 + m₂ ^ 2) + 2 * (2 * c ^ 2 + 4 * c + 1) ^ 2

/-- `Λ_c = 3 N_c / (4 (2c + 1)(2c + 3))`. -/
noncomputable def lamC (n₁ m₁ n₂ m₂ c : ℝ) : ℝ := 3 * lamN n₁ m₁ n₂ m₂ c / (4 * (2 * c + 1) * (2 * c + 3))

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma pairLinkSq_eq (a b : ℕ) (L : ℝ) : pairLinkSq a b L = chainP (pairN a b) (pairM a b) L / (4 * L ^ 2 - 1) := by
  have h : pairM a b ^ 2 = (((a : ℝ) - b) / 2) ^ 2 := by unfold pairM; rw [div_pow, sq_abs, div_pow]
  unfold pairLinkSq chainP pairN; rw [h]

lemma mem_diag {δ : ℤ} {p : ℤ × ℤ} :
    p ∈ gridDiag S a₂ a₃ a₄ a₅ δ ↔ p ∈ gridSite S a₂ a₃ a₄ a₅ ∧ p.1 - p.2 = δ := mem_filter

/-- The two links of a row to the next higher column diagonal. -/
lemma tEntry_down {r p : ℤ × ℤ} (h : p.1 - p.2 = r.1 - r.2 + 2) :
    tEntry S a₂ a₃ a₄ a₅ r p = if p.1 = r.1 then gridD S a₄ a₅ r / 4
      else if p.1 = r.1 + 2 then gridX S a₂ a₃ (r.1 + 2, r.2) / 4 else 0 := by
  unfold tEntry linkKernel
  by_cases h1 : p.1 = r.1
  · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega)]
  · by_cases h2 : p.1 = r.1 + 2
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left (by omega)]
      rw [show p = (r.1 + 2, r.2) from Prod.ext h2 (by dsimp only; omega)]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega)]

lemma link_eq_sqrt {w v : ℝ} (h0 : 0 ≤ w) (h : w ^ 2 = 16 * v) : w / 4 = √v := by
  rw [show v = (w / 4) ^ 2 by rw [div_pow, h]; ring, Real.sqrt_sq (by positivity)]

lemma gridD_nonneg (S a b : ℕ) (p : ℤ × ℤ) : 0 ≤ gridD S a b p := by
  rw [gridD_eq_gridX_swap]; exact gridX_nonneg _ _ _ _

/-- The links of `W₋` at a row `(b, b + 2)`. -/
lemma wall_sq {r : ℤ × ℤ} (hr : r ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-4)) :
    gridD 4 a₄ a₅ r ^ 2 = 16 * wallQ (pairN a₄ a₅) (pairM a₄ a₅) (r.1 / 2) ∧
      gridX 4 a₂ a₃ (r.1 + 2, r.2) ^ 2 = 16 * wallP (pairN a₂ a₃) (pairM a₂ a₃) (r.1 / 2) := by
  obtain ⟨h1, h2⟩ := mem_diag.1 hr
  obtain ⟨-, e2, e3, -⟩ := gridLinks_sq h1
  have h3 : 0 ≤ r.1 := by have := mem_gridSite.1 h1; omega
  have h3' : (0 : ℝ) ≤ r.1 := by exact_mod_cast h3
  have h4 : (r.2 : ℝ) = r.1 + 4 := by exact_mod_cast (show r.2 = r.1 + 4 by omega)
  rw [h4, pairLinkSq_eq] at e2 e3
  refine ⟨e3.trans ?_, e2.trans ?_⟩
  all_goals
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = r.1 / 2 := ⟨_, rfl⟩
    have hb1 : (r.1 : ℝ) = 2 * b := by rw [hb]; ring
    rw [hb1] at h3' ⊢
    have hb0 : 0 ≤ b := by linarith
  · unfold wallQ gridF gridG
    rw [show (2 * b + 4) / 2 = b + 2 by ring, show 2 * b / 2 = b by ring,
      show 4 * (b + 2) ^ 2 - 1 = (2 * b + 3) * (2 * b + 5) by ring]
    push_cast
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    ring
  · unfold wallP gridF gridG
    rw [show 2 * b / 2 = b by ring, show 4 * (b + 1) ^ 2 - 1 = (2 * b + 1) * (2 * b + 3) by ring]
    push_cast
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
    ring

/-- The links of `M₊` at a row `(e, e)`. -/
lemma mid_sq {r : ℤ × ℤ} (hr : r ∈ gridDiag 4 a₂ a₃ a₄ a₅ 0) :
    gridD 4 a₄ a₅ r ^ 2 = 16 * midA (pairN a₄ a₅) (pairM a₄ a₅) (r.1 / 2) ∧
      gridX 4 a₂ a₃ (r.1 + 2, r.2) ^ 2 = 16 * midB (pairN a₂ a₃) (pairM a₂ a₃) (r.1 / 2) := by
  obtain ⟨h1, h2⟩ := mem_diag.1 hr
  obtain ⟨-, e2, e3, -⟩ := gridLinks_sq h1
  have h3 : 2 ≤ r.1 := by have := mem_gridSite.1 h1; omega
  have h3' : (2 : ℝ) ≤ r.1 := by exact_mod_cast h3
  have h4 : (r.2 : ℝ) = r.1 := by exact_mod_cast (show r.2 = r.1 by omega)
  rw [h4, pairLinkSq_eq] at e2 e3
  refine ⟨e3.trans ?_, e2.trans ?_⟩
  all_goals
    obtain ⟨b, hb⟩ : ∃ b : ℝ, b = r.1 / 2 := ⟨_, rfl⟩
    have hb1 : (r.1 : ℝ) = 2 * b := by rw [hb]; ring
    rw [hb1] at h3' ⊢
    have d1 : 2 * b + 1 ≠ 0 := by linarith
    have d2 : 2 * b + 3 ≠ 0 := by linarith
    have d3 : 2 * b - 1 ≠ 0 := by linarith
    have d4 := mul_ne_zero d3 d1
    have d5 := mul_ne_zero d1 d2
  · unfold midA gridF gridG
    rw [show 2 * b / 2 = b by ring, show 4 * b ^ 2 - 1 = (2 * b - 1) * (2 * b + 1) by ring]
    push_cast
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff (by assumption) (by assumption)]
    ring
  · unfold midB gridF gridG
    rw [show 2 * b / 2 = b by ring, show 4 * (b + 1) ^ 2 - 1 = (2 * b + 1) * (2 * b + 3) by ring]
    push_cast
    rw [div_mul_eq_mul_div, ← mul_div_assoc, div_eq_div_iff (by assumption) (by assumption)]
    ring

lemma wall_row {r : ℤ × ℤ} (hr : r ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-4)) :
    gridD 4 a₄ a₅ r / 4 = √(wallQ (pairN a₄ a₅) (pairM a₄ a₅) (r.1 / 2)) ∧
      gridX 4 a₂ a₃ (r.1 + 2, r.2) / 4 = √(wallP (pairN a₂ a₃) (pairM a₂ a₃) (r.1 / 2)) :=
  ⟨link_eq_sqrt (gridD_nonneg _ _ _ _) (wall_sq hr).1, link_eq_sqrt (gridX_nonneg _ _ _ _) (wall_sq hr).2⟩

lemma mid_row {r : ℤ × ℤ} (hr : r ∈ gridDiag 4 a₂ a₃ a₄ a₅ 0) :
    gridD 4 a₄ a₅ r / 4 = √(midA (pairN a₄ a₅) (pairM a₄ a₅) (r.1 / 2)) ∧
      gridX 4 a₂ a₃ (r.1 + 2, r.2) / 4 = √(midB (pairN a₂ a₃) (pairM a₂ a₃) (r.1 / 2)) :=
  ⟨link_eq_sqrt (gridD_nonneg _ _ _ _) (mid_sq hr).1, link_eq_sqrt (gridX_nonneg _ _ _ _) (mid_sq hr).2⟩

/-- Exchanging the two pairs of legs reflects the kernel in the diagonal `d = 0`. -/
lemma tEntry_swap (r p : ℤ × ℤ) :
    tEntry S a₂ a₃ a₄ a₅ r p = tEntry S a₄ a₅ a₂ a₃ r.swap p.swap := by
  unfold tEntry linkKernel
  simp only [Prod.fst_swap, Prod.snd_swap, gridD_eq_gridX_swap, Prod.swap_swap]
  split_ifs <;> first | rfl | omega

lemma swap_mem_diag {δ : ℤ} {p : ℤ × ℤ} (h : p ∈ gridDiag S a₂ a₃ a₄ a₅ δ) :
    p.swap ∈ gridDiag S a₄ a₅ a₂ a₃ (-δ) := by
  obtain ⟨h1, h2⟩ := mem_diag.1 h
  exact mem_diag.2 ⟨swap_mem_gridSite.2 h1, by simp only [Prod.fst_swap, Prod.snd_swap]; omega⟩

lemma zLambda_two {p : ℤ × ℤ} (hp : p ∈ gridDiag 4 a₂ a₃ a₄ a₅ (-2)) :
    zLambda 4 a₂ a₃ a₄ a₅ p =
      lamC (pairN a₂ a₃) (pairM a₂ a₃) (pairN a₄ a₅) (pairM a₄ a₅) (p.1 / 2) := by
  obtain ⟨h1, h2⟩ := mem_diag.1 hp
  have h3 : 1 ≤ p.1 := by have := mem_gridSite.1 h1; omega
  have h3' : (1 : ℝ) ≤ p.1 := by exact_mod_cast h3
  have h4 : (p.2 : ℝ) = p.1 + 2 := by exact_mod_cast (show p.2 = p.1 + 2 by omega)
  -- the lowest half-integral column: there `m₁ = 1/2`, and the link to the missing row `b = -1/2` vanishes
  have hm : p.1 = 1 → pairM a₂ a₃ = 1 / 2 := by
    intro h5
    have h6 := mem_gridSite.1 h1
    have h7 : a₂ = a₃ + 1 ∨ a₃ = a₂ + 1 := by omega
    unfold pairM
    rcases h7 with h | h <;> rw [h] <;> push_cast <;> norm_num
  unfold zLambda lamC lamN lamK gridF gridG
  simp only [pairLinkSq_eq]
  rw [h4]
  generalize pairN a₂ a₃ = n₁
  generalize pairM a₂ a₃ = m₁ at hm ⊢
  generalize pairN a₄ a₅ = n₂
  generalize pairM a₄ a₅ = m₂
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = p.1 / 2 := ⟨_, rfl⟩
  have hp1 : (p.1 : ℝ) = 2 * c := by rw [hc]; ring
  rw [hp1] at h3' ⊢
  rw [show 2 * c / 2 = c by ring, show (2 * c + 2) / 2 = c + 1 by ring]
  have e1 : 4 * (c + 1) ^ 2 - 1 = (2 * c + 1) * (2 * c + 3) := by ring
  have e2 : 4 * (c + 1 + 1) ^ 2 - 1 = (2 * c + 3) * (2 * c + 5) := by ring
  have e3 : 4 * c ^ 2 - 1 = (2 * c - 1) * (2 * c + 1) := by ring
  rw [e1, e2, e3]
  unfold chainP
  have d1 : 2 * c + 1 ≠ 0 := by linarith
  have d2 : 2 * c + 3 ≠ 0 := by linarith
  have d3 : 2 * c + 5 ≠ 0 := by linarith
  by_cases d4 : 2 * c - 1 = 0
  · obtain rfl : c = 1 / 2 := by linarith
    have h8 : (p.1 : ℝ) = 1 := by rw [hp1]; norm_num
    rw [hm (by exact_mod_cast h8)]
    norm_num
    ring
  · field_simp
    push_cast
    ring

end VolumeGap
