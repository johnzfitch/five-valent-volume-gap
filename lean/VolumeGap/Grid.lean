/-
"The Volume Gap at Five-Valent Vertices": Proposition 4.4 (the recoupling grid) with the
identity (7), Lemma F.1 and the identity of Proposition 6.13 (zigzags).

Everything here is at the level of the explicit matrix of Proposition 4.4. The matrix is defined
by the paper's links on the sites `(b, c)`; that it is the operator `i A_{α,β}` in the recoupling
basis is the paper's statement (Wigner-Eckart theorem and 6j symbols) and is not proved here.

Labels are doubled: a site is a point `(2b, 2c)` of `ℤ × ℤ`, the spins are `S = 2s = 2j₁` and
`a₂, …, a₅`, the diagonal `d = b - c` is `δ = 2d`, and neighbouring diagonals differ by `2`.

* `gridMatrix α β S a₂ a₃ a₄ a₅` is the matrix; it is symmetric, entrywise nonnegative and
  bipartite, the links between two sites are positive, and no link of the formula leaves the
  grid (`gridEntry_closed`). So its eigenvalue problem is that of the lattice operator `gridOp`
  on functions that vanish outside the grid (`hasEigenvalue_gridMatrix_iff`).
* One lemma on two paths around a unit square (`gram_sub_gram`) gives the Gram identities
  `zBlock_gram_sub` (Lemma F.1 and Proposition 6.13).
-/
import VolumeGap.Basic

namespace VolumeGap

open Matrix Finset Module.End


/-! ### Nearest-neighbour kernels on the lattice of doubled labels -/

section Kernel

variable {x y : ℤ × ℤ → ℝ}

/-- The symmetric nearest-neighbour kernel on the lattice `ℤ × ℤ` of doubled labels `(2b, 2c)`:
`x p` is the link between `p - (2, 0)` and `p`, and `y p` the link between `p - (0, 2)` and `p`. -/
def linkKernel (x y : ℤ × ℤ → ℝ) (p q : ℤ × ℤ) : ℝ :=
  if q.1 = p.1 + 2 ∧ q.2 = p.2 then x q
  else if p.1 = q.1 + 2 ∧ p.2 = q.2 then x p
  else if q.1 = p.1 ∧ q.2 = p.2 + 2 then y q
  else if p.1 = q.1 ∧ p.2 = q.2 + 2 then y p
  else 0

/-- The operator of `linkKernel x y` on functions on the lattice. -/
def linkOp (x y : ℤ × ℤ → ℝ) (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) : ℝ :=
  x (p.1 + 2, p.2) * v (p.1 + 2, p.2) + x p * v (p.1 - 2, p.2) +
    y (p.1, p.2 + 2) * v (p.1, p.2 + 2) + y p * v (p.1, p.2 - 2)

lemma linkKernel_symm (p q : ℤ × ℤ) : linkKernel x y p q = linkKernel x y q p := by
  unfold linkKernel
  split_ifs <;> first | rfl | omega

lemma linkKernel_right (p : ℤ × ℤ) : linkKernel x y p (p.1 + 2, p.2) = x (p.1 + 2, p.2) := by
  unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega

lemma linkKernel_left (p : ℤ × ℤ) : linkKernel x y p (p.1 - 2, p.2) = x p := by
  unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega

lemma linkKernel_up (p : ℤ × ℤ) : linkKernel x y p (p.1, p.2 + 2) = y (p.1, p.2 + 2) := by
  unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega

lemma linkKernel_down (p : ℤ × ℤ) : linkKernel x y p (p.1, p.2 - 2) = y p := by
  unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega

/-- A link joins points whose values of `(2b + 2c - S) / 2` differ by one. -/
lemma linkKernel_eq_zero_of_colour (S : ℤ) {p q : ℤ × ℤ}
    (h : (p.1 + p.2 - S) / 2 % 2 = (q.1 + q.2 - S) / 2 % 2) : linkKernel x y p q = 0 := by
  unfold linkKernel
  split_ifs <;> first | rfl | omega

/-- A link joins points on neighbouring diagonals. -/
lemma linkKernel_eq_zero_of_diag {p q : ℤ × ℤ} (h1 : q.1 - q.2 ≠ p.1 - p.2 + 2)
    (h2 : q.1 - q.2 ≠ p.1 - p.2 - 2) : linkKernel x y p q = 0 := by
  unfold linkKernel
  split_ifs <;> first | rfl | omega

/-- On a set of sites that no link from `p` leaves, the kernel acts at `p` by `linkOp`. -/
lemma sum_linkKernel_mul {A : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hA : ∀ q, q ∉ A → linkKernel x y p q = 0) (v : ℤ × ℤ → ℝ) :
    ∑ r ∈ A, linkKernel x y p r * v r = linkOp x y v p := by
  have key : ∀ r, linkKernel x y p r * v r =
      (if r = (p.1 + 2, p.2) then linkKernel x y p r * v r else 0) +
      (if r = (p.1 - 2, p.2) then linkKernel x y p r * v r else 0) +
      (if r = (p.1, p.2 + 2) then linkKernel x y p r * v r else 0) +
      (if r = (p.1, p.2 - 2) then linkKernel x y p r * v r else 0) := by
    intro r
    simp only [Prod.ext_iff]
    by_cases h1 : r.1 = p.1 + 2 ∧ r.2 = p.2
    · rw [ite_eq_left h1, ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega)]
      ring
    by_cases h2 : r.1 = p.1 - 2 ∧ r.2 = p.2
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (by omega), ite_eq_right (by omega)]
      ring
    by_cases h3 : r.1 = p.1 ∧ r.2 = p.2 + 2
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3, ite_eq_right (by omega)]; ring
    by_cases h4 : r.1 = p.1 ∧ r.2 = p.2 - 2
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4]; ring
    have : linkKernel x y p r = 0 := by
      unfold linkKernel
      split_ifs <;> first | rfl | omega
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4, this]; ring
  have hin : ∀ q, (if q ∈ A then linkKernel x y p q * v q else 0) = linkKernel x y p q * v q := by
    intro q
    split_ifs with h
    · rfl
    · rw [hA q h, zero_mul]
  rw [sum_congr rfl fun r _ => key r]
  simp_rw [sum_add_distrib, sum_ite_eq', hin, linkKernel_right, linkKernel_left,
    linkKernel_up, linkKernel_down, linkOp]

/-- The Gram sum of the kernel over the sites on the next diagonal. -/
lemma sum_filter_linkKernel_up {A : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hA : ∀ q, q ∉ A → linkKernel x y p q = 0) (q : ℤ × ℤ) :
    ∑ r ∈ A with r.1 - r.2 = p.1 - p.2 + 2, linkKernel x y r p * linkKernel x y r q =
      x (p.1 + 2, p.2) * linkKernel x y (p.1 + 2, p.2) q +
        y p * linkKernel x y (p.1, p.2 - 2) q := by
  have h : ∀ r ∈ A, (if r.1 - r.2 = p.1 - p.2 + 2 then
      linkKernel x y r p * linkKernel x y r q else 0) = linkKernel x y p r *
        (if r.1 - r.2 = p.1 - p.2 + 2 then linkKernel x y r q else 0) := fun r _ => by
    rw [linkKernel_symm r p, mul_ite, mul_zero]
  rw [sum_filter, sum_congr rfl h, sum_linkKernel_mul hA, linkOp]
  dsimp only
  rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  ring

/-- The Gram sum of the kernel over the sites on the previous diagonal. -/
lemma sum_filter_linkKernel_down {A : Finset (ℤ × ℤ)} {p : ℤ × ℤ}
    (hA : ∀ q, q ∉ A → linkKernel x y p q = 0) (q : ℤ × ℤ) :
    ∑ r ∈ A with r.1 - r.2 = p.1 - p.2 - 2, linkKernel x y r p * linkKernel x y r q =
      x p * linkKernel x y (p.1 - 2, p.2) q +
        y (p.1, p.2 + 2) * linkKernel x y (p.1, p.2 + 2) q := by
  have h : ∀ r ∈ A, (if r.1 - r.2 = p.1 - p.2 - 2 then
      linkKernel x y r p * linkKernel x y r q else 0) = linkKernel x y p r *
        (if r.1 - r.2 = p.1 - p.2 - 2 then linkKernel x y r q else 0) := fun r _ => by
    rw [linkKernel_symm r p, mul_ite, mul_zero]
  rw [sum_filter, sum_congr rfl h, sum_linkKernel_mul hA, linkOp]
  dsimp only
  rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
    ite_eq_right (by omega)]
  ring

/-- Two paths around a unit square. If the products of the links along the two paths around
every unit square with its lower corner on the diagonal of `p` are in the ratio `ρ`, then the
Gram sum over the next diagonal minus `ρ` times the Gram sum over the previous diagonal vanishes
off the diagonal. -/
lemma gram_sub_gram {A : Finset (ℤ × ℤ)} {p q : ℤ × ℤ}
    (hA : ∀ r, r ∉ A → linkKernel x y p r = 0) (hpq : q.1 - q.2 = p.1 - p.2) (ρ : ℝ)
    (hpl : ∀ t : ℤ × ℤ, t.1 - t.2 = p.1 - p.2 →
      x (t.1 + 2, t.2) * y (t.1 + 2, t.2 + 2) = ρ * (y (t.1, t.2 + 2) * x (t.1 + 2, t.2 + 2))) :
    ∑ r ∈ A with r.1 - r.2 = p.1 - p.2 + 2, linkKernel x y r p * linkKernel x y r q -
        ρ * ∑ r ∈ A with r.1 - r.2 = p.1 - p.2 - 2, linkKernel x y r p * linkKernel x y r q =
      if q = p then x (p.1 + 2, p.2) ^ 2 + y p ^ 2 - ρ * (x p ^ 2 + y (p.1, p.2 + 2) ^ 2)
      else 0 := by
  rw [sum_filter_linkKernel_up hA, sum_filter_linkKernel_down hA]
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  dsimp only at hpq hpl ⊢
  rcases eq_or_ne q1 p1 with h | h
  · obtain rfl : p1 = q1 := h.symm
    obtain rfl : p2 = q2 := by omega
    rw [ite_eq_left rfl, linkKernel_symm, linkKernel_right, linkKernel_symm (p1, p2 - 2),
      linkKernel_down, linkKernel_symm (p1 - 2, p2), linkKernel_left,
      linkKernel_symm (p1, p2 + 2), linkKernel_up]
    ring
  rw [ite_eq_right (by rw [Prod.mk.injEq]; omega)]
  rcases eq_or_ne q1 (p1 + 2) with h1 | h1
  · obtain rfl : q1 = p1 + 2 := h1
    obtain rfl : q2 = p2 + 2 := by omega
    have k1 : linkKernel x y (p1 + 2, p2) (p1 + 2, p2 + 2) = y (p1 + 2, p2 + 2) := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have k2 : linkKernel x y (p1, p2 - 2) (p1 + 2, p2 + 2) = 0 := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have k3 : linkKernel x y (p1 - 2, p2) (p1 + 2, p2 + 2) = 0 := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have k4 : linkKernel x y (p1, p2 + 2) (p1 + 2, p2 + 2) = x (p1 + 2, p2 + 2) := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    rw [k1, k2, k3, k4]
    linear_combination hpl (p1, p2) rfl
  rcases eq_or_ne q1 (p1 - 2) with h2 | h2
  · obtain rfl : q1 = p1 - 2 := h2
    obtain rfl : q2 = p2 - 2 := by omega
    have k1 : linkKernel x y (p1 + 2, p2) (p1 - 2, p2 - 2) = 0 := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have k2 : linkKernel x y (p1, p2 - 2) (p1 - 2, p2 - 2) = x (p1, p2 - 2) := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have k3 : linkKernel x y (p1 - 2, p2) (p1 - 2, p2 - 2) = y (p1 - 2, p2) := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have k4 : linkKernel x y (p1, p2 + 2) (p1 - 2, p2 - 2) = 0 := by
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    have := hpl (p1 - 2, p2 - 2) (by dsimp only; omega)
    simp only [sub_add_cancel] at this
    rw [k1, k2, k3, k4]
    linear_combination this
  · have k : ∀ r1 r2 : ℤ, (r1 = p1 + 2 ∧ r2 = p2) ∨ (r1 = p1 ∧ r2 = p2 - 2) ∨
        (r1 = p1 - 2 ∧ r2 = p2) ∨ (r1 = p1 ∧ r2 = p2 + 2) →
        linkKernel x y (r1, r2) (q1, q2) = 0 := by
      intro r1 r2 hr
      unfold linkKernel; dsimp only; split_ifs <;> first | rfl | omega
    rw [k _ _ (Or.inl ⟨rfl, rfl⟩), k _ _ (Or.inr (Or.inl ⟨rfl, rfl⟩)),
      k _ _ (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))), k _ _ (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))]
    ring

end Kernel

/-! ### The grid of Proposition 4.4 -/

/-- `F(x) = (s + 1/2)² - x²`. -/
noncomputable def gridF (s x : ℝ) : ℝ := (s + 1 / 2) ^ 2 - x ^ 2

/-- `G(u) = (u + s + 1)(u - s)`. -/
def gridG (s u : ℝ) : ℝ := (u + s + 1) * (u - s)

/-- `P(b; s, c) = ((s + c + 1)² - b²)(b² - (s - c)²)`, the triangle factor of the link (4) of
`Inv(j₂, j₃, s, c)` that depends on `s` and `c`. -/
def gridP (b s c : ℝ) : ℝ := ((s + c + 1) ^ 2 - b ^ 2) * (b ^ 2 - (s - c) ^ 2)

/-- **Identity (7)**, first half: `P(b; s, c) = F(d - 1/2) G(u)` with `d = b - c`, `u = b + c`. -/
theorem gridP_eq (s b c : ℝ) : gridP b s c = gridF s (b - c - 1 / 2) * gridG s (b + c) := by
  unfold gridP gridF gridG; ring

/-- **Identity (7)**, second half: `P(c; s, b) = F(d + 1/2) G(u)`. -/
theorem gridP_eq' (s b c : ℝ) : gridP c s b = gridF s (b - c + 1 / 2) * gridG s (b + c) := by
  unfold gridP gridF gridG; ring

/-- The squared Stark link (5) of the pair with the doubled spins `a`, `b`, at the pair spin `L`:
`h_P(L)² = (n_P² - L²)(L² - m_P²) / (4L² - 1)` with `n_P = (a + b)/2 + 1`, `m_P = |a - b|/2`. -/
noncomputable def pairLinkSq (a b : ℕ) (L : ℝ) : ℝ :=
  ((((a : ℝ) + b) / 2 + 1) ^ 2 - L ^ 2) * (L ^ 2 - (((a : ℝ) - b) / 2) ^ 2) / (4 * L ^ 2 - 1)

/-- The `X`-link of Proposition 4.4 with weight one, `h₁(b) √(F(d - 1/2) G(u))`. Its upper end is
the point `p = (2b, 2c)`, its lower end `(2b - 2, 2c)`; `S = 2s`, and `a₂`, `a₃` are the doubled
spins of the first pair. -/
noncomputable def gridX (S a₂ a₃ : ℕ) (p : ℤ × ℤ) : ℝ :=
  √(pairLinkSq a₂ a₃ (p.1 / 2)) *
    √(gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2))

/-- The `D`-link of Proposition 4.4 with weight one, `h₂(c) √(F(d + 1/2) G(u))`. Its upper end is
the point `p = (2b, 2c)`, its lower end `(2b, 2c - 2)`; `a₄`, `a₅` are the doubled spins of the
second pair. -/
noncomputable def gridD (S a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  √(pairLinkSq a₄ a₅ (p.2 / 2)) *
    √(gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2))

/-- The `D`-links are the `X`-links of the grid with the two pairs exchanged. -/
lemma gridD_eq_gridX_swap (S a b : ℕ) (p : ℤ × ℤ) : gridD S a b p = gridX S a b p.swap := by
  unfold gridD gridX gridF gridG
  simp only [Prod.fst_swap, Prod.snd_swap]
  congr 3 <;> ring

/-- The sites of the recoupling grid in doubled labels: the points `(2b, 2c)` with `b` a spin of
the pair `(j₂, j₃)`, `c` a spin of the pair `(j₄, j₅)`, and `(b, c, s)` a triangle, that is
`|b - c| ≤ s ≤ b + c` with `b + c + s` an integer. -/
def gridSite (S a₂ a₃ a₄ a₅ : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (0 : ℤ) (a₂ + a₃) ×ˢ Icc (0 : ℤ) (a₄ + a₅)).filter fun p =>
    ((a₂ : ℤ) - a₃ ≤ p.1 ∧ (a₃ : ℤ) - a₂ ≤ p.1 ∧ (p.1 - a₂ - a₃) % 2 = 0) ∧
    ((a₄ : ℤ) - a₅ ≤ p.2 ∧ (a₅ : ℤ) - a₄ ≤ p.2 ∧ (p.2 - a₄ - a₅) % 2 = 0) ∧
    p.1 - p.2 ≤ S ∧ p.2 - p.1 ≤ S ∧ (S : ℤ) ≤ p.1 + p.2 ∧ (p.1 + p.2 - S) % 2 = 0

lemma mem_gridSite {S a₂ a₃ a₄ a₅ : ℕ} {p : ℤ × ℤ} :
    p ∈ gridSite S a₂ a₃ a₄ a₅ ↔
      ((a₂ : ℤ) - a₃ ≤ p.1 ∧ (a₃ : ℤ) - a₂ ≤ p.1 ∧ p.1 ≤ a₂ + a₃ ∧ (p.1 - a₂ - a₃) % 2 = 0) ∧
      ((a₄ : ℤ) - a₅ ≤ p.2 ∧ (a₅ : ℤ) - a₄ ≤ p.2 ∧ p.2 ≤ a₄ + a₅ ∧ (p.2 - a₄ - a₅) % 2 = 0) ∧
      p.1 - p.2 ≤ S ∧ p.2 - p.1 ≤ S ∧ (S : ℤ) ≤ p.1 + p.2 ∧ (p.1 + p.2 - S) % 2 = 0 := by
  simp only [gridSite, mem_filter, mem_product, mem_Icc]
  constructor
  · rintro ⟨⟨⟨-, h1⟩, -, h2⟩, ⟨h3, h4, h5⟩, ⟨h6, h7, h8⟩, h9⟩
    exact ⟨⟨h3, h4, h1, h5⟩, ⟨h6, h7, h2, h8⟩, h9⟩
  · rintro ⟨⟨h3, h4, h1, h5⟩, ⟨h6, h7, h2, h8⟩, h9⟩
    exact ⟨⟨⟨by omega, h1⟩, by omega, h2⟩, ⟨h3, h4, h5⟩, ⟨h6, h7, h8⟩, h9⟩

/-- The matrix of Proposition 4.4 on the whole lattice: the links `|α| h₁(b) √(F(d - 1/2) G(u))`
between `(b - 1, c)` and `(b, c)` and `|β| h₂(c) √(F(d + 1/2) G(u))` between `(b, c - 1)` and
`(b, c)`. -/
noncomputable def gridEntry (α β : ℝ) (S a₂ a₃ a₄ a₅ : ℕ) : ℤ × ℤ → ℤ × ℤ → ℝ :=
  linkKernel (fun p => |α| * gridX S a₂ a₃ p) (fun p => |β| * gridD S a₄ a₅ p)

/-- **Proposition 4.4** (the grid), as a definition: the real symmetric, entrywise nonnegative
matrix on the sites `(b, c)` to which a diagonal unitary gauge carries `i A_{α,β}`, for the spins
`(S/2; a₂/2, a₃/2; a₄/2, a₅/2)`. That this matrix is the operator in the recoupling basis is the
paper's statement; it is not proved here. -/
noncomputable def gridMatrix (α β : ℝ) (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℝ :=
  fun p q => gridEntry α β S a₂ a₃ a₄ a₅ p q

/-! ### Signs of the links -/

lemma pairLinkSq_nonneg {a b : ℕ} {B : ℤ} (h1 : (a : ℤ) - b ≤ B) (h2 : (b : ℤ) - a ≤ B)
    (h3 : B ≤ a + b + 2) : 0 ≤ pairLinkSq a b (B / 2) := by
  have h1' : (a : ℝ) - b ≤ B := by exact_mod_cast h1
  have h2' : (b : ℝ) - a ≤ B := by exact_mod_cast h2
  have h3' : (B : ℝ) ≤ a + b + 2 := by exact_mod_cast h3
  unfold pairLinkSq
  rcases eq_or_lt_of_le (show (0 : ℤ) ≤ B by omega) with h | h
  · have hab : (a : ℝ) = b := by
      have : (a : ℤ) = b := by omega
      exact_mod_cast this
    simp [← h, hab]
  · have hB : (1 : ℝ) ≤ B := by exact_mod_cast (show (1 : ℤ) ≤ B by omega)
    refine div_nonneg (mul_nonneg ?_ ?_) ?_
    · nlinarith [mul_nonneg (sub_nonneg.2 h3') (show (0 : ℝ) ≤ a + b + 2 + B by linarith)]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1') (show (0 : ℝ) ≤ B + (a - b) by linarith)]
    · nlinarith

lemma pairLinkSq_pos {a b : ℕ} {B : ℤ} (h1 : (a : ℤ) - b < B) (h2 : (b : ℤ) - a < B)
    (h3 : B < a + b + 2) (hB : 2 ≤ B) : 0 < pairLinkSq a b (B / 2) := by
  have h1' : (a : ℝ) - b < B := by exact_mod_cast h1
  have h2' : (b : ℝ) - a < B := by exact_mod_cast h2
  have h3' : (B : ℝ) < a + b + 2 := by exact_mod_cast h3
  have hB' : (2 : ℝ) ≤ B := by exact_mod_cast hB
  unfold pairLinkSq
  refine div_pos (mul_pos ?_ ?_) ?_
  · nlinarith [mul_pos (sub_pos.2 h3') (show (0 : ℝ) < a + b + 2 + B by linarith)]
  · nlinarith [mul_pos (sub_pos.2 h1') (show (0 : ℝ) < B + (a - b) by linarith)]
  · nlinarith

lemma pairLinkSq_eq_zero {a b : ℕ} {B : ℤ}
    (h : B = (a : ℤ) - b ∨ B = (b : ℤ) - a ∨ B = a + b + 2) : pairLinkSq a b (B / 2) = 0 := by
  unfold pairLinkSq
  rcases h with h | h | h <;> simp only [h, div_eq_zero_iff, mul_eq_zero] <;> left
  · right; push_cast; ring
  · right; push_cast; ring
  · left; push_cast; ring

/-- The three factors under the roots of an `X`-link are nonnegative when the labels of its
upper end are in the closed ranges. -/
lemma gridX_factors_nonneg {S a₂ a₃ : ℕ} {p : ℤ × ℤ} (h1 : (a₂ : ℤ) - a₃ ≤ p.1)
    (h2 : (a₃ : ℤ) - a₂ ≤ p.1) (h3 : p.1 ≤ a₂ + a₃ + 2) (h4 : -(S : ℤ) ≤ p.1 - p.2)
    (h5 : p.1 - p.2 ≤ S + 2) (h6 : (S : ℤ) ≤ p.1 + p.2) :
    0 ≤ pairLinkSq a₂ a₃ (p.1 / 2) ∧ 0 ≤ gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) ∧
      0 ≤ gridG (S / 2) ((p.1 + p.2) / 2) := by
  have h4' : -(S : ℝ) ≤ p.1 - p.2 := by exact_mod_cast h4
  have h5' : (p.1 : ℝ) - p.2 ≤ S + 2 := by exact_mod_cast h5
  have h6' : (S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h6
  refine ⟨pairLinkSq_nonneg h1 h2 h3, ?_, ?_⟩
  · unfold gridF
    nlinarith [mul_nonneg (sub_nonneg.2 h5') (show (0 : ℝ) ≤ S + (p.1 - p.2) by linarith)]
  · unfold gridG
    exact mul_nonneg (by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]) (by linarith)

lemma gridX_nonneg (S a₂ a₃ : ℕ) (p : ℤ × ℤ) : 0 ≤ gridX S a₂ a₃ p :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- An `X`-link vanishes when its upper end has the lowest label of the pair, or is one step
above the highest, or is on the wall `d = -s`, one step beyond the wall `d = s`, or on the corner
line `u = s`. -/
lemma gridX_eq_zero {S a₂ a₃ : ℕ} {p : ℤ × ℤ}
    (h : p.1 = (a₂ : ℤ) - a₃ ∨ p.1 = (a₃ : ℤ) - a₂ ∨ p.1 = a₂ + a₃ + 2 ∨ p.1 - p.2 = -(S : ℤ) ∨
      p.1 - p.2 = S + 2 ∨ p.1 + p.2 = S) : gridX S a₂ a₃ p = 0 := by
  unfold gridX
  rcases h with h | h | h | h | h | h
  · rw [pairLinkSq_eq_zero (Or.inl h)]; simp
  · rw [pairLinkSq_eq_zero (Or.inr (Or.inl h))]; simp
  · rw [pairLinkSq_eq_zero (Or.inr (Or.inr h))]; simp
  · have h' : (p.1 : ℝ) - p.2 = -(S : ℝ) := by exact_mod_cast h
    have : gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) = 0 := by unfold gridF; rw [h']; ring
    rw [this, zero_mul, Real.sqrt_zero, mul_zero]
  · have h' : (p.1 : ℝ) - p.2 = S + 2 := by exact_mod_cast h
    have : gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) = 0 := by unfold gridF; rw [h']; ring
    rw [this, zero_mul, Real.sqrt_zero, mul_zero]
  · have h' : (p.1 : ℝ) + p.2 = S := by exact_mod_cast h
    have : gridG (S / 2) ((p.1 + p.2) / 2) = 0 := by unfold gridG; rw [h']; ring
    rw [this, mul_zero, Real.sqrt_zero, mul_zero]

lemma gridX_pos {S a₂ a₃ : ℕ} {p : ℤ × ℤ} (h1 : (a₂ : ℤ) - a₃ < p.1) (h2 : (a₃ : ℤ) - a₂ < p.1)
    (h3 : p.1 < a₂ + a₃ + 2) (hB : 2 ≤ p.1) (h4 : -(S : ℤ) < p.1 - p.2) (h5 : p.1 - p.2 < S + 2)
    (h6 : (S : ℤ) < p.1 + p.2) : 0 < gridX S a₂ a₃ p := by
  have h4' : -(S : ℝ) < p.1 - p.2 := by exact_mod_cast h4
  have h5' : (p.1 : ℝ) - p.2 < S + 2 := by exact_mod_cast h5
  have h6' : (S : ℝ) < p.1 + p.2 := by exact_mod_cast h6
  refine mul_pos (Real.sqrt_pos.2 (pairLinkSq_pos h1 h2 h3 hB)) (Real.sqrt_pos.2 (mul_pos ?_ ?_))
  · unfold gridF
    nlinarith [mul_pos (sub_pos.2 h5') (show (0 : ℝ) < S + (p.1 - p.2) by linarith)]
  · unfold gridG
    exact mul_pos (by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]) (by linarith)

/-! ### Links and sites -/

section Sites

variable {α β : ℝ} {S a₂ a₃ a₄ a₅ : ℕ} {p q : ℤ × ℤ}

/-- Exchanging the two pairs reflects the grid in its diagonal. -/
lemma swap_mem_gridSite : p.swap ∈ gridSite S a₄ a₅ a₂ a₃ ↔ p ∈ gridSite S a₂ a₃ a₄ a₅ := by
  rw [mem_gridSite, mem_gridSite]
  simp only [Prod.fst_swap, Prod.snd_swap]
  constructor <;> intro h <;> omega

/-- An `X`-link with exactly one end in the grid vanishes. -/
lemma gridX_eq_zero_of_mem_xor
    (h : ¬(p ∈ gridSite S a₂ a₃ a₄ a₅ ↔ (p.1 - 2, p.2) ∈ gridSite S a₂ a₃ a₄ a₅)) :
    gridX S a₂ a₃ p = 0 := by
  rw [mem_gridSite, mem_gridSite] at h
  exact gridX_eq_zero (by omega)

/-- A `D`-link with exactly one end in the grid vanishes. -/
lemma gridD_eq_zero_of_mem_xor
    (h : ¬(p ∈ gridSite S a₂ a₃ a₄ a₅ ↔ (p.1, p.2 - 2) ∈ gridSite S a₂ a₃ a₄ a₅)) :
    gridD S a₄ a₅ p = 0 := by
  rw [gridD_eq_gridX_swap]
  refine gridX_eq_zero_of_mem_xor (a₄ := a₂) (a₅ := a₃) ?_
  rwa [swap_mem_gridSite, show (p.swap.1 - 2, p.swap.2) = (p.1, p.2 - 2).swap from rfl,
    swap_mem_gridSite]

/-- An `X`-link between two sites is positive. -/
lemma gridX_pos_of_mem (hp : p ∈ gridSite S a₂ a₃ a₄ a₅)
    (hq : (p.1 - 2, p.2) ∈ gridSite S a₂ a₃ a₄ a₅) : 0 < gridX S a₂ a₃ p := by
  rw [mem_gridSite] at hp hq
  exact gridX_pos (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

/-- A `D`-link between two sites is positive. -/
lemma gridD_pos_of_mem (hp : p ∈ gridSite S a₂ a₃ a₄ a₅)
    (hq : (p.1, p.2 - 2) ∈ gridSite S a₂ a₃ a₄ a₅) : 0 < gridD S a₄ a₅ p := by
  rw [gridD_eq_gridX_swap]
  exact gridX_pos_of_mem (a₄ := a₂) (a₅ := a₃) (swap_mem_gridSite.2 hp)
    (by rw [show (p.swap.1 - 2, p.swap.2) = (p.1, p.2 - 2).swap from rfl]
        exact swap_mem_gridSite.2 hq)

/-- No link joins a site to a point outside the grid: the Stark links vanish at the ends of the
pair ranges, `F` on the walls `d = ± s` and `G` on the corner line `u = s`. -/
lemma gridEntry_closed (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) (hq : q ∉ gridSite S a₂ a₃ a₄ a₅) :
    gridEntry α β S a₂ a₃ a₄ a₅ p q = 0 := by
  unfold gridEntry linkKernel
  split_ifs with h1 h2 h3 h4 <;> beta_reduce
  · have hpq : (q.1 - 2, q.2) = p := Prod.ext (by simp; omega) (by simp; omega)
    rw [gridX_eq_zero_of_mem_xor (a₄ := a₄) (a₅ := a₅) (by rw [hpq]; tauto), mul_zero]
  · have hpq : (p.1 - 2, p.2) = q := Prod.ext (by simp; omega) (by simp; omega)
    rw [gridX_eq_zero_of_mem_xor (a₄ := a₄) (a₅ := a₅) (by rw [hpq]; tauto), mul_zero]
  · have hpq : (q.1, q.2 - 2) = p := Prod.ext (by simp; omega) (by simp; omega)
    rw [gridD_eq_zero_of_mem_xor (a₂ := a₂) (a₃ := a₃) (by rw [hpq]; tauto), mul_zero]
  · have hpq : (p.1, p.2 - 2) = q := Prod.ext (by simp; omega) (by simp; omega)
    rw [gridD_eq_zero_of_mem_xor (a₂ := a₂) (a₃ := a₃) (by rw [hpq]; tauto), mul_zero]
  · rfl

/-- The operator of the grid on functions on the lattice. -/
noncomputable def gridOp (α β : ℝ) (S a₂ a₃ a₄ a₅ : ℕ) : (ℤ × ℤ → ℝ) → ℤ × ℤ → ℝ :=
  linkOp (fun p => |α| * gridX S a₂ a₃ p) (fun p => |β| * gridD S a₄ a₅ p)

lemma gridOp_apply (v : ℤ × ℤ → ℝ) (p : ℤ × ℤ) :
    gridOp α β S a₂ a₃ a₄ a₅ v p =
      |α| * gridX S a₂ a₃ (p.1 + 2, p.2) * v (p.1 + 2, p.2) +
        |α| * gridX S a₂ a₃ p * v (p.1 - 2, p.2) +
        |β| * gridD S a₄ a₅ (p.1, p.2 + 2) * v (p.1, p.2 + 2) +
        |β| * gridD S a₄ a₅ p * v (p.1, p.2 - 2) := rfl

/-- The grid matrix is real symmetric. -/
theorem gridMatrix_isHermitian : (gridMatrix α β S a₂ a₃ a₄ a₅).IsHermitian :=
  Matrix.IsHermitian.ext fun p q => by
    simp only [gridMatrix, gridEntry, star_trivial]
    exact linkKernel_symm _ _

/-- The grid matrix is entrywise nonnegative. -/
theorem gridMatrix_nonneg (p q : gridSite S a₂ a₃ a₄ a₅) :
    0 ≤ gridMatrix α β S a₂ a₃ a₄ a₅ p q := by
  have hx : ∀ r, 0 ≤ |α| * gridX S a₂ a₃ r := fun r =>
    mul_nonneg (abs_nonneg _) (gridX_nonneg _ _ _ _)
  have hy : ∀ r, 0 ≤ |β| * gridD S a₄ a₅ r := fun r => by
    rw [gridD_eq_gridX_swap]; exact mul_nonneg (abs_nonneg _) (gridX_nonneg _ _ _ _)
  simp only [gridMatrix, gridEntry, linkKernel]
  split_ifs <;> first | exact hx _ | exact hy _ | exact le_rfl

/-- The colour of a site: the parity of `u - s`. -/
def gridColour (S : ℕ) (p : ℤ × ℤ) : Bool := decide ((p.1 + p.2 - S) / 2 % 2 = 0)

/-- **Proposition 4.4**, last clause: every link joins the two colours, so the matrix is
bipartite. -/
theorem gridMatrix_eq_zero_of_colour (p q : gridSite S a₂ a₃ a₄ a₅)
    (h : gridColour S p = gridColour S q) : gridMatrix α β S a₂ a₃ a₄ a₅ p q = 0 := by
  simp only [gridColour, decide_eq_decide] at h
  unfold gridMatrix gridEntry
  exact linkKernel_eq_zero_of_colour (S : ℤ) (by omega)

/-- The grid matrix acts on a vector as `gridOp` acts on its extension by zero. -/
lemma gridMatrix_mulVec (w : gridSite S a₂ a₃ a₄ a₅ → ℝ) (p : gridSite S a₂ a₃ a₄ a₅) :
    (gridMatrix α β S a₂ a₃ a₄ a₅ *ᵥ w) p = gridOp α β S a₂ a₃ a₄ a₅
      (fun q => if h : q ∈ gridSite S a₂ a₃ a₄ a₅ then w ⟨q, h⟩ else 0) p := by
  rw [gridOp, ← sum_linkKernel_mul (fun _ hq => gridEntry_closed p.2 hq),
    ← Finset.sum_coe_sort]
  refine sum_congr rfl fun r _ => ?_
  simp [gridMatrix, gridEntry]

/-- The eigenvalues of the grid matrix are those of `gridOp` on the functions on the lattice that
vanish outside the grid. -/
theorem hasEigenvalue_gridMatrix_iff {μ : ℝ} :
    HasEigenvalue (toLin' (gridMatrix α β S a₂ a₃ a₄ a₅)) μ ↔
      ∃ v : ℤ × ℤ → ℝ, (∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → v p = 0) ∧ (∃ p, v p ≠ 0) ∧
        ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, gridOp α β S a₂ a₃ a₄ a₅ v p = μ * v p := by
  rw [hasEigenvalue_iff_mulVec]
  constructor
  · rintro ⟨w, hw0, hw⟩
    refine ⟨fun q => if h : q ∈ gridSite S a₂ a₃ a₄ a₅ then w ⟨q, h⟩ else 0,
      fun p hp => by simp [hp], ?_, fun p hp => ?_⟩
    · obtain ⟨r, hr⟩ := Function.ne_iff.1 hw0
      exact ⟨r, by simpa using hr⟩
    · rw [← gridMatrix_mulVec w ⟨p, hp⟩, hw]
      simp [hp]
  · rintro ⟨v, hv, ⟨p, hp⟩, hop⟩
    have hext : (fun q => if h : q ∈ gridSite S a₂ a₃ a₄ a₅ then
        (fun r : gridSite S a₂ a₃ a₄ a₅ => v r) ⟨q, h⟩ else 0) = v := by
      funext q
      by_cases h : q ∈ gridSite S a₂ a₃ a₄ a₅
      · simp [h]
      · simp [h, hv q h]
    refine ⟨fun r => v r, fun h0 => hp ?_, ?_⟩
    · by_contra hne
      exact hne (hv p fun hmem => hp (congrFun h0 ⟨p, hmem⟩))
    · funext r
      rw [gridMatrix_mulVec, hext, hop r r.2]
      rfl

end Sites

/-! ### The four links at a point -/

section Links

variable {S a₂ a₃ a₄ a₅ : ℕ} {p : ℤ × ℤ}

lemma gridX_right (S a₂ a₃ : ℕ) (p : ℤ × ℤ) :
    gridX S a₂ a₃ (p.1 + 2, p.2) = √(pairLinkSq a₂ a₃ (p.1 / 2 + 1)) *
      √(gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2 + 1)) := by
  unfold gridX; dsimp only; push_cast; ring_nf

lemma gridX_up_right (S a₂ a₃ : ℕ) (p : ℤ × ℤ) :
    gridX S a₂ a₃ (p.1 + 2, p.2 + 2) = √(pairLinkSq a₂ a₃ (p.1 / 2 + 1)) *
      √(gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2 + 2)) := by
  unfold gridX; dsimp only; push_cast; ring_nf

lemma gridD_up (S a₄ a₅ : ℕ) (p : ℤ × ℤ) :
    gridD S a₄ a₅ (p.1, p.2 + 2) = √(pairLinkSq a₄ a₅ (p.2 / 2 + 1)) *
      √(gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2 + 1)) := by
  unfold gridD; dsimp only; push_cast; ring_nf

lemma gridD_up_right (S a₄ a₅ : ℕ) (p : ℤ × ℤ) :
    gridD S a₄ a₅ (p.1 + 2, p.2 + 2) = √(pairLinkSq a₄ a₅ (p.2 / 2 + 1)) *
      √(gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2 + 2)) := by
  unfold gridD; dsimp only; push_cast; ring_nf

/-- The plaquette relation: around a unit square with lower corner `t`, the two products of links
contain the same Stark and `G` factors and differ only in `F(d + 1/2)` against `F(d - 1/2)`. -/
lemma gridX_mul_gridD_plaquette (S a₂ a₃ a₄ a₅ : ℕ) {t : ℤ × ℤ} (h1 : -(S : ℤ) ≤ t.1 - t.2)
    (h2 : t.1 - t.2 ≤ S) :
    gridX S a₂ a₃ (t.1 + 2, t.2) * gridD S a₄ a₅ (t.1 + 2, t.2 + 2) *
        gridF (S / 2) ((t.1 - t.2) / 2 - 1 / 2) =
      gridD S a₄ a₅ (t.1, t.2 + 2) * gridX S a₂ a₃ (t.1 + 2, t.2 + 2) *
        gridF (S / 2) ((t.1 - t.2) / 2 + 1 / 2) := by
  have h1' : -(S : ℝ) ≤ t.1 - t.2 := by exact_mod_cast h1
  have h2' : (t.1 : ℝ) - t.2 ≤ S := by exact_mod_cast h2
  have hm : 0 ≤ gridF (S / 2) ((t.1 - t.2) / 2 - 1 / 2) := by unfold gridF; nlinarith
  have hp : 0 ≤ gridF (S / 2) ((t.1 - t.2) / 2 + 1 / 2) := by unfold gridF; nlinarith
  rw [gridX_right, gridD_up_right, gridD_up, gridX_up_right, Real.sqrt_mul hp, Real.sqrt_mul hp,
    Real.sqrt_mul hm, Real.sqrt_mul hm]
  linear_combination
    (√(pairLinkSq a₂ a₃ (t.1 / 2 + 1)) * √(pairLinkSq a₄ a₅ (t.2 / 2 + 1)) *
      √(gridG (S / 2) ((t.1 + t.2) / 2 + 1)) * √(gridG (S / 2) ((t.1 + t.2) / 2 + 2))) *
    (gridF (S / 2) ((t.1 - t.2) / 2 - 1 / 2) * Real.mul_self_sqrt hp -
      gridF (S / 2) ((t.1 - t.2) / 2 + 1 / 2) * Real.mul_self_sqrt hm)

/-- The three factors under the roots of a `D`-link are nonnegative when the labels of its
upper end are in the closed ranges. -/
lemma gridD_factors_nonneg {S a₄ a₅ : ℕ} {p : ℤ × ℤ} (h1 : (a₄ : ℤ) - a₅ ≤ p.2)
    (h2 : (a₅ : ℤ) - a₄ ≤ p.2) (h3 : p.2 ≤ a₄ + a₅ + 2) (h4 : -(S : ℤ) ≤ p.2 - p.1)
    (h5 : p.2 - p.1 ≤ S + 2) (h6 : (S : ℤ) ≤ p.1 + p.2) :
    0 ≤ pairLinkSq a₄ a₅ (p.2 / 2) ∧ 0 ≤ gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) ∧
      0 ≤ gridG (S / 2) ((p.1 + p.2) / 2) := by
  have h4' : -(S : ℝ) ≤ p.2 - p.1 := by exact_mod_cast h4
  have h5' : (p.2 : ℝ) - p.1 ≤ S + 2 := by exact_mod_cast h5
  have h6' : (S : ℝ) ≤ p.1 + p.2 := by exact_mod_cast h6
  refine ⟨pairLinkSq_nonneg h1 h2 h3, ?_, ?_⟩
  · unfold gridF
    nlinarith [mul_nonneg (sub_nonneg.2 h5') (show (0 : ℝ) ≤ S + (p.2 - p.1) by linarith)]
  · unfold gridG
    exact mul_nonneg (by linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]) (by linarith)

/-- The squares of the four links at a site, in the paper's form `h² F G`. -/
lemma gridLinks_sq (hp : p ∈ gridSite S a₂ a₃ a₄ a₅) :
    gridX S a₂ a₃ p ^ 2 = pairLinkSq a₂ a₃ (p.1 / 2) *
      (gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2)) ∧
    gridX S a₂ a₃ (p.1 + 2, p.2) ^ 2 = pairLinkSq a₂ a₃ (p.1 / 2 + 1) *
      (gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2 + 1)) ∧
    gridD S a₄ a₅ p ^ 2 = pairLinkSq a₄ a₅ (p.2 / 2) *
      (gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2)) ∧
    gridD S a₄ a₅ (p.1, p.2 + 2) ^ 2 = pairLinkSq a₄ a₅ (p.2 / 2 + 1) *
      (gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2 + 1)) := by
  rw [mem_gridSite] at hp
  have key : ∀ h FG : ℝ, 0 ≤ h → 0 ≤ FG → (√h * √FG) ^ 2 = h * FG := fun h FG hh hFG => by
    rw [mul_pow, Real.sq_sqrt hh, Real.sq_sqrt hFG]
  obtain ⟨x1, x2, x3⟩ := gridX_factors_nonneg (S := S) (a₂ := a₂) (a₃ := a₃) (p := p)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x4, x5, x6⟩ := gridX_factors_nonneg (S := S) (a₂ := a₂) (a₃ := a₃) (p := (p.1 + 2, p.2))
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)
  obtain ⟨d1, d2, d3⟩ := gridD_factors_nonneg (S := S) (a₄ := a₄) (a₅ := a₅) (p := p)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  obtain ⟨d4, d5, d6⟩ := gridD_factors_nonneg (S := S) (a₄ := a₄) (a₅ := a₅) (p := (p.1, p.2 + 2))
    (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega) (by dsimp only; omega)
    (by dsimp only; omega) (by dsimp only; omega)
  refine ⟨key _ _ x1 (mul_nonneg x2 x3), ?_, key _ _ d1 (mul_nonneg d2 d3), ?_⟩
  · rw [gridX_right]
    refine key _ _ ?_ (mul_nonneg ?_ ?_)
    · convert x4 using 2; push_cast; ring
    · convert x5 using 2; push_cast; ring
    · convert x6 using 2; push_cast; ring
  · rw [gridD_up]
    refine key _ _ ?_ (mul_nonneg ?_ ?_)
    · convert d4 using 2; push_cast; ring
    · convert d5 using 2; push_cast; ring
    · convert d6 using 2; push_cast; ring

end Links

/-! ### Diagonals and blocks -/

/-- The sites on the diagonal `2b - 2c = δ`. -/
def gridDiag (S a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) : Finset (ℤ × ℤ) :=
  {p ∈ gridSite S a₂ a₃ a₄ a₅ | p.1 - p.2 = δ}

/-- The block of a kernel on the lattice from the column diagonal `δ` to the row diagonal `ρ`. -/
def gridBlock (K : ℤ × ℤ → ℤ × ℤ → ℝ) (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) :
    Matrix (gridDiag S a₂ a₃ a₄ a₅ ρ) (gridDiag S a₂ a₃ a₄ a₅ δ) ℝ := fun r p => K r p

/-- The kernel of `T = J₁·(J₂×J₃ + J₄×J₅)` on the grid: the links `h₁(b) √(F G) / 4` and
`h₂(c) √(F G) / 4`. -/
noncomputable def tEntry (S a₂ a₃ a₄ a₅ : ℕ) : ℤ × ℤ → ℤ × ℤ → ℝ :=
  linkKernel (fun p => gridX S a₂ a₃ p / 4) (fun p => gridD S a₄ a₅ p / 4)

lemma tEntry_eq_gridEntry (S a₂ a₃ a₄ a₅ : ℕ) :
    tEntry S a₂ a₃ a₄ a₅ = gridEntry (1 / 4) (1 / 4) S a₂ a₃ a₄ a₅ := by
  unfold tEntry gridEntry
  congr 1 <;> funext p <;> rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)] <;> ring

/-- `Z(δ, ρ)`: the block of `T` from the column diagonal `δ` to the row diagonal `ρ`. -/
noncomputable def zBlock (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) :
    Matrix (gridDiag S a₂ a₃ a₄ a₅ ρ) (gridDiag S a₂ a₃ a₄ a₅ δ) ℝ :=
  gridBlock (tEntry S a₂ a₃ a₄ a₅) S a₂ a₃ a₄ a₅ δ ρ

/-- `Λ` of Lemma F.1 at the column `(b, c)`. -/
noncomputable def zLambda (S a₂ a₃ a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  1 / 16 * gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) *
    (gridG (S / 2) ((p.1 + p.2) / 2 + 1) *
        (pairLinkSq a₂ a₃ (p.1 / 2 + 1) - pairLinkSq a₄ a₅ (p.2 / 2 + 1)) -
      gridG (S / 2) ((p.1 + p.2) / 2) * (pairLinkSq a₂ a₃ (p.1 / 2) - pairLinkSq a₄ a₅ (p.2 / 2)))

/-- **Lemma F.1**, second part, and the identity of **Proposition 6.13**. For a column diagonal
`δ` other than the wall `d = -s`, with `D = Z(δ, δ - 1)`, `N = Z(δ, δ + 1)` and
`r_δ = F(δ + 1/2) / F(δ - 1/2)`: `Nᵀ N - r_δ Dᵀ D = diag Λ`. The diagonals are doubled here, so
the neighbours of `δ` are `δ ± 2`. In Proposition 6.13, `δ = d_k - 1`, `N = N_k`, `D = D_{k-1}`.
This is an identity of the explicit matrices of Proposition 4.4. -/
theorem zBlock_gram_sub (S a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) (hδ : δ ≠ -(S : ℤ)) :
    (zBlock S a₂ a₃ a₄ a₅ δ (δ + 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ + 2) -
      (gridF (S / 2) (δ / 2 + 1 / 2) / gridF (S / 2) (δ / 2 - 1 / 2)) •
        ((zBlock S a₂ a₃ a₄ a₅ δ (δ - 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ - 2)) =
      Matrix.diagonal fun p : gridDiag S a₂ a₃ a₄ a₅ δ => zLambda S a₂ a₃ a₄ a₅ p := by
  ext ⟨p, hp⟩ ⟨q, hq⟩
  obtain ⟨hpS, hpδ⟩ := mem_filter.1 hp
  obtain ⟨hqS, hqδ⟩ := mem_filter.1 hq
  have hp' := mem_gridSite.1 hpS
  have h1 : -(S : ℝ) < p.1 - p.2 := by exact_mod_cast (show -(S : ℤ) < p.1 - p.2 by omega)
  have h2 : (p.1 : ℝ) - p.2 ≤ S := by exact_mod_cast (show p.1 - p.2 ≤ S by omega)
  have hF : 0 < gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) := by unfold gridF; nlinarith
  have hδ' : (δ : ℝ) = p.1 - p.2 := by rw [← hpδ]; push_cast; ring
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply,
    zBlock, gridBlock, smul_eq_mul, Matrix.diagonal_apply, Subtype.mk.injEq]
  rw [Finset.sum_coe_sort (gridDiag S a₂ a₃ a₄ a₅ (δ + 2))
      (fun r => tEntry S a₂ a₃ a₄ a₅ r p * tEntry S a₂ a₃ a₄ a₅ r q),
    Finset.sum_coe_sort (gridDiag S a₂ a₃ a₄ a₅ (δ - 2))
      (fun r => tEntry S a₂ a₃ a₄ a₅ r p * tEntry S a₂ a₃ a₄ a₅ r q), hδ']
  unfold gridDiag tEntry
  rw [← hpδ, gram_sub_gram (fun r hr => ?_) (hqδ.trans hpδ.symm) _ fun t ht => ?_]
  · by_cases hpq : p = q
    · subst hpq
      obtain ⟨e1, e2, e3, e4⟩ := gridLinks_sq hpS
      rw [ite_eq_left rfl, ite_eq_left rfl, div_pow, div_pow, div_pow, div_pow, e1, e2, e3, e4,
        zLambda]
      have hF' := hF.ne'
      generalize gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) = Fm at hF' ⊢
      field_simp
      ring
    · rw [ite_eq_right (Ne.symm hpq), ite_eq_right hpq]
  · have := gridEntry_closed (α := 1 / 4) (β := 1 / 4) hpS hr
    rwa [← tEntry_eq_gridEntry] at this
  · have ht' : (t.1 : ℝ) - t.2 = p.1 - p.2 := by exact_mod_cast ht
    have := gridX_mul_gridD_plaquette S a₂ a₃ a₄ a₅ (t := t) (by omega) (by omega)
    rw [ht'] at this
    have key : gridX S a₂ a₃ (t.1 + 2, t.2) * gridD S a₄ a₅ (t.1 + 2, t.2 + 2) =
        gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) / gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) *
          (gridD S a₄ a₅ (t.1, t.2 + 2) * gridX S a₂ a₃ (t.1 + 2, t.2 + 2)) := by
      rw [div_mul_eq_mul_div, eq_div_iff hF.ne']
      linear_combination this
    linear_combination (1 / 16 : ℝ) * key


end VolumeGap
