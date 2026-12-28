# The Volume Gap at Five-Valent Vertices: paper statements next to Lean statements

Each entry gives the paper's statement in short form, then the Lean statement, copied from
the source without its proof. The paper is `lqg_volume_gap.tex` at the top of this repository. `README.md` in this
folder says where the two differ.

## The matrix level: nonzero eigenvalues and `q_min`

All statements are about explicit real symmetric matrices. That such a matrix is the volume operator in a recoupling basis is not proved in this library. `GapAtLeast M g` says that every nonzero eigenvalue of `M` has modulus at least `g`. `qmin M` is the smallest nonzero eigenvalue modulus, the paper's `q_min`. `jacobi n c` is the zero-diagonal Jacobi matrix on the sites `0, …, n-1` with the links `c 1, …, c (n-1)`.

```lean
-- Basic.lean
def jacobi (n : ℕ) (c : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (j : ℕ) = i + 1 then c j else if (i : ℕ) = j + 1 then c i else 0

def GapAtLeast (M : Matrix ι ι ℝ) (g : ℝ) : Prop :=
  ∀ μ : ℝ, HasEigenvalue (toLin' M) μ → μ ≠ 0 → g ≤ |μ|

def nonzeroModuli (M : Matrix ι ι ℝ) : Set ℝ :=
  {r | ∃ μ : ℝ, HasEigenvalue (toLin' M) μ ∧ μ ≠ 0 ∧ r = |μ|}

noncomputable def qmin (M : Matrix ι ι ℝ) : ℝ := sInf (nonzeroModuli M)

def ClassBound (M : Matrix ι ι ℝ) (col : ι → Bool) (G : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → G * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2

theorem qmin_isLeast (h0 : M ≠ 0) (hM : M.IsHermitian) : IsLeast (nonzeroModuli M) (qmin M)

theorem qmin_pos (h0 : M ≠ 0) (hM : M.IsHermitian) : 0 < qmin M

theorem gapAtLeast_iff_le_qmin (h0 : M ≠ 0) (hM : M.IsHermitian) {g : ℝ} :
    GapAtLeast M g ↔ g ≤ qmin M

theorem gapAtLeast_iff_forall (hM : M.IsHermitian) {g : ℝ} (hg : 0 ≤ g) :
    GapAtLeast M g ↔ ∀ x : ι → ℝ, (∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0) →
      g ^ 2 * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2

theorem qmin_isLeast_pos (h0 : M ≠ 0) (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) :
    IsLeast {μ : ℝ | HasEigenvalue (toLin' M) μ ∧ 0 < μ} (qmin M)
```

## The two tools for a spectral gap

The paper uses them without a number. If the links join different colours of a 2-colouring, a bound `‖M x‖² ≥ g² ‖x‖²` on the vectors of one colour gives the gap `g`. A test vector `x` that is orthogonal to the kernel and has `‖M x‖ ≤ C ‖x‖` gives a nonzero eigenvalue of modulus at most `C`.

```lean
-- Basic.lean
theorem gap_of_class (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {g : ℝ} (h : ClassBound M col (g ^ 2))
    (hg : 0 ≤ g) : GapAtLeast M g

theorem le_sq_of_class (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {G : ℝ}
    (h : ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → (∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0) →
      G * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' M) μ) (h0 : μ ≠ 0) : G ≤ μ ^ 2

theorem exists_eigenvalue_of_test_vector (hM : M.IsHermitian) {x : ι → ℝ} (hx : x ≠ 0)
    (hker : ∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ i, (M *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2) :
    ∃ μ : ℝ, HasEigenvalue (toLin' M) μ ∧ μ ≠ 0 ∧ |μ| ≤ C

theorem qmin_le_of_test_vector (hM : M.IsHermitian) (hinj : Function.Injective M.mulVec)
    {x : ι → ℝ} (hx : x ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ i, (M *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2) : qmin M ≤ C

theorem jacobi_gap_of_even_class {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ y : ℕ → ℝ, (∀ i, n ≤ 2 * i → y i = 0) →
      g ^ 2 * ∑ i ∈ range ((n + 1) / 2), y i ^ 2 ≤
        ∑ i ∈ range (n / 2), (c (2 * i + 1) * y i + c (2 * i + 2) * y (i + 1)) ^ 2) :
    GapAtLeast (jacobi n c) g

theorem jacobi_gap_of_odd_class {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ z : ℕ → ℝ, z 0 = 0 → (∀ i, n < 2 * i → z i = 0) →
      g ^ 2 * ∑ i ∈ range (n / 2 + 1), z i ^ 2 ≤
        ∑ i ∈ range ((n + 1) / 2), (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2) :
    GapAtLeast (jacobi n c) g
```

## Theorem 3.1 (Sharp four-valent law)

Let `j₁ ≤ j₂ ≤ j₃ ≤ j₄` with `dim Inv ≥ 2`. Every nonzero eigenvalue `λ` of the matrix with the links (4) satisfies `λ² ≥ ¼ j₄(j₄+1)`, with equality exactly for the spins `(½, ½, j, j)`. The structure `Sorted4` holds the doubled spins. That the matrix (4) is `J₁·(J₂×J₃)` in the recoupling basis is not proved here.

```lean
-- FourValent.lean
def heron (a b k : ℝ) : ℝ := ((a + b + 1) ^ 2 - k ^ 2) * (k ^ 2 - (a - b) ^ 2)

noncomputable def fourSq (j₁ j₂ j₃ j₄ k : ℝ) : ℝ :=
  heron j₁ j₂ k * heron j₃ j₄ k / (16 * (4 * k ^ 2 - 1))

structure Sorted4 where
  /-- The doubled spin `2j₁`. -/
  a₁ : ℕ
  /-- The doubled spin `2j₂`. -/
  a₂ : ℕ
  /-- The doubled spin `2j₃`. -/
  a₃ : ℕ
  /-- The doubled spin `2j₄`. -/
  a₄ : ℕ
  pos : 1 ≤ a₁
  h₁₂ : a₁ ≤ a₂
  h₂₃ : a₂ ≤ a₃
  h₃₄ : a₃ ≤ a₄
  even : Even (a₁ + a₂ + a₃ + a₄)
  dim : 2 ≤ (a₁ + a₂ - max (a₂ - a₁) (a₄ - a₃)) / 2 + 1

def Sorted4.dim4 : ℕ := (s.a₁ + s.a₂ - max (s.a₂ - s.a₁) (s.a₄ - s.a₃)) / 2 + 1

noncomputable def Sorted4.link (i : ℕ) : ℝ := √(fourSq s.j₁ s.j₂ s.j₃ s.j₄ (s.mg + i))

noncomputable def fourMatrix (s : Sorted4) : Matrix (Fin s.dim4) (Fin s.dim4) ℝ :=
  jacobi s.dim4 s.link

theorem four_valent_law (s : Sorted4) {μ : ℝ} (hμ : HasEigenvalue (toLin' (fourMatrix s)) μ)
    (h0 : μ ≠ 0) : s.j₄ * (s.j₄ + 1) / 4 ≤ μ ^ 2

theorem four_valent_law_eq_iff (s : Sorted4) :
    (∃ μ : ℝ, HasEigenvalue (toLin' (fourMatrix s)) μ ∧ μ ≠ 0 ∧ μ ^ 2 = s.j₄ * (s.j₄ + 1) / 4)
      ↔ s.a₁ = 1 ∧ s.a₂ = 1 ∧ s.a₃ = s.a₄
```

## Definition 3.1 and Lemma 3.2 (the Stark matrix), in part

The Stark matrix `H(n, m)` has the squared links `h_L² = (n²-L²)(L²-m²)/(4L²-1)`. Of Lemma 3.2 only this is proved: for an even number of sites `‖H x‖ ≥ ‖x‖`, so every eigenvalue has modulus at least `1`. The first theorem is the certificate, which is also used for Theorem 3.1.

```lean
-- FourValent.lean
noncomputable def starkSq (n m L : ℝ) : ℝ := (n ^ 2 - L ^ 2) * (L ^ 2 - m ^ 2) / (4 * L ^ 2 - 1)

noncomputable def stark (N : ℕ) (m : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  jacobi N fun i => √(starkSq (m + N) m (m + i))

noncomputable def certA (N : ℕ) (m : ℝ) (i : ℕ) : ℝ :=
  ((if Odd i then (N : ℝ) * (N + 2 * m) else 0) - i * (2 * m + i)) / (2 * m + 2 * i + 1)

theorem stark_weighted_cert {n : ℕ} {m κ : ℝ} (hm : 0 ≤ m) (hκ : 0 ≤ κ) {c δ z : ℕ → ℝ}
    (hδ : ∀ i ≤ n, 1 ≤ δ i) (hc0 : c 0 = 0)
    (hc : ∀ i < n, c (i + 1) ^ 2
      = starkSq (m + (n + 1 : ℕ)) m (m + (i + 1 : ℕ)) * (κ * (δ i * δ (i + 1))))
    (hzn : Odd n ∨ z n = 0) (hzn1 : z (n + 1) = 0) :
    κ * ∑ i ∈ range (n + 1), δ i * z i ^ 2
      ≤ ∑ i ∈ range (n + 1), (c i * z (i - 1) + c (i + 1) * z (i + 1)) ^ 2

theorem stark_sum_sq_le {N : ℕ} (hN : Even N) {m : ℝ} (hm : 0 ≤ m) (x : Fin N → ℝ) :
    ∑ i, x i ^ 2 ≤ ∑ i, (stark N m *ᵥ x) i ^ 2
```

## Lemma 3.3 (Factorisation)

The links of the four-valent chain are `a_k = h_k w_k` with `w_k² = f(k)/16`.

```lean
-- FourValent.lean
def mult (ml A k : ℝ) : ℝ := (k ^ 2 - ml ^ 2) * (A ^ 2 - k ^ 2)

theorem Sorted4.fourSq_eq (k : ℝ) :
    fourSq s.j₁ s.j₂ s.j₃ s.j₄ k
      = starkSq (s.j₁ + s.j₂ + 1) s.mg k * (mult s.ml (s.j₃ + s.j₄ + 1) k / 16)
```

## Lemma 3.4 (Site scaling)

`J(cg) = S J(c) S` with `S = diag √γ_i`, and `λ(cg) ≥ √(min_odd γ · min_even γ) λ(c)` for the smallest positive eigenvalues. The sites are numbered from `0`.

```lean
-- Basic.lean
theorem jacobi_site_scaling {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) (c : ℕ → ℝ) :
    jacobi n (fun k => c k * g k) =
      diagonal (fun i : Fin n => √(γ i)) * jacobi n c * diagonal fun i : Fin n => √(γ i)

theorem site_scaling {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAγ : ∀ k, k < n → Odd k → A ≤ γ k) (hBγ : ∀ k, k < n → Even k → B ≤ γ k) {q : ℝ}
    (h : GapAtLeast (jacobi n c) q) :
    GapAtLeast (jacobi n fun k => c k * g k) (√(A * B) * q)

theorem site_scaling_qmin {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAγ : ∀ k, k < n → Odd k → A ≤ γ k) (hBγ : ∀ k, k < n → Even k → B ≤ γ k) (hn : 2 ≤ n)
    (hc : c 1 ≠ 0) : √(A * B) * qmin (jacobi n c) ≤ qmin (jacobi n fun k => c k * g k)
```

## Lemma 3.5 (The multiplier)

The properties (F) with its equality case, (C) log-concavity and unimodality, (C0), (C2) and (C3) of the multiplier `f`. In (C3) the inequality is proved to be strict.

```lean
-- FourValent.lean
noncomputable def Sorted4.f (i : ℕ) : ℝ := mult s.ml (s.j₃ + s.j₄ + 1) (s.mg + i)

theorem Sorted4.multiplier_F : (2 * s.j₄ + 1) ^ 2 - 1 ≤ s.f 1

theorem Sorted4.multiplier_F_eq_iff : (2 * s.j₄ + 1) ^ 2 - 1 = s.f 1 ↔ s.a₁ = s.a₂ ∧ s.a₃ = s.a₄

theorem Sorted4.multiplier_logConcave {i : ℕ} (hi : 1 ≤ i) (hiN : i + 2 < s.dim4) :
    s.f i * s.f (i + 2) ≤ s.f (i + 1) ^ 2

theorem Sorted4.multiplier_unimodal {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    min (s.f i) (s.f k) ≤ s.f j

theorem Sorted4.multiplier_C0 (h : 3 ≤ s.dim4) : s.f 1 < s.f 2

theorem Sorted4.multiplier_C2 (h : 4 ≤ s.dim4) : s.f 2 < s.f (s.dim4 - 1)

theorem Sorted4.multiplier_C3 (h : 4 ≤ s.dim4) : s.f (s.dim4 - 2) * s.f 2 < s.f (s.dim4 - 1) ^ 2
```

## Proposition 4.4 (The grid), the matrix, and equation (7)

The matrix on the sites `(b, c)` with the links `|α| h₁(b) √(F(d-½)G(u))` and `|β| h₂(c) √(F(d+½)G(u))` is a definition here. It is real symmetric, entrywise nonnegative and bipartite. That it is `iA_{α,β}` in the recoupling basis, up to a diagonal gauge, is not proved. All labels are doubled.

```lean
-- Grid.lean
noncomputable def gridF (s x : ℝ) : ℝ := (s + 1 / 2) ^ 2 - x ^ 2

def gridG (s u : ℝ) : ℝ := (u + s + 1) * (u - s)

def gridP (b s c : ℝ) : ℝ := ((s + c + 1) ^ 2 - b ^ 2) * (b ^ 2 - (s - c) ^ 2)

theorem gridP_eq (s b c : ℝ) : gridP b s c = gridF s (b - c - 1 / 2) * gridG s (b + c)

theorem gridP_eq' (s b c : ℝ) : gridP c s b = gridF s (b - c + 1 / 2) * gridG s (b + c)

noncomputable def pairLinkSq (a b : ℕ) (L : ℝ) : ℝ :=
  ((((a : ℝ) + b) / 2 + 1) ^ 2 - L ^ 2) * (L ^ 2 - (((a : ℝ) - b) / 2) ^ 2) / (4 * L ^ 2 - 1)

noncomputable def gridX (S a₂ a₃ : ℕ) (p : ℤ × ℤ) : ℝ :=
  √(pairLinkSq a₂ a₃ (p.1 / 2)) *
    √(gridF (S / 2) ((p.1 - p.2) / 2 - 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2))

noncomputable def gridD (S a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  √(pairLinkSq a₄ a₅ (p.2 / 2)) *
    √(gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) * gridG (S / 2) ((p.1 + p.2) / 2))

def gridSite (S a₂ a₃ a₄ a₅ : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (0 : ℤ) (a₂ + a₃) ×ˢ Icc (0 : ℤ) (a₄ + a₅)).filter fun p =>
    ((a₂ : ℤ) - a₃ ≤ p.1 ∧ (a₃ : ℤ) - a₂ ≤ p.1 ∧ (p.1 - a₂ - a₃) % 2 = 0) ∧
    ((a₄ : ℤ) - a₅ ≤ p.2 ∧ (a₅ : ℤ) - a₄ ≤ p.2 ∧ (p.2 - a₄ - a₅) % 2 = 0) ∧
    p.1 - p.2 ≤ S ∧ p.2 - p.1 ≤ S ∧ (S : ℤ) ≤ p.1 + p.2 ∧ (p.1 + p.2 - S) % 2 = 0

noncomputable def gridEntry (α β : ℝ) (S a₂ a₃ a₄ a₅ : ℕ) : ℤ × ℤ → ℤ × ℤ → ℝ :=
  linkKernel (fun p => |α| * gridX S a₂ a₃ p) (fun p => |β| * gridD S a₄ a₅ p)

noncomputable def gridMatrix (α β : ℝ) (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℝ :=
  fun p q => gridEntry α β S a₂ a₃ a₄ a₅ p q

theorem gridMatrix_isHermitian : (gridMatrix α β S a₂ a₃ a₄ a₅).IsHermitian

theorem gridMatrix_nonneg (p q : gridSite S a₂ a₃ a₄ a₅) :
    0 ≤ gridMatrix α β S a₂ a₃ a₄ a₅ p q

theorem gridMatrix_eq_zero_of_colour (p q : gridSite S a₂ a₃ a₄ a₅)
    (h : gridColour S p = gridColour S q) : gridMatrix α β S a₂ a₃ a₄ a₅ p q = 0

theorem hasEigenvalue_gridMatrix_iff {μ : ℝ} :
    HasEigenvalue (toLin' (gridMatrix α β S a₂ a₃ a₄ a₅)) μ ↔
      ∃ v : ℤ × ℤ → ℝ, (∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → v p = 0) ∧ (∃ p, v p ≠ 0) ∧
        ∀ p ∈ gridSite S a₂ a₃ a₄ a₅, gridOp α β S a₂ a₃ a₄ a₅ v p = μ * v p
```

## Lemma 5.1 (Even chains), first claim

A zero-diagonal Jacobi matrix with an even number of sites and nonzero odd-numbered links has trivial kernel.

```lean
-- Basic.lean
theorem injective_jacobi_even (hn : Even n) (hc : ∀ k, k < n → Odd k → c k ≠ 0) :
    Function.Injective (jacobi n c).mulVec
```

## Theorem 5.4 = Theorem 1.3 (One triple product)

For `t = 0` every nonzero eigenvalue satisfies `q ≥ 2√3`, with equality exactly for `j₁ = j₂ = j₃ = ½` and `|j₄ - j₅| = ½`. The theorems are about the blocks of `J₁·(J₂×J₃)` for the total spin of the first three edges. That the invariant space splits into these blocks is not proved here.

```lean
-- FourValent.lean
def IsTripleBlock (a₁ a₂ a₃ a₄ a₅ : ℕ) (s : Sorted4) : Prop :=
  ∃ c : ℕ, max a₄ a₅ - min a₄ a₅ ≤ c ∧ c ≤ a₄ + a₅ ∧ Even (a₄ + a₅ + c) ∧
    ({s.a₁, s.a₂, s.a₃, s.a₄} : Multiset ℕ) = {a₁, a₂, a₃, c}

theorem one_product_gap (s : Sorted4) : GapAtLeast ((8 : ℝ) • fourMatrix s) (2 * √3)

theorem one_product_gap_eq_iff (a₁ a₂ a₃ a₄ a₅ : ℕ) :
    (∃ s, IsTripleBlock a₁ a₂ a₃ a₄ a₅ s ∧
        ∃ μ : ℝ, HasEigenvalue (toLin' ((8 : ℝ) • fourMatrix s)) μ ∧ μ ≠ 0 ∧ |μ| = 2 * √3)
      ↔ a₁ = 1 ∧ a₂ = 1 ∧ a₃ = 1 ∧ (a₄ = a₅ + 1 ∨ a₅ = a₄ + 1)
```

## Lemma 6.3 (Scaling with kernels), for eigenvalues

If `θ² ≥ A` on one colour and `θ² ≥ B` on the other, the matrix `(θ_i M_ij θ_j)` keeps the gap of `M` up to the factor `√(AB)`. Kernels are allowed.

```lean
-- Basic.lean
theorem ClassBound.scale {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0)
    {θ : ι → ℝ} {A B G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hθA : ∀ i, col i = true → A ≤ θ i ^ 2) (hθB : ∀ i, col i = false → B ≤ θ i ^ 2)
    (h : ClassBound M col G) : ClassBound (diagonal θ * M * diagonal θ) col (A * B * G)

theorem GapAtLeast.scale (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {θ : ι → ℝ} {A B g : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hθA : ∀ i, col i = true → A ≤ θ i ^ 2) (hθB : ∀ i, col i = false → B ≤ θ i ^ 2)
    (h : GapAtLeast M g) : GapAtLeast (diagonal θ * M * diagonal θ) (√(A * B) * g)
```

## Lemma F.1, second part, and the identity of Proposition 6.13

For a column diagonal `δ` other than the wall `d = -s`, with `D = Z(δ, δ-1)`, `N = Z(δ, δ+1)` and `r_δ = F(δ+½)/F(δ-½)`: `NᵀN - r_δ DᵀD = diag Λ`. The rest of Proposition 6.13, on the structure of the zigzags, is not proved.

```lean
-- Grid.lean
noncomputable def tEntry (S a₂ a₃ a₄ a₅ : ℕ) : ℤ × ℤ → ℤ × ℤ → ℝ :=
  linkKernel (fun p => gridX S a₂ a₃ p / 4) (fun p => gridD S a₄ a₅ p / 4)

noncomputable def zBlock (S a₂ a₃ a₄ a₅ : ℕ) (δ ρ : ℤ) :
    Matrix (gridDiag S a₂ a₃ a₄ a₅ ρ) (gridDiag S a₂ a₃ a₄ a₅ δ) ℝ :=
  gridBlock (tEntry S a₂ a₃ a₄ a₅) S a₂ a₃ a₄ a₅ δ ρ

noncomputable def zLambda (S a₂ a₃ a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  1 / 16 * gridF (S / 2) ((p.1 - p.2) / 2 + 1 / 2) *
    (gridG (S / 2) ((p.1 + p.2) / 2 + 1) *
        (pairLinkSq a₂ a₃ (p.1 / 2 + 1) - pairLinkSq a₄ a₅ (p.2 / 2 + 1)) -
      gridG (S / 2) ((p.1 + p.2) / 2) * (pairLinkSq a₂ a₃ (p.1 / 2) - pairLinkSq a₄ a₅ (p.2 / 2)))

theorem zBlock_gram_sub (S a₂ a₃ a₄ a₅ : ℕ) (δ : ℤ) (hδ : δ ≠ -(S : ℤ)) :
    (zBlock S a₂ a₃ a₄ a₅ δ (δ + 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ + 2) -
      (gridF (S / 2) (δ / 2 + 1 / 2) / gridF (S / 2) (δ / 2 - 1 / 2)) •
        ((zBlock S a₂ a₃ a₄ a₅ δ (δ - 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ - 2)) =
      Matrix.diagonal fun p : gridDiag S a₂ a₃ a₄ a₅ δ => zLambda S a₂ a₃ a₄ a₅ p
```
