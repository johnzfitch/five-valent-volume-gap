/-
"The Volume Gap at Five-Valent Vertices": the shared definitions and the three tools behind every
spectral statement of the paper, with Lemma 3.4 (site scaling), the first claim of Lemma 5.1 (an
even chain with positive links is invertible) and the eigenvalue form of Lemma 6.3 (scaling with
kernels).

Everything in this file is at the matrix level: the statements are about explicit real symmetric
matrices, such as the zero-diagonal Jacobi matrix `jacobi n c` on the sites `0, …, n - 1`. Nothing
here says that such a matrix is the volume operator in a recoupling basis.

* `GapAtLeast M g`: every nonzero eigenvalue of `M` has modulus at least `g`; `qmin M` is the
  smallest nonzero eigenvalue modulus, the paper's `q_min` (`qmin_isLeast`).
* T1, `gap_of_class`: for a symmetric matrix with a 2-colouring whose links join different
  colours, a bound `‖M x‖² ≥ g² ‖x‖²` on the vectors of one colour gives `GapAtLeast M g`.
* T2, `exists_eigenvalue_of_test_vector` and `qmin_le_of_test_vector`: a vector `x` with
  `‖M x‖ ≤ C ‖x‖` gives a nonzero eigenvalue of modulus at most `C`.
* T3, `GapAtLeast.scale` and `ClassBound.scale`: the matrix `(θ i * M i j * θ j)` keeps the gap
  up to the factor `√(min θ² over one colour * min θ² over the other colour)`.

The proofs use the spectral theorem once (`exists_eigenbasis`); a nonzero eigenvalue is reduced
to an eigenvector of `M²` carried by one colour (`exists_class_vector`). For chains the tools are
restated for sequences `ℕ → ℝ` (`jacobi_gap_of_even_class`, `jacobi_gap_of_odd_class`).
-/
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace VolumeGap

open Matrix Finset Module.End

/-! ### Definitions -/

/-- The zero-diagonal Jacobi matrix on the `n` sites `0, …, n - 1`: `c k` is the link between
the sites `k - 1` and `k`, for `1 ≤ k ≤ n - 1`. The values `c 0` and `c k` for `k ≥ n` are not
used. This is the paper's `J(c)`, with its sites `1, …, n` renumbered from `0`. -/
def jacobi (n : ℕ) (c : ℕ → ℝ) : Matrix (Fin n) (Fin n) ℝ := fun i j =>
  if (j : ℕ) = i + 1 then c j else if (i : ℕ) = j + 1 then c i else 0

section General

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- Every nonzero eigenvalue of `M` has modulus at least `g`: the paper's "`q ≥ g` for every
nonzero eigenvalue". -/
def GapAtLeast (M : Matrix ι ι ℝ) (g : ℝ) : Prop :=
  ∀ μ : ℝ, HasEigenvalue (toLin' M) μ → μ ≠ 0 → g ≤ |μ|

/-- The set of the moduli of the nonzero eigenvalues of `M`. -/
def nonzeroModuli (M : Matrix ι ι ℝ) : Set ℝ :=
  {r | ∃ μ : ℝ, HasEigenvalue (toLin' M) μ ∧ μ ≠ 0 ∧ r = |μ|}

/-- The paper's `q_min`: the smallest nonzero eigenvalue modulus of `M`. For a symmetric `M ≠ 0`
it is the least element of `nonzeroModuli M` (`qmin_isLeast`); for `M = 0` the value is `0` and
means nothing. -/
noncomputable def qmin (M : Matrix ι ι ℝ) : ℝ := sInf (nonzeroModuli M)

/-- The class bound with constant `G`: `G ‖x‖² ≤ ‖M x‖²` for every vector `x` carried by the
colour class `col = false`, that is, vanishing where `col = true`. For
`M = (0 B; Bᵀ 0)` it says that every singular value of the block acting on this class is at
least `√G`. -/
def ClassBound (M : Matrix ι ι ℝ) (col : ι → Bool) (G : ℝ) : Prop :=
  ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → G * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2

/-! ### Eigenvalues and the spectral theorem in coordinates -/

/-- `μ` is an eigenvalue of `M` if and only if `M x = μ x` for some vector `x ≠ 0`. -/
theorem hasEigenvalue_iff_mulVec {μ : ℝ} :
    HasEigenvalue (toLin' M) μ ↔ ∃ x : ι → ℝ, x ≠ 0 ∧ M *ᵥ x = μ • x := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    exact ⟨x, hx.2, by simpa using hx.apply_eq_smul⟩
  · rintro ⟨x, hx0, hx⟩
    exact hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.2 (by simpa using hx), hx0⟩

omit [DecidableEq ι] in
/-- The squared norm `∑ i, x i ^ 2` is the dot product of `x` with itself. -/
lemma sum_sq_eq_dotProduct (x : ι → ℝ) : ∑ i, x i ^ 2 = x ⬝ᵥ x := by
  simp only [dotProduct, sq]

omit [DecidableEq ι] in
/-- A nonzero real vector has positive squared norm. -/
lemma dotProduct_self_pos {x : ι → ℝ} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  rw [← sum_sq_eq_dotProduct]
  exact (sq_pos_of_ne_zero hi).trans_le (single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i))

omit [DecidableEq ι] in
/-- A real symmetric matrix can be moved to the other side of a dot product. -/
lemma dotProduct_mulVec_symm (hM : M.IsHermitian) (x y : ι → ℝ) :
    x ⬝ᵥ M *ᵥ y = M *ᵥ x ⬝ᵥ y :=
  hM.isSymm.dotProduct_mulVec_comm.trans (dotProduct_comm _ _)

/-- The spectral theorem for a real symmetric matrix, in coordinates: there are eigenvectors
`v k` with eigenvalues `ev k` such that `x · y = ∑ k, (v k · x) (v k · y)` for all `x`, `y`
(Parseval), and hence `‖M x‖² = ∑ k, (ev k (v k · x))²`. -/
lemma exists_eigenbasis (hM : M.IsHermitian) :
    ∃ (v : ι → ι → ℝ) (ev : ι → ℝ), (∀ k, HasEigenvalue (toLin' M) (ev k)) ∧
      (∀ k, M *ᵥ v k = ev k • v k) ∧
      (∀ x y : ι → ℝ, x ⬝ᵥ y = ∑ k, (v k ⬝ᵥ x) * (v k ⬝ᵥ y)) ∧
      ∀ x : ι → ℝ, M *ᵥ x ⬝ᵥ M *ᵥ x = ∑ k, (ev k * (v k ⬝ᵥ x)) ^ 2 := by
  have hv : ∀ k, M *ᵥ ⇑(hM.eigenvectorBasis k) = hM.eigenvalues k • ⇑(hM.eigenvectorBasis k) :=
    hM.mulVec_eigenvectorBasis
  have hP : ∀ x y : ι → ℝ, x ⬝ᵥ y = ∑ k, (⇑(hM.eigenvectorBasis k) ⬝ᵥ x) *
      (⇑(hM.eigenvectorBasis k) ⬝ᵥ y) := fun x y => by
    have h := hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm, ← h]
    exact sum_congr rfl fun k _ => by rw [dotProduct_comm y]
  refine ⟨fun k => ⇑(hM.eigenvectorBasis k), hM.eigenvalues, fun k => ?_, hv, hP, fun x => ?_⟩
  · exact hasEigenvalue_iff_mulVec.2 ⟨_, (WithLp.ofLp_eq_zero 2).ne.2
      (hM.eigenvectorBasis.orthonormal.ne_zero k), hv k⟩
  · rw [hP]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct_mulVec_symm hM, hv, smul_dotProduct, smul_eq_mul, sq]

/-! ### The smallest nonzero eigenvalue modulus -/

/-- A matrix has finitely many eigenvalues, so `nonzeroModuli M` is finite. -/
lemma nonzeroModuli_finite (M : Matrix ι ι ℝ) : (nonzeroModuli M).Finite := by
  refine ((finite_hasEigenvalue (toLin' M)).image fun μ => |μ|).subset ?_
  rintro r ⟨μ, hμ, -, rfl⟩
  exact ⟨μ, hμ, rfl⟩

/-- `nonzeroModuli M` is bounded below by `0`. -/
lemma bddBelow_nonzeroModuli (M : Matrix ι ι ℝ) : BddBelow (nonzeroModuli M) :=
  ⟨0, by rintro r ⟨μ, -, -, rfl⟩; exact abs_nonneg μ⟩

/-- `qmin M` is at most the modulus of every nonzero eigenvalue. -/
theorem qmin_le_abs {μ : ℝ} (hμ : HasEigenvalue (toLin' M) μ) (h0 : μ ≠ 0) : qmin M ≤ |μ| :=
  csInf_le (bddBelow_nonzeroModuli M) ⟨μ, hμ, h0, rfl⟩

/-- **The paper's `q_min` is attained.** For a real symmetric matrix `M ≠ 0`, `qmin M` is the
least element of the set of moduli of nonzero eigenvalues. So a statement `qmin M ≤ …` is never
true by the value of an infimum over the empty set. Matrix level. -/
theorem qmin_isLeast (h0 : M ≠ 0) (hM : M.IsHermitian) : IsLeast (nonzeroModuli M) (qmin M) := by
  have hne : (nonzeroModuli M).Nonempty := by
    obtain ⟨v, t, ht, hv, hvt⟩ := hM.exists_eigenvector_of_ne_zero h0
    exact ⟨|t|, t, hasEigenvalue_iff_mulVec.2 ⟨v, hv, hvt⟩, ht, rfl⟩
  exact ⟨hne.csInf_mem (nonzeroModuli_finite M), fun r hr => csInf_le (bddBelow_nonzeroModuli M) hr⟩

/-- For a real symmetric matrix `M ≠ 0`, `qmin M` is positive. -/
theorem qmin_pos (h0 : M ≠ 0) (hM : M.IsHermitian) : 0 < qmin M := by
  obtain ⟨μ, -, hμ0, h⟩ := (qmin_isLeast h0 hM).1
  rw [h]
  exact abs_pos.2 hμ0

/-- For a real symmetric matrix `M ≠ 0`: every nonzero eigenvalue has modulus at least `g` if and
only if `g ≤ qmin M`. -/
theorem gapAtLeast_iff_le_qmin (h0 : M ≠ 0) (hM : M.IsHermitian) {g : ℝ} :
    GapAtLeast M g ↔ g ≤ qmin M := by
  constructor
  · intro h
    obtain ⟨μ, hμ, hμ0, hq⟩ := (qmin_isLeast h0 hM).1
    rw [hq]
    exact h μ hμ hμ0
  · exact fun h μ hμ hμ0 => h.trans (qmin_le_abs hμ hμ0)

/-- The squared form of the gap: `g² ≤ μ²` for every nonzero eigenvalue `μ`. -/
theorem GapAtLeast.sq_le {g μ : ℝ} (h : GapAtLeast M g) (hg : 0 ≤ g)
    (hμ : HasEigenvalue (toLin' M) μ) (h0 : μ ≠ 0) : g ^ 2 ≤ μ ^ 2 := by
  rw [← sq_abs μ]
  exact pow_le_pow_left₀ hg (h μ hμ h0) 2

/-- A scalar multiple: if every nonzero eigenvalue of `M` has modulus at least `g`, then every
nonzero eigenvalue of `a • M` has modulus at least `|a| g`. -/
theorem GapAtLeast.smul {g : ℝ} (h : GapAtLeast M g) (a : ℝ) : GapAtLeast (a • M) (|a| * g) := by
  intro μ hμ h0
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  rw [smul_mulVec] at hx
  have ha : a ≠ 0 := fun ha => by
    rw [ha, zero_smul] at hx
    exact h0 ((smul_eq_zero.1 hx.symm).resolve_right hx0)
  have hM : M *ᵥ x = (μ / a) • x := by
    rw [div_eq_inv_mul, mul_smul, ← hx, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have := h (μ / a) (hasEigenvalue_iff_mulVec.2 ⟨x, hx0, hM⟩) (div_ne_zero h0 ha)
  rwa [abs_div, le_div_iff₀ (abs_pos.2 ha), mul_comm] at this

/-! ### The gap in variational form -/

/-- If every nonzero eigenvalue of the symmetric matrix `M` has modulus at least `g`, and `u` is
orthogonal to the kernel of `M`, then `g² (u · y)² ≤ ‖u‖² ‖M y‖²` for every vector `y`. -/
theorem GapAtLeast.sq_dotProduct_le (hM : M.IsHermitian) {g : ℝ} (hg : 0 ≤ g)
    (h : GapAtLeast M g) {u : ι → ℝ} (hu : ∀ z, M *ᵥ z = 0 → u ⬝ᵥ z = 0) (y : ι → ℝ) :
    g ^ 2 * (u ⬝ᵥ y) ^ 2 ≤ (u ⬝ᵥ u) * (M *ᵥ y ⬝ᵥ M *ᵥ y) := by
  obtain ⟨v, ev, hev, hv, hP, hQ⟩ := exists_eigenbasis hM
  have hu0 : ∀ k, ev k = 0 → v k ⬝ᵥ u = 0 := fun k hk => by
    rw [dotProduct_comm]
    exact hu _ (by rw [hv, hk, zero_smul])
  have h1 : g * (u ⬝ᵥ y) = ∑ k, (v k ⬝ᵥ u) * (if ev k = 0 then 0 else g * (v k ⬝ᵥ y)) := by
    rw [hP u y, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    by_cases hk : ev k = 0
    · simp [hk, hu0 k hk]
    · simp only [hk, ite_false]
      ring
  have h2 : ∑ k, (if ev k = 0 then 0 else g * (v k ⬝ᵥ y)) ^ 2 ≤ ∑ k, (ev k * (v k ⬝ᵥ y)) ^ 2 := by
    refine sum_le_sum fun k _ => ?_
    by_cases hk : ev k = 0
    · simp [hk]
    · simp only [hk, ite_false, mul_pow]
      exact mul_le_mul_of_nonneg_right (h.sq_le hg (hev k) hk) (sq_nonneg _)
  calc g ^ 2 * (u ⬝ᵥ y) ^ 2 = (g * (u ⬝ᵥ y)) ^ 2 := by ring
    _ ≤ (∑ k, (v k ⬝ᵥ u) ^ 2) * ∑ k, (if ev k = 0 then 0 else g * (v k ⬝ᵥ y)) ^ 2 := by
      rw [h1]
      exact sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (u ⬝ᵥ u) * (M *ᵥ y ⬝ᵥ M *ᵥ y) := by
      rw [hQ, hP u u]
      simp only [← sq]
      exact mul_le_mul_of_nonneg_left h2 (sum_nonneg fun k _ => sq_nonneg _)

/-- **The gap in variational form.** For a real symmetric matrix `M` and `g ≥ 0`: every nonzero
eigenvalue has modulus at least `g` if and only if `g² ‖x‖² ≤ ‖M x‖²` for every vector `x`
orthogonal to the kernel of `M`. Matrix level. -/
theorem gapAtLeast_iff_forall (hM : M.IsHermitian) {g : ℝ} (hg : 0 ≤ g) :
    GapAtLeast M g ↔ ∀ x : ι → ℝ, (∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0) →
      g ^ 2 * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2 := by
  constructor
  · intro h x hx
    rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct]
    by_cases hx0 : x = 0
    · simp [hx0]
    · refine le_of_mul_le_mul_right ?_ (dotProduct_self_pos hx0)
      calc g ^ 2 * (x ⬝ᵥ x) * (x ⬝ᵥ x) = g ^ 2 * (x ⬝ᵥ x) ^ 2 := by ring
        _ ≤ (x ⬝ᵥ x) * (M *ᵥ x ⬝ᵥ M *ᵥ x) := h.sq_dotProduct_le hM hg hx x
        _ = (M *ᵥ x ⬝ᵥ M *ᵥ x) * (x ⬝ᵥ x) := mul_comm _ _
  · intro h μ hμ h0
    obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
    have hx' : ∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0 := fun z hz => by
      have : μ * (x ⬝ᵥ z) = 0 := by
        rw [← smul_eq_mul, ← smul_dotProduct, ← hx, ← dotProduct_mulVec_symm hM, hz,
          dotProduct_zero]
      exact (mul_eq_zero.1 this).resolve_left h0
    have := h x hx'
    rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct, hx, smul_dotProduct, dotProduct_smul,
      smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq] at this
    exact (abs_of_nonneg hg).symm.le.trans
      (sq_le_sq.1 (le_of_mul_le_mul_right this (dotProduct_self_pos hx0)))

/-- For an injective real symmetric matrix the variational bound holds for every vector: if
every eigenvalue has modulus at least `g ≥ 0`, then `g² ‖x‖² ≤ ‖M x‖²` for all `x`. For a
matrix with a 2-colouring this gives the class bound of both colours. -/
theorem GapAtLeast.le_sum_sq (hM : M.IsHermitian) (hinj : Function.Injective M.mulVec) {g : ℝ}
    (hg : 0 ≤ g) (h : GapAtLeast M g) (x : ι → ℝ) :
    g ^ 2 * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2 :=
  (gapAtLeast_iff_forall hM hg).1 h x fun z hz => by
    rw [hinj (hz.trans (mulVec_zero M).symm), dotProduct_zero]

/-! ### T1: a lower bound from one colour class

`col : ι → Bool` is a 2-colouring of the sites, and `M i j = 0` whenever `i` and `j` have the same
colour. In block form `M = (0 B; Bᵀ 0)`, and the nonzero eigenvalues of `M` are `±` the nonzero
singular values of `B`: the "bipartite form" in the proofs of Lemmas 3.4 and 5.1. -/

omit [DecidableEq ι] in
/-- A matrix whose links join different colours maps a vector carried by the class `false` to a
vector carried by the class `true`. -/
lemma mulVec_eq_zero_of_class {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0)
    {y : ι → ℝ} (hy : ∀ i, col i = true → y i = 0) {i : ι} (hi : col i = false) :
    (M *ᵥ y) i = 0 := by
  refine sum_eq_zero fun j _ => ?_
  cases hj : col j
  · exact mul_eq_zero_of_left (hcol i j (hi.trans hj.symm)) _
  · exact mul_eq_zero_of_right _ (hy j hj)

/-- **The class vector of a nonzero eigenvalue.** If the links of `M` join different colours and
`μ ≠ 0` is an eigenvalue, then there is a vector `x ≠ 0` carried by the class `false` with
`M (M x) = μ² x`: the part of an eigenvector on that class. For symmetric `M` it satisfies
`‖M x‖² = μ² ‖x‖²` and is orthogonal to the kernel. Equality cases start from this vector. -/
theorem exists_class_vector {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' M) μ) (h0 : μ ≠ 0) :
    ∃ x : ι → ℝ, x ≠ 0 ∧ (∀ i, col i = true → x i = 0) ∧ M *ᵥ (M *ᵥ x) = μ ^ 2 • x := by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  have hmv : ∀ (w : ι → ℝ) (i : ι), (M *ᵥ w) i = ∑ j, M i j * w j := fun _ _ => rfl
  have hx' : ∀ i, ∑ j, M i j * x j = μ * x i := fun i => congrFun hx i
  obtain ⟨xE, hE1, hE2⟩ : ∃ xE : ι → ℝ, (∀ i, col i = true → xE i = 0) ∧
      ∀ i, col i = false → xE i = x i :=
    ⟨fun i => if col i = true then 0 else x i, fun i hi => by simp [hi], fun i hi => by simp [hi]⟩
  have h1 : ∀ i, col i = true → (M *ᵥ xE) i = μ * x i := fun i hi => by
    rw [hmv, ← hx' i]
    refine sum_congr rfl fun j _ => ?_
    cases hj : col j
    · rw [hE2 j hj]
    · rw [hcol i j (hi.trans hj.symm), zero_mul, zero_mul]
  refine ⟨xE, fun h => hx0 ?_, hE1, ?_⟩
  · funext i
    cases hi : col i
    · rw [← hE2 i hi, h]
    · have := h1 i hi
      rw [h, mulVec_zero] at this
      exact (mul_eq_zero.1 this.symm).resolve_left h0
  · funext i
    rw [hmv, Pi.smul_apply, smul_eq_mul]
    cases hi : col i
    · rw [hE2 i hi, sq, mul_assoc, ← hx' i, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      cases hj : col j
      · rw [hcol i j (hi.trans hj.symm), zero_mul, zero_mul, mul_zero]
      · rw [h1 j hj]
        ring
    · rw [hE1 i hi, mul_zero]
      refine sum_eq_zero fun j _ => ?_
      cases hj : col j
      · rw [mulVec_eq_zero_of_class hcol hE1 hj, mul_zero]
      · rw [hcol i j (hi.trans hj.symm), zero_mul]

/-- **T1 with a kernel.** Let `M` be real symmetric with links between different colours. If
`G ‖x‖² ≤ ‖M x‖²` for every vector `x` that is carried by the class `false` and is orthogonal to
the kernel of `M`, then every nonzero eigenvalue `μ` of `M` satisfies `G ≤ μ²`. Matrix level. -/
theorem le_sq_of_class (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {G : ℝ}
    (h : ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → (∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0) →
      G * ∑ i, x i ^ 2 ≤ ∑ i, (M *ᵥ x) i ^ 2) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' M) μ) (h0 : μ ≠ 0) : G ≤ μ ^ 2 := by
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector hcol hμ h0
  have hker : ∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0 := fun z hz => by
    have : μ ^ 2 * (x ⬝ᵥ z) = 0 := by
      rw [← smul_eq_mul, ← smul_dotProduct, ← hxx, ← dotProduct_mulVec_symm hM, hz,
        dotProduct_zero]
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 h0)
  have := h x hx hker
  rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct, ← dotProduct_mulVec_symm hM, hxx,
    dotProduct_smul, smul_eq_mul] at this
  exact le_of_mul_le_mul_right this (dotProduct_self_pos hx0)

/-- **T1, squared form.** If the class bound holds with constant `G`, every nonzero eigenvalue
`μ` satisfies `G ≤ μ²`. -/
theorem ClassBound.le_sq (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {G : ℝ} (h : ClassBound M col G) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' M) μ) (h0 : μ ≠ 0) : G ≤ μ ^ 2 :=
  le_sq_of_class hM hcol (fun x hx _ => h x hx) hμ h0

/-- **T1 (lower bound from one colour class).** Let `M` be real symmetric, and let `col` be a
2-colouring with `M i j = 0` whenever `i` and `j` have the same colour. If
`g² ‖x‖² ≤ ‖M x‖²` for every vector `x` that vanishes on the class `true`, and `g ≥ 0`, then every
nonzero eigenvalue of `M` has modulus at least `g`. For the other class use `fun i => !col i`.
Matrix level. -/
theorem gap_of_class (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {g : ℝ} (h : ClassBound M col (g ^ 2))
    (hg : 0 ≤ g) : GapAtLeast M g := fun _ hμ h0 =>
  (abs_of_nonneg hg).symm.le.trans (sq_le_sq.1 (h.le_sq hM hcol hμ h0))

/-- If the links of `M` join different colours, the spectrum is symmetric: with `μ` also `-μ` is
an eigenvalue. -/
theorem hasEigenvalue_neg {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' M) μ) : HasEigenvalue (toLin' M) (-μ) := by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hμ
  have hx' : ∀ i, ∑ j, M i j * x j = μ * x i := fun i => congrFun hx i
  refine hasEigenvalue_iff_mulVec.2
    ⟨fun i => if col i = true then -x i else x i, fun h => hx0 ?_, ?_⟩
  · funext i
    have := congrFun h i
    by_cases hi : col i = true
    · simpa [hi] using this
    · simpa [hi] using this
  · funext i
    have hsum : ∑ j, M i j * (if col j = true then -x j else x j) =
        (if col i = true then 1 else -1) * ∑ j, M i j * x j := by
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      by_cases hij : col i = col j
      · rw [hcol i j hij, zero_mul, zero_mul, mul_zero]
      · cases hi : col i <;> cases hj : col j <;> simp_all
    refine hsum.trans ?_
    rw [hx' i]
    by_cases hi : col i = true <;> simp [hi]

/-- For a real symmetric matrix `M ≠ 0` whose links join different colours, `qmin M` is the
smallest positive eigenvalue. So the paper's "smallest positive eigenvalue" of a Jacobi matrix
and its "smallest nonzero eigenvalue modulus" are the same number. -/
theorem qmin_isLeast_pos (h0 : M ≠ 0) (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) :
    IsLeast {μ : ℝ | HasEigenvalue (toLin' M) μ ∧ 0 < μ} (qmin M) := by
  refine ⟨⟨?_, qmin_pos h0 hM⟩, fun μ hμ => (qmin_le_abs hμ.1 hμ.2.ne').trans (abs_of_pos hμ.2).le⟩
  obtain ⟨μ, hμ, -, h⟩ := (qmin_isLeast h0 hM).1
  rw [h]
  rcases abs_choice μ with h' | h' <;> rw [h']
  exacts [hμ, hasEigenvalue_neg hcol hμ]

/-! ### T2: an upper bound from a test vector -/

/-- **T2 (upper bound from a test vector).** Let `M` be real symmetric and let `x ≠ 0` be
orthogonal to the kernel of `M` with `‖M x‖² ≤ C² ‖x‖²`, `C ≥ 0`. Then `M` has a nonzero
eigenvalue of modulus at most `C`. Matrix level. -/
theorem exists_eigenvalue_of_test_vector (hM : M.IsHermitian) {x : ι → ℝ} (hx : x ≠ 0)
    (hker : ∀ z, M *ᵥ z = 0 → x ⬝ᵥ z = 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ i, (M *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2) :
    ∃ μ : ℝ, HasEigenvalue (toLin' M) μ ∧ μ ≠ 0 ∧ |μ| ≤ C := by
  obtain ⟨v, ev, hev, hv, hP, hQ⟩ := exists_eigenbasis hM
  rw [sum_sq_eq_dotProduct, sum_sq_eq_dotProduct, hQ, hP x x, mul_sum] at h
  by_contra hcon
  have hk : ∀ k, C ^ 2 * (v k ⬝ᵥ x * v k ⬝ᵥ x) ≤ (ev k * v k ⬝ᵥ x) ^ 2 ∧
      (v k ⬝ᵥ x ≠ 0 → C ^ 2 * (v k ⬝ᵥ x * v k ⬝ᵥ x) < (ev k * v k ⬝ᵥ x) ^ 2) := fun k => by
    by_cases hk : ev k = 0
    · have : v k ⬝ᵥ x = 0 := by
        rw [dotProduct_comm]
        exact hker _ (by rw [hv, hk, zero_smul])
      simp [this]
    · have hlt : C < |ev k| := not_le.1 fun hle => hcon ⟨ev k, hev k, hk, hle⟩
      have hsq : C ^ 2 < ev k ^ 2 := by
        rw [← sq_abs (ev k)]
        exact pow_lt_pow_left₀ hlt hC two_ne_zero
      rw [mul_pow, ← sq]
      exact ⟨mul_le_mul_of_nonneg_right hsq.le (sq_nonneg _),
        fun h0 => mul_lt_mul_of_pos_right hsq (sq_pos_of_ne_zero h0)⟩
  have hex : ∃ k, v k ⬝ᵥ x ≠ 0 := by
    by_contra hall
    have hpos := dotProduct_self_pos hx
    rw [hP x x, sum_eq_zero fun k _ => by rw [not_exists_not.1 hall k, zero_mul]] at hpos
    exact lt_irrefl _ hpos
  obtain ⟨k, hk0⟩ := hex
  exact absurd h (not_le.2 (sum_lt_sum (fun k _ => (hk k).1) ⟨k, mem_univ k, (hk k).2 hk0⟩))

/-- **T2 for an injective matrix.** Let `M` be real symmetric with trivial kernel and `x ≠ 0`
with `‖M x‖² ≤ C² ‖x‖²`, `C ≥ 0`. Then `qmin M ≤ C`. Matrix level. -/
theorem qmin_le_of_test_vector (hM : M.IsHermitian) (hinj : Function.Injective M.mulVec)
    {x : ι → ℝ} (hx : x ≠ 0) {C : ℝ} (hC : 0 ≤ C)
    (h : ∑ i, (M *ᵥ x) i ^ 2 ≤ C ^ 2 * ∑ i, x i ^ 2) : qmin M ≤ C := by
  obtain ⟨μ, hμ, h0, hle⟩ := exists_eigenvalue_of_test_vector hM hx
    (fun z hz => by rw [hinj (hz.trans (mulVec_zero M).symm), dotProduct_zero]) hC h
  exact (qmin_le_abs hμ h0).trans hle

/-! ### T3: site scaling

The matrix `diagonal θ * M * diagonal θ` has the entries `θ i * M i j * θ j`: the paper's `S M S`
with `S = diag θ`. -/

/-- The entries of `S M S` for `S = diag θ`. -/
lemma scale_apply (θ : ι → ℝ) (M : Matrix ι ι ℝ) (i j : ι) :
    (diagonal θ * M * diagonal θ) i j = θ i * M i j * θ j := by
  rw [mul_diagonal, diagonal_mul]

/-- `S M S x = S (M (S x))` in coordinates. -/
lemma scale_mulVec (θ : ι → ℝ) (M : Matrix ι ι ℝ) (x : ι → ℝ) (i : ι) :
    ((diagonal θ * M * diagonal θ) *ᵥ x) i = θ i * (M *ᵥ fun j => θ j * x j) i := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, mulVec_diagonal]
  congr 2
  exact funext fun j => mulVec_diagonal θ x j

/-- `S M S` is symmetric when `M` is. -/
lemma isHermitian_scale (hM : M.IsHermitian) (θ : ι → ℝ) :
    (diagonal θ * M * diagonal θ).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  rw [scale_apply, scale_apply, star_trivial, ← hM.apply i j, star_trivial]
  ring

omit [DecidableEq ι] in
/-- If `A ≤ θ i ^ 2` on the colour class `b` and `w` vanishes on the other class, then
`A ‖w‖² ≤ ‖θ w‖²`. -/
lemma mul_sum_sq_le {col : ι → Bool} {θ : ι → ℝ} {A : ℝ} {b : Bool}
    (hθ : ∀ i, col i = b → A ≤ θ i ^ 2) {w : ι → ℝ} (hw : ∀ i, col i = !b → w i = 0) :
    A * ∑ i, w i ^ 2 ≤ ∑ i, (θ i * w i) ^ 2 := by
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_pow]
  by_cases hi : col i = b
  · exact mul_le_mul_of_nonneg_right (hθ i hi) (sq_nonneg _)
  · rw [hw i (by cases b <;> simpa using hi)]
    simp

/-- **T3 for the class bound.** Let the links of `M` join different colours, and let `A ≤ θ i ^ 2`
on the class `true` and `B ≤ θ i ^ 2` on the class `false`. If `M` satisfies the class bound with
constant `G`, then `(θ i * M i j * θ j)` satisfies it with constant `A * B * G`. Matrix level. -/
theorem ClassBound.scale {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0)
    {θ : ι → ℝ} {A B G : ℝ} (hA : 0 ≤ A) (hG : 0 ≤ G)
    (hθA : ∀ i, col i = true → A ≤ θ i ^ 2) (hθB : ∀ i, col i = false → B ≤ θ i ^ 2)
    (h : ClassBound M col G) : ClassBound (diagonal θ * M * diagonal θ) col (A * B * G) := by
  intro x hx
  have hy : ∀ i, col i = true → θ i * x i = 0 := fun i hi => by rw [hx i hi, mul_zero]
  calc A * B * G * ∑ i, x i ^ 2 = A * G * (B * ∑ i, x i ^ 2) := by ring
    _ ≤ A * G * ∑ i, (θ i * x i) ^ 2 :=
      mul_le_mul_of_nonneg_left (mul_sum_sq_le hθB hx) (mul_nonneg hA hG)
    _ = A * (G * ∑ i, (θ i * x i) ^ 2) := mul_assoc _ _ _
    _ ≤ A * ∑ i, (M *ᵥ fun j => θ j * x j) i ^ 2 := mul_le_mul_of_nonneg_left (h _ hy) hA
    _ ≤ ∑ i, (θ i * (M *ᵥ fun j => θ j * x j) i) ^ 2 :=
      mul_sum_sq_le hθA fun i hi => mulVec_eq_zero_of_class hcol hy hi
    _ = ∑ i, ((diagonal θ * M * diagonal θ) *ᵥ x) i ^ 2 := by simp only [scale_mulVec]

/-- **T3 (site scaling with kernels); Lemma 6.3 in eigenvalue form.** Let `M` be real symmetric
with links between different colours, let `0 < A ≤ θ i ^ 2` on the class `true` and
`0 < B ≤ θ i ^ 2` on the class `false`. If every nonzero eigenvalue of `M` has modulus at least
`g`, then every nonzero eigenvalue of `(θ i * M i j * θ j)` has modulus at least `√(A * B) * g`.
The matrix may have a kernel. For `M = (0 B; Bᵀ 0)` and `θ = (S_E, S_O)` this is the paper's
statement on the nonzero singular values of `S_E B S_O`. Matrix level. -/
theorem GapAtLeast.scale (hM : M.IsHermitian) {col : ι → Bool}
    (hcol : ∀ i j, col i = col j → M i j = 0) {θ : ι → ℝ} {A B g : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hθA : ∀ i, col i = true → A ≤ θ i ^ 2) (hθB : ∀ i, col i = false → B ≤ θ i ^ 2)
    (h : GapAtLeast M g) : GapAtLeast (diagonal θ * M * diagonal θ) (√(A * B) * g) := by
  rcases lt_or_ge g 0 with hg | hg
  · exact fun μ _ _ =>
      (mul_nonpos_of_nonneg_of_nonpos (Real.sqrt_nonneg _) hg.le).trans (abs_nonneg μ)
  intro μ hμ h0
  have hcol' : ∀ i j, col i = col j → (diagonal θ * M * diagonal θ) i j = 0 := fun i j hij => by
    rw [scale_apply, hcol i j hij, mul_zero, zero_mul]
  have hθ : ∀ i, θ i ≠ 0 := fun i hi => by
    cases hc : col i
    · exact absurd (hθB i hc) (by rw [hi]; simpa using hB)
    · exact absurd (hθA i hc) (by rw [hi]; simpa using hA)
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector hcol' hμ h0
  have hX := dotProduct_self_pos hx0
  have hy : ∀ i, col i = true → θ i * x i = 0 := fun i hi => by rw [hx i hi, mul_zero]
  -- `x = θ u` with `u` in the range of `M`
  obtain ⟨u, hu, hxu⟩ : ∃ u : ι → ℝ, (∀ z, M *ᵥ z = 0 → u ⬝ᵥ z = 0) ∧ ∀ i, x i = θ i * u i := by
    refine ⟨(μ ^ 2)⁻¹ • M *ᵥ fun j => θ j * ((diagonal θ * M * diagonal θ) *ᵥ x) j,
      fun z hz => ?_, fun i => ?_⟩
    · rw [smul_dotProduct, ← dotProduct_mulVec_symm hM, hz, dotProduct_zero, smul_zero]
    · have := congrFun hxx i
      rw [scale_mulVec, Pi.smul_apply, smul_eq_mul] at this
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, this, inv_mul_cancel_left₀ (pow_ne_zero 2 h0)]
  have hxy : x ⬝ᵥ x = u ⬝ᵥ fun j => θ j * x j := by
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm (u i), ← hxu i]
  have key := h.sq_dotProduct_le hM hg hu fun j => θ j * x j
  rw [← hxy] at key
  have hB' : B * (u ⬝ᵥ u) ≤ x ⬝ᵥ x := by
    rw [← sum_sq_eq_dotProduct, ← sum_sq_eq_dotProduct, funext hxu]
    exact mul_sum_sq_le hθB fun i hi =>
      (mul_eq_zero.1 ((hxu i).symm.trans (hx i hi))).resolve_left (hθ i)
  have hA' : A * (M *ᵥ (fun j => θ j * x j) ⬝ᵥ M *ᵥ fun j => θ j * x j) ≤ μ ^ 2 * (x ⬝ᵥ x) := by
    have e : μ ^ 2 * (x ⬝ᵥ x) = ∑ i, ((diagonal θ * M * diagonal θ) *ᵥ x) i ^ 2 := by
      rw [sum_sq_eq_dotProduct, ← dotProduct_mulVec_symm (isHermitian_scale hM θ), hxx,
        dotProduct_smul, smul_eq_mul]
    rw [e, ← sum_sq_eq_dotProduct]
    simp only [scale_mulVec]
    exact mul_sum_sq_le hθA fun i hi => mulVec_eq_zero_of_class hcol hy hi
  have hV : 0 ≤ M *ᵥ (fun j => θ j * x j) ⬝ᵥ M *ᵥ fun j => θ j * x j := by
    rw [← sum_sq_eq_dotProduct]
    positivity
  have hfin : (√(A * B) * g) ^ 2 ≤ μ ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_pos hA hB).le]
    refine le_of_mul_le_mul_right ?_ (pow_pos hX 2)
    calc A * B * g ^ 2 * (x ⬝ᵥ x) ^ 2 = A * B * (g ^ 2 * (x ⬝ᵥ x) ^ 2) := by ring
      _ ≤ A * B * ((u ⬝ᵥ u) * (M *ᵥ (fun j => θ j * x j) ⬝ᵥ M *ᵥ fun j => θ j * x j)) :=
        mul_le_mul_of_nonneg_left key (mul_pos hA hB).le
      _ = B * (u ⬝ᵥ u) * (A * (M *ᵥ (fun j => θ j * x j) ⬝ᵥ M *ᵥ fun j => θ j * x j)) := by ring
      _ ≤ (x ⬝ᵥ x) * (μ ^ 2 * (x ⬝ᵥ x)) := mul_le_mul hB' hA' (mul_nonneg hA.le hV) hX.le
      _ = μ ^ 2 * (x ⬝ᵥ x) ^ 2 := by ring
  exact (le_abs_self _).trans (sq_le_sq.1 hfin)

end General

/-! ### Chains: the Jacobi matrix -/

section Chain

variable {n : ℕ} {c : ℕ → ℝ}

/-- The Jacobi matrix is symmetric. -/
theorem jacobi_isHermitian (n : ℕ) (c : ℕ → ℝ) : (jacobi n c).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  simp only [jacobi, star_trivial]
  split_ifs <;> first | rfl | omega

/-- The Jacobi matrix depends only on the links `c 1, …, c (n - 1)`. -/
theorem jacobi_congr {c c' : ℕ → ℝ} (h : ∀ k, 1 ≤ k → k < n → c k = c' k) :
    jacobi n c = jacobi n c' := by
  ext i j
  simp only [jacobi]
  split_ifs
  exacts [h j (by omega) j.2, h i (by omega) i.2, rfl]

/-- A chain with at least two sites and a nonzero first link is not the zero matrix. -/
theorem jacobi_ne_zero (hn : 2 ≤ n) (hc : c 1 ≠ 0) : jacobi n c ≠ 0 := fun h => by
  have := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  exact hc (by simpa [jacobi] using this)

/-- The 2-colouring of the sites of a chain: `true` on the odd sites `1, 3, …`. -/
def oddSite (n : ℕ) (i : Fin n) : Bool := decide (Odd (i : ℕ))

/-- `oddSite n i` is `true` exactly at the odd sites. -/
lemma oddSite_eq_true {i : Fin n} : oddSite n i = true ↔ Odd (i : ℕ) := by simp [oddSite]

/-- The links of a chain join sites of different parity. -/
theorem jacobi_bipartite (n : ℕ) (c : ℕ → ℝ) (i j : Fin n) (h : oddSite n i = oddSite n j) :
    jacobi n c i j = 0 := by
  have h' : Odd (i : ℕ) ↔ Odd (j : ℕ) := by simpa [oddSite] using h
  have h1 : ¬ (j : ℕ) = i + 1 := fun hij => by
    rw [hij, Nat.odd_add_one] at h'
    tauto
  have h2 : ¬ (i : ℕ) = j + 1 := fun hij => by
    rw [hij, Nat.odd_add_one] at h'
    tauto
  simp [jacobi, h1, h2]

/-- `jacobi_bipartite` for the opposite colouring, `true` on the even sites. -/
theorem jacobi_bipartite' (n : ℕ) (c : ℕ → ℝ) (i j : Fin n)
    (h : (!oddSite n i) = !oddSite n j) : jacobi n c i j = 0 :=
  jacobi_bipartite n c i j (by simpa using h)

/-- **The action of a chain.** For a sequence `X` that vanishes from `n` on,
`(J X)_i = c_i X_{i-1} + c_{i+1} X_{i+1}`, without the first term at the site `i = 0`. -/
theorem jacobi_mulVec_apply (c : ℕ → ℝ) {X : ℕ → ℝ} (hX : ∀ k, n ≤ k → X k = 0) (i : Fin n) :
    (jacobi n c *ᵥ fun j : Fin n => X j) i =
      (if (i : ℕ) = 0 then 0 else c i * X (i - 1)) + c (i + 1) * X (i + 1) := by
  have h1 : (jacobi n c *ᵥ fun j : Fin n => X j) i = ∑ k ∈ range n,
      ((if (i : ℕ) = k + 1 then c i * X ((i : ℕ) - 1) else 0) +
        if k = (i : ℕ) + 1 then c ((i : ℕ) + 1) * X ((i : ℕ) + 1) else 0) := by
    rw [← Fin.sum_univ_eq_sum_range (fun k =>
      ((if (i : ℕ) = k + 1 then c i * X ((i : ℕ) - 1) else 0) +
        if k = (i : ℕ) + 1 then c ((i : ℕ) + 1) * X ((i : ℕ) + 1) else 0 : ℝ)) n]
    change ∑ j : Fin n, jacobi n c i j * X j = _
    refine sum_congr rfl fun j _ => ?_
    simp only [jacobi]
    split_ifs with h1 h2 h2
    · omega
    · rw [h1]
      ring
    · rw [h2, Nat.add_sub_cancel]
      ring
    · ring
  rw [h1, sum_add_distrib, sum_ite_eq']
  congr 1
  · by_cases hi : (i : ℕ) = 0
    · rw [ite_eq_left hi]
      exact sum_eq_zero fun k _ => ite_eq_right (by omega)
    · rw [ite_eq_right hi, sum_eq_single ((i : ℕ) - 1) (fun k _ hk => ite_eq_right (by omega))
        (fun h => absurd (mem_range.2 (by omega)) h), ite_eq_left (by omega)]
  · by_cases hi : (i : ℕ) + 1 < n
    · rw [ite_eq_left (mem_range.2 hi)]
    · rw [ite_eq_right (by simpa using hi), hX _ (not_lt.1 hi), mul_zero]

/-- Every vector on the `n` sites is the restriction of a sequence that vanishes from `n` on. -/
lemma exists_extension (x : Fin n → ℝ) :
    ∃ X : ℕ → ℝ, (∀ k, n ≤ k → X k = 0) ∧ x = fun j : Fin n => X j :=
  ⟨fun k => if h : k < n then x ⟨k, h⟩ else 0, fun _ hk => dite_eq_right (not_lt.2 hk),
    funext fun j => by simp⟩

/-- **Lemma 5.1, first claim (even chains are invertible).** A chain with an even number of sites
whose odd-numbered links `c 1, c 3, …, c (n - 1)` are nonzero has trivial kernel. The paper
assumes all links positive. Matrix level. -/
theorem injective_jacobi_even (hn : Even n) (hc : ∀ k, k < n → Odd k → c k ≠ 0) :
    Function.Injective (jacobi n c).mulVec := by
  suffices hker : ∀ x : Fin n → ℝ, jacobi n c *ᵥ x = 0 → x = 0 by
    intro x y hxy
    exact sub_eq_zero.1 (hker (x - y) (by rw [mulVec_sub]; exact sub_eq_zero.2 hxy))
  intro x hx
  obtain ⟨K, hK⟩ := hn.two_dvd
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  have hrow : ∀ k, k < n →
      (if k = 0 then 0 else c k * X (k - 1)) + c (k + 1) * X (k + 1) = 0 := fun k hk => by
    rw [← jacobi_mulVec_apply c hX ⟨k, hk⟩, hx, Pi.zero_apply]
  -- the rows `0, 2, …` give the odd sites, from the left end
  have hodd : ∀ l, X (2 * l + 1) = 0 := fun l => by
    induction l with
    | zero =>
      by_cases h : 1 < n
      · have := hrow 0 (by omega)
        rw [ite_eq_left rfl, zero_add] at this
        exact (mul_eq_zero.1 this).resolve_left (hc 1 h odd_one)
      · exact hX _ (by omega)
    | succ l ih =>
      by_cases h : 2 * l + 3 < n
      · have := hrow (2 * l + 2) (by omega)
        rw [ite_eq_right (by omega), show 2 * l + 2 - 1 = 2 * l + 1 by omega, ih, mul_zero,
          zero_add] at this
        exact (mul_eq_zero.1 this).resolve_left (hc _ h ⟨l + 1, by ring⟩)
      · exact hX _ (by omega)
  -- the rows `n - 1, n - 3, …` give the even sites, from the right end
  have heven : ∀ d l, l + d = K → X (2 * l) = 0 := fun d => by
    induction d with
    | zero => exact fun l hl => hX _ (by omega)
    | succ d ih =>
      intro l hl
      have := hrow (2 * l + 1) (by omega)
      rw [ite_eq_right (by omega), show 2 * l + 1 + 1 = 2 * (l + 1) by ring, ih (l + 1) (by omega),
        mul_zero, add_zero, Nat.add_sub_cancel] at this
      exact (mul_eq_zero.1 this).resolve_left (hc _ (by omega) ⟨l, rfl⟩)
  funext j
  rcases Nat.even_or_odd' (j : ℕ) with ⟨m, hm | hm⟩
  · exact (congrArg X hm).trans (heven (K - m) m (by omega))
  · exact (congrArg X hm).trans (hodd m)

/-! ### Chains: one colour class as a sequence

A vector carried by the even sites is `evenVec n y`, with `y i` at the site `2 i`. A vector
carried by the odd sites is `oddVec n z`, with `z i` at the site `2 i - 1`, so that `z 0` is not
used and is set to `0`. With these the rows of `J x` are `c (2i+1) y i + c (2i+2) y (i+1)` and
`c (2i) z i + c (2i+1) z (i+1)`: the bidiagonal blocks `Bᵀ` and `B` of the paper. -/

/-- A sum over `k < n` split into the even and the odd `k`. -/
lemma sum_range_parity (f : ℕ → ℝ) (n : ℕ) : ∑ k ∈ range n, f k =
    ∑ i ∈ range ((n + 1) / 2), f (2 * i) + ∑ i ∈ range (n / 2), f (2 * i + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [sum_range_succ, ih, show (2 * m + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1) / 2 = m by omega, show 2 * m / 2 = m by omega, sum_range_succ]
      ring
    · rw [sum_range_succ, ih, show (2 * m + 1 + 1 + 1) / 2 = m + 1 by omega,
        show (2 * m + 1 + 1) / 2 = m + 1 by omega, show (2 * m + 1) / 2 = m by omega,
        sum_range_succ, sum_range_succ]
      ring

/-- `‖J X‖²` for a sequence `X` that vanishes from `n` on: the even rows and the odd rows. -/
theorem sum_sq_jacobi_mulVec (c : ℕ → ℝ) {X : ℕ → ℝ} (hX : ∀ k, n ≤ k → X k = 0) :
    ∑ i, (jacobi n c *ᵥ fun j : Fin n => X j) i ^ 2 =
      ∑ i ∈ range ((n + 1) / 2),
        ((if i = 0 then 0 else c (2 * i) * X (2 * i - 1)) + c (2 * i + 1) * X (2 * i + 1)) ^ 2 +
      ∑ i ∈ range (n / 2), (c (2 * i + 1) * X (2 * i) + c (2 * i + 2) * X (2 * i + 2)) ^ 2 := by
  simp only [jacobi_mulVec_apply c hX]
  rw [Fin.sum_univ_eq_sum_range
    (fun k => ((if k = 0 then 0 else c k * X (k - 1)) + c (k + 1) * X (k + 1)) ^ 2) n,
    sum_range_parity]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i = 0
  · rw [ite_eq_left hi, ite_eq_left (by omega)]
  · rw [ite_eq_right hi, ite_eq_right (by omega)]

/-- The vector on the `n` sites with the value `y i` at the even site `2 i` and `0` at the odd
sites. -/
def evenVec (n : ℕ) (y : ℕ → ℝ) : Fin n → ℝ := fun i => if Even (i : ℕ) then y (i / 2) else 0

/-- The vector on the `n` sites with the value `z i` at the odd site `2 i - 1` (`i ≥ 1`) and `0`
at the even sites. -/
def oddVec (n : ℕ) (z : ℕ → ℝ) : Fin n → ℝ := fun i => if Odd (i : ℕ) then z ((i + 1) / 2) else 0

/-- `‖evenVec n y‖² = ∑ i < (n + 1) / 2, y i ^ 2`. -/
theorem sum_sq_evenVec (n : ℕ) (y : ℕ → ℝ) :
    ∑ i, evenVec n y i ^ 2 = ∑ i ∈ range ((n + 1) / 2), y i ^ 2 := by
  refine (Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (if Even k then y (k / 2) else 0) ^ 2) n).trans ?_
  rw [sum_range_parity]
  simp

/-- `‖J x‖²` for `x = evenVec n y`: the rows at the odd sites,
`∑ i < n / 2, (c (2i+1) y i + c (2i+2) y (i+1))²`. -/
theorem sum_sq_jacobi_evenVec (c : ℕ → ℝ) {y : ℕ → ℝ} (hy : ∀ i, n ≤ 2 * i → y i = 0) :
    ∑ i, (jacobi n c *ᵥ evenVec n y) i ^ 2 =
      ∑ i ∈ range (n / 2), (c (2 * i + 1) * y i + c (2 * i + 2) * y (i + 1)) ^ 2 := by
  obtain ⟨X, hXd⟩ : ∃ X : ℕ → ℝ, X = fun k => if Even k then y (k / 2) else 0 := ⟨_, rfl⟩
  have h0 : ∀ i, X (2 * i) = y i := fun i => by simp [hXd]
  have h1 : ∀ i, X (2 * i + 1) = 0 := fun i => by simp [hXd]
  have hX : ∀ k, n ≤ k → X k = 0 := fun k hk => by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · rw [h0]
      exact hy m hk
    · exact h1 m
  have he : evenVec n y = fun j : Fin n => X j := by
    rw [hXd]
    rfl
  rw [he, sum_sq_jacobi_mulVec c hX, sum_eq_zero, zero_add]
  · exact sum_congr rfl fun i _ => by rw [h0, show 2 * i + 2 = 2 * (i + 1) by ring, h0]
  · intro i _
    rw [h1, mul_zero, add_zero]
    by_cases hi : i = 0
    · rw [ite_eq_left hi, zero_pow two_ne_zero]
    · rw [ite_eq_right hi, show 2 * i - 1 = 2 * (i - 1) + 1 by omega, h1, mul_zero,
        zero_pow two_ne_zero]

/-- `‖oddVec n z‖² = ∑ i ≤ n / 2, z i ^ 2`, when `z 0 = 0`. -/
theorem sum_sq_oddVec (n : ℕ) (z : ℕ → ℝ) (hz : z 0 = 0) :
    ∑ i, oddVec n z i ^ 2 = ∑ i ∈ range (n / 2 + 1), z i ^ 2 := by
  refine (Fin.sum_univ_eq_sum_range
    (fun k : ℕ => (if Odd k then z ((k + 1) / 2) else 0) ^ 2) n).trans ?_
  rw [sum_range_parity, sum_range_succ', hz, sum_eq_zero, zero_add, zero_pow two_ne_zero, add_zero]
  · exact sum_congr rfl fun i _ => by
      rw [ite_eq_left ⟨i, rfl⟩, show (2 * i + 1 + 1) / 2 = i + 1 by omega]
  · exact fun i _ => by rw [ite_eq_right (by simp), zero_pow two_ne_zero]

/-- `‖J x‖²` for `x = oddVec n z`: the rows at the even sites,
`∑ i < (n + 1) / 2, (c (2i) z i + c (2i+1) z (i+1))²`. -/
theorem sum_sq_jacobi_oddVec (c : ℕ → ℝ) {z : ℕ → ℝ} (hz0 : z 0 = 0)
    (hz : ∀ i, n < 2 * i → z i = 0) :
    ∑ i, (jacobi n c *ᵥ oddVec n z) i ^ 2 =
      ∑ i ∈ range ((n + 1) / 2), (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2 := by
  obtain ⟨X, hXd⟩ : ∃ X : ℕ → ℝ, X = fun k => if Odd k then z ((k + 1) / 2) else 0 := ⟨_, rfl⟩
  have h0 : ∀ i, X (2 * i) = 0 := fun i => by simp [hXd]
  have h1 : ∀ i, X (2 * i + 1) = z (i + 1) := fun i => by
    rw [hXd]
    simp only [ite_eq_left (show Odd (2 * i + 1) from ⟨i, rfl⟩)]
    rw [show (2 * i + 1 + 1) / 2 = i + 1 by omega]
  have hX : ∀ k, n ≤ k → X k = 0 := fun k hk => by
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · exact h0 m
    · rw [h1]
      exact hz _ (by omega)
  have he : oddVec n z = fun j : Fin n => X j := by
    rw [hXd]
    rfl
  rw [he, sum_sq_jacobi_mulVec c hX, add_eq_left.2 (sum_eq_zero fun i _ => ?_)]
  · refine sum_congr rfl fun i _ => ?_
    rw [h1]
    rcases i with _ | i
    · simp [hz0]
    · rw [ite_eq_right (Nat.succ_ne_zero i), show 2 * (i + 1) - 1 = 2 * i + 1 by omega, h1]
  · rw [h0, show 2 * i + 2 = 2 * (i + 1) by ring, h0, mul_zero, mul_zero, add_zero,
      zero_pow two_ne_zero]

/-- Every vector that vanishes at the odd sites is `evenVec n y`, with `y i = 0` for `n ≤ 2 i`. -/
theorem exists_evenVec {x : Fin n → ℝ} (hx : ∀ i : Fin n, Odd (i : ℕ) → x i = 0) :
    ∃ y : ℕ → ℝ, (∀ i, n ≤ 2 * i → y i = 0) ∧ x = evenVec n y := by
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  refine ⟨fun i => X (2 * i), fun i hi => hX _ hi, funext fun j => ?_⟩
  by_cases hj : Even (j : ℕ)
  · rw [evenVec, ite_eq_left hj, Nat.two_mul_div_two_of_even hj]
  · rw [evenVec, ite_eq_right hj]
    exact hx j (Nat.not_even_iff_odd.1 hj)

/-- Every vector that vanishes at the even sites is `oddVec n z`, with `z 0 = 0` and `z i = 0`
for `n < 2 i`. -/
theorem exists_oddVec {x : Fin n → ℝ} (hx : ∀ i : Fin n, Even (i : ℕ) → x i = 0) :
    ∃ z : ℕ → ℝ, z 0 = 0 ∧ (∀ i, n < 2 * i → z i = 0) ∧ x = oddVec n z := by
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  refine ⟨fun i => if i = 0 then 0 else X (2 * i - 1), ite_eq_left rfl, fun i hi => ?_,
    funext fun j => ?_⟩
  · change (if i = 0 then 0 else X (2 * i - 1)) = 0
    rw [ite_eq_right (show ¬i = 0 by omega)]
    exact hX _ (by omega)
  · by_cases hj : Odd (j : ℕ)
    · obtain ⟨m, hm⟩ := hj
      rw [oddVec, ite_eq_left ⟨m, hm⟩, ite_eq_right (show ¬((j : ℕ) + 1) / 2 = 0 by omega)]
      exact congrArg X (by omega)
    · rw [oddVec, ite_eq_right hj]
      exact hx j (Nat.not_odd_iff_even.1 hj)

/-- **T1 for a chain, class of the even sites.** If for every sequence `y` with `y i = 0` for
`n ≤ 2 i` (the values at the even sites `2 i < n`)
`g² ∑ i, y i ^ 2 ≤ ∑ i < n / 2, (c (2i+1) y i + c (2i+2) y (i+1))²`, and `g ≥ 0`, then every
nonzero eigenvalue of `jacobi n c` has modulus at least `g`. Matrix level. -/
theorem jacobi_gap_of_even_class {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ y : ℕ → ℝ, (∀ i, n ≤ 2 * i → y i = 0) →
      g ^ 2 * ∑ i ∈ range ((n + 1) / 2), y i ^ 2 ≤
        ∑ i ∈ range (n / 2), (c (2 * i + 1) * y i + c (2 * i + 2) * y (i + 1)) ^ 2) :
    GapAtLeast (jacobi n c) g := by
  refine gap_of_class (jacobi_isHermitian n c) (jacobi_bipartite n c) (fun x hx => ?_) hg
  obtain ⟨y, hy, rfl⟩ := exists_evenVec fun i hi => hx i (oddSite_eq_true.2 hi)
  rw [sum_sq_evenVec, sum_sq_jacobi_evenVec c hy]
  exact h y hy

/-- **T1 for a chain, class of the odd sites.** If for every sequence `z` with `z 0 = 0` and
`z i = 0` for `n < 2 i` (`z i` is the value at the odd site `2 i - 1 < n`)
`g² ∑ i, z i ^ 2 ≤ ∑ i < (n + 1) / 2, (c (2i) z i + c (2i+1) z (i+1))²`, and `g ≥ 0`, then every
nonzero eigenvalue of `jacobi n c` has modulus at least `g`. Matrix level. -/
theorem jacobi_gap_of_odd_class {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ z : ℕ → ℝ, z 0 = 0 → (∀ i, n < 2 * i → z i = 0) →
      g ^ 2 * ∑ i ∈ range (n / 2 + 1), z i ^ 2 ≤
        ∑ i ∈ range ((n + 1) / 2), (c (2 * i) * z i + c (2 * i + 1) * z (i + 1)) ^ 2) :
    GapAtLeast (jacobi n c) g := by
  refine gap_of_class (jacobi_isHermitian n c) (jacobi_bipartite' n c) (fun x hx => ?_) hg
  obtain ⟨z, hz0, hz, rfl⟩ := exists_oddVec fun i hi => hx i (by simpa [oddSite] using hi)
  rw [sum_sq_oddVec n z hz0, sum_sq_jacobi_oddVec c hz0 hz]
  exact h z hz0 hz

/-- **The chain with two sites.** Its eigenvalues are `± c 1`, so `q_min = |c 1|`. This checks the
definitions and the tools T1 and T2 against each other. -/
theorem qmin_jacobi_two (hc : c 1 ≠ 0) : qmin (jacobi 2 c) = |c 1| := by
  have hH := jacobi_isHermitian 2 c
  refine le_antisymm ?_ ((gapAtLeast_iff_le_qmin (jacobi_ne_zero le_rfl hc) hH).1 ?_)
  · have hy : ∀ i, 2 ≤ 2 * i → (if i = 0 then (1 : ℝ) else 0) = 0 := fun i hi =>
      ite_eq_right (show ¬i = 0 by omega)
    have hne : evenVec 2 (fun i => if i = 0 then 1 else 0) ≠ 0 := fun h => by
      have := sum_sq_evenVec 2 fun i => if i = 0 then 1 else 0
      rw [h] at this
      norm_num at this
    refine qmin_le_of_test_vector hH (injective_jacobi_even even_two fun k hk hodd => ?_) hne
      (abs_nonneg _) ?_
    · obtain rfl : k = 1 := by
        obtain ⟨m, rfl⟩ := hodd
        omega
      exact hc
    · rw [sum_sq_evenVec, sum_sq_jacobi_evenVec c hy]
      norm_num
  · refine jacobi_gap_of_even_class (abs_nonneg _) fun y hy => ?_
    rw [show (2 + 1) / 2 = 1 from rfl, sum_range_one, sum_range_one, hy 1 le_rfl]
    simp [mul_pow]

/-! ### Lemma 3.4: site scaling of a chain -/

/-- The recursion `γ_k = g_k² / γ_{k-1}` with `γ_0 > 0` and `g_k > 0` gives positive `γ_k`. -/
lemma pos_of_site_recursion {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) : ∀ k, k < n → 0 < γ k := fun k => by
  induction k with
  | zero => exact fun _ => hγ0
  | succ k ih =>
    intro hk
    rw [hγ (k + 1) (by omega) hk, Nat.add_sub_cancel]
    exact div_pos (pow_pos (hg _ (by omega) hk) 2) (ih (by omega))

/-- **Lemma 3.4 (site scaling), first claim.** Let `g_k > 0` for the links `1 ≤ k < n`, choose
`γ_0 > 0` and put `γ_k = g_k² / γ_{k-1}`. Then `J(c g) = S J(c) S` with `S = diag √γ_i`. The
sites are numbered from `0`, the paper's from `1`. Matrix level, as in the paper. -/
theorem jacobi_site_scaling {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) (c : ℕ → ℝ) :
    jacobi n (fun k => c k * g k) =
      diagonal (fun i : Fin n => √(γ i)) * jacobi n c * diagonal fun i : Fin n => √(γ i) := by
  have hpos := pos_of_site_recursion hg hγ0 hγ
  have hgk : ∀ k, 1 ≤ k → k < n → g k = √(γ (k - 1)) * √(γ k) := fun k h1 hk => by
    have hp := hpos (k - 1) (by omega)
    rw [← Real.sqrt_mul hp.le, hγ k h1 hk, mul_div_cancel₀ _ hp.ne', Real.sqrt_sq (hg k h1 hk).le]
  ext i j
  rw [scale_apply]
  simp only [jacobi]
  split_ifs with h1 h2
  · rw [hgk j (by omega) j.2, show (j : ℕ) - 1 = i by omega]
    ring
  · rw [hgk i (by omega) i.2, show (i : ℕ) - 1 = j by omega]
    ring
  · ring

/-- **Lemma 3.4 (site scaling), second claim, for a lower bound.** With `g`, `γ` as in
`jacobi_site_scaling`, let `0 < A ≤ γ_k` at the odd sites and `0 < B ≤ γ_k` at the even sites. If
every nonzero eigenvalue of `J(c)` has modulus at least `q`, then every nonzero eigenvalue of
`J(c g)` has modulus at least `√(A B) q`. The links `c` need not be positive. Matrix level. -/
theorem site_scaling {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAγ : ∀ k, k < n → Odd k → A ≤ γ k) (hBγ : ∀ k, k < n → Even k → B ≤ γ k) {q : ℝ}
    (h : GapAtLeast (jacobi n c) q) :
    GapAtLeast (jacobi n fun k => c k * g k) (√(A * B) * q) := by
  have hpos := pos_of_site_recursion hg hγ0 hγ
  rw [jacobi_site_scaling hg hγ0 hγ c]
  refine h.scale (jacobi_isHermitian n c) (jacobi_bipartite n c) hA hB (fun i hi => ?_)
    fun i hi => ?_
  · rw [Real.sq_sqrt (hpos i i.2).le]
    exact hAγ i i.2 (oddSite_eq_true.1 hi)
  · rw [Real.sq_sqrt (hpos i i.2).le]
    exact hBγ i i.2 (Nat.not_odd_iff_even.1 fun ho => by simp [oddSite, ho] at hi)

/-- **Lemma 3.4 (site scaling), second claim.** With `g`, `γ` as in `jacobi_site_scaling` and
`0 < A ≤ γ_k` at the odd sites, `0 < B ≤ γ_k` at the even sites, the smallest positive
eigenvalues satisfy `λ(c g) ≥ √(A B) λ(c)`: here `λ = qmin`, see `qmin_isLeast_pos`. With
`A = min_odd γ` and `B = min_even γ` this is the paper's bound. Needed: at least two sites and
`c 1 ≠ 0`, so that the matrices are not zero. Matrix level, as in the paper. -/
theorem site_scaling_qmin {g γ : ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k < n → 0 < g k) (hγ0 : 0 < γ 0)
    (hγ : ∀ k, 1 ≤ k → k < n → γ k = g k ^ 2 / γ (k - 1)) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hAγ : ∀ k, k < n → Odd k → A ≤ γ k) (hBγ : ∀ k, k < n → Even k → B ≤ γ k) (hn : 2 ≤ n)
    (hc : c 1 ≠ 0) : √(A * B) * qmin (jacobi n c) ≤ qmin (jacobi n fun k => c k * g k) := by
  refine (gapAtLeast_iff_le_qmin (jacobi_ne_zero hn (mul_ne_zero hc (hg 1 le_rfl hn).ne'))
    (jacobi_isHermitian _ _)).1 (site_scaling hg hγ0 hγ hA hB hAγ hBγ ?_)
  exact (gapAtLeast_iff_le_qmin (jacobi_ne_zero hn hc) (jacobi_isHermitian _ _)).2 le_rfl

end Chain

end VolumeGap
