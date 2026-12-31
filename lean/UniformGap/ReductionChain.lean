/-
"A Uniform Volume Gap at Equal Weights", Section 3.2: the operator `Z` on the full rectangle in the product
eigenbasis of the two chains, for every choice of the spins.
-/
import UniformGap.Defs
import VolumeGap.StarkSpectrum

namespace UniformGap

open VolumeGap Finset Matrix

/-! ### Two commuting symmetric matrices -/

section Product

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The coefficient of `f` in a product basis. -/
def redCoef (ψ : ι → ι → ℝ) (φ : κ → κ → ℝ) (f : ι → κ → ℝ) (k : ι) (l : κ) : ℝ :=
  ∑ j, φ l j * ∑ i, ψ k i * f i j

lemma red_parseval_one {ψ : ι → ι → ℝ} (h : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0)
    (g : ι → ℝ) : ∑ k, (∑ i, ψ k i * g i) ^ 2 = ∑ i, g i ^ 2 := by
  have e : ∀ k, (∑ i, ψ k i * g i) ^ 2 = ∑ i, ∑ j, g i * g j * (ψ k i * ψ k j) := fun k => by
    rw [sq, sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp_rw [← mul_sum, h]
  simp [sq]

lemma red_parseval {ψ : ι → ι → ℝ} {φ : κ → κ → ℝ}
    (h : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0)
    (h' : ∀ i j, ∑ k, φ k i * φ k j = if i = j then 1 else 0) (f : ι → κ → ℝ) :
    ∑ k, ∑ l, redCoef ψ φ f k l ^ 2 = ∑ i, ∑ j, f i j ^ 2 := by
  unfold redCoef
  simp_rw [red_parseval_one h']
  rw [sum_comm]
  simp_rw [red_parseval_one h]
  exact sum_comm

omit [DecidableEq ι] in
lemma red_eigen_dot {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {ψ : ι → ℝ} {x : ℝ}
    (h : A *ᵥ ψ = x • ψ) (g : ι → ℝ) : ∑ i, ψ i * (A *ᵥ g) i = x * ∑ i, ψ i * g i := by
  change ψ ⬝ᵥ A *ᵥ g = x * (ψ ⬝ᵥ g)
  rw [dotProduct_mulVec_symm hA, h, smul_dotProduct, smul_eq_mul]

omit [DecidableEq ι] [DecidableEq κ] in
lemma red_coef_sum {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : ι → ι → ℝ} {φ : κ → κ → ℝ} {x : ι → ℝ} {y : κ → ℝ} (h : ∀ k, A *ᵥ ψ k = x k • ψ k)
    (h' : ∀ l, B *ᵥ φ l = y l • φ l) (f : ι → κ → ℝ) (k : ι) (l : κ) :
    redCoef ψ φ (fun i j => (A *ᵥ fun i' => f i' j) i + (B *ᵥ fun j' => f i j') j) k l =
      (x k + y l) * redCoef ψ φ f k l := by
  have e1 : redCoef ψ φ (fun i j => (A *ᵥ fun i' => f i' j) i) k l = x k * redCoef ψ φ f k l := by
    unfold redCoef
    simp_rw [red_eigen_dot hA (h k)]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have comm : ∀ g : ι → κ → ℝ, redCoef ψ φ g k l = ∑ i, ψ k i * ∑ j, φ l j * g i j := fun g => by
    unfold redCoef
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e2 : redCoef ψ φ (fun i j => (B *ᵥ fun j' => f i j') j) k l = y l * redCoef ψ φ f k l := by
    rw [comm, comm]
    simp_rw [red_eigen_dot hB (h' l)]
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [add_mul, ← e1, ← e2]
  unfold redCoef
  simp only [mul_add, sum_add_distrib]

end Product

/-! ### The kernel and the lattice operator -/

lemma red_kernel_sum {x y : ℤ × ℤ → ℝ} {A : Finset (ℤ × ℤ)} {v : ℤ × ℤ → ℝ}
    (hv : ∀ q ∉ A, v q = 0) (p : ℤ × ℤ) :
    ∑ r ∈ A, linkKernel x y p r * v r = linkOp x y v p := by
  classical
  rw [← sum_linkKernel_mul (A := A ∪ {(p.1 + 2, p.2), (p.1 - 2, p.2), (p.1, p.2 + 2), (p.1, p.2 - 2)})]
  · refine sum_subset subset_union_left fun r _ hr => ?_
    rw [hv r hr, mul_zero]
  · intro q hq
    simp only [mem_union, mem_insert, mem_singleton, not_or, Prod.ext_iff] at hq
    unfold linkKernel
    split_ifs <;> first | rfl | omega

lemma red_Z_symm {c : Spins} {f g : ℤ × ℤ → ℝ} (hf : ∀ p ∉ c.sites, f p = 0)
    (hg : ∀ p ∉ c.sites, g p = 0) :
    ∑ p ∈ c.sites, f p * c.Z g p = ∑ p ∈ c.sites, g p * c.Z f p := by
  unfold Spins.Z
  simp_rw [← red_kernel_sum hf, ← red_kernel_sum hg, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
  rw [linkKernel_symm]; ring

/-! ### The rectangle -/

/-- `M = |a - b|` and `N = min a b + 1` for the doubled spins of one pair. -/
structure RedPar (a b M N : ℕ) : Prop where
  pos : 1 ≤ N
  sum : a + b + 2 = M + 2 * N
  diff : a = b + M ∨ b = a + M

lemma redPar_exists (a b : ℕ) : ∃ M N, RedPar a b M N := by
  rcases le_total a b with h | h
  · exact ⟨b - a, a + 1, by omega, by omega, by omega⟩
  · exact ⟨a - b, b + 1, by omega, by omega, by omega⟩

lemma RedPar.half {a b M N : ℕ} (h : RedPar a b M N) :
    ((a : ℝ) + b) / 2 + 1 = M / 2 + N ∧ |(a : ℝ) - b| / 2 = M / 2 := by
  have h1 : (a : ℝ) + b + 2 = M + 2 * N := by exact_mod_cast h.sum
  refine ⟨by linarith, ?_⟩
  rcases h.diff with h | h
  · rw [h]; push_cast; rw [add_sub_cancel_left, abs_of_nonneg (Nat.cast_nonneg M)]
  · rw [h]; push_cast; rw [sub_add_cancel_left, abs_neg, abs_of_nonneg (Nat.cast_nonneg M)]

/-- One row of the chain. -/
lemma red_row {a b M N : ℕ} (h : RedPar a b M N) {X : ℤ → ℝ}
    (hX : ∀ i : ℤ, a + b < i → X i = 0) (i : Fin N) :
    (stark N ((M : ℝ) / 2) *ᵥ fun j : Fin N => X (M + 2 * (j : ℕ))) i =
      √(linkSq (((a : ℝ) + b) / 2 + 1) (|(a : ℝ) - b| / 2) (((M + 2 * (i : ℕ) + 2 : ℤ) : ℝ) / 2)) *
          X (M + 2 * (i : ℕ) + 2) +
        √(linkSq (((a : ℝ) + b) / 2 + 1) (|(a : ℝ) - b| / 2) (((M + 2 * (i : ℕ) : ℤ) : ℝ) / 2)) *
          X (M + 2 * (i : ℕ) - 2) := by
  have hs := h.sum
  rw [stark_eq_jacobi, jacobi_mulVec_apply (starkLink N ((M : ℝ) / 2))
    (X := fun j : ℕ => X (M + 2 * (j : ℕ))) (fun k hk => hX _ (by omega)) i, h.half.1, h.half.2]
  unfold starkLink starkSq linkSq
  rw [add_comm]
  congr 1
  · push_cast
    rw [show (M : ℝ) / 2 + ((i : ℕ) + 1) = (M + 2 * (i : ℕ) + 2) / 2 by ring,
      show (M : ℤ) + 2 * ((i : ℕ) + 1) = M + 2 * (i : ℕ) + 2 by ring]
  · split_ifs with h0
    · rw [h0]
      simp
    · push_cast
      rw [show (M : ℝ) / 2 + (i : ℕ) = (M + 2 * (i : ℕ)) / 2 by ring,
        show (M : ℤ) + 2 * (((i : ℕ) - 1 : ℕ) : ℤ) = M + 2 * (i : ℕ) - 2 by omega]

variable {c : Spins} {M N M' N' : ℕ}

/-- The site with the numbers `(i, j)`. -/
def redSite (M M' : ℕ) (i j : ℕ) : ℤ × ℤ := (M + 2 * i, M' + 2 * j)

lemma red_mem (h : RedPar c.a₂ c.a₃ M N) (h' : RedPar c.a₄ c.a₅ M' N') {p : ℤ × ℤ}
    (hp : p ∈ c.sites) : ∃ (i : Fin N) (j : Fin N'), redSite M M' i j = p := by
  have hp := mem_gridSite.1 hp
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  exact ⟨⟨((p.1 - M) / 2).toNat, by omega⟩, ⟨((p.2 - M') / 2).toNat, by omega⟩,
    Prod.ext (by simp only [redSite]; omega) (by simp only [redSite]; omega)⟩

lemma redSite_inj {i j i' j' : ℕ} (h : redSite M M' i j = redSite M M' i' j') : i = i' ∧ j = j' := by
  simp only [redSite, Prod.mk.injEq] at h
  omega

lemma red_sum_le (h : RedPar c.a₂ c.a₃ M N) (h' : RedPar c.a₄ c.a₅ M' N') {g : ℤ × ℤ → ℝ}
    (hg : ∀ p, 0 ≤ g p) :
    ∑ p ∈ c.sites, g p ≤ ∑ i : Fin N, ∑ j : Fin N', g (redSite M M' i j) := by
  classical
  rw [← Fintype.sum_prod_type' fun (i : Fin N) (j : Fin N') => g (redSite M M' i j)]
  rw [← sum_image (s := univ) (g := fun x : Fin N × Fin N' => redSite M M' x.1 x.2) (f := g)]
  · refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => hg p
    obtain ⟨i, j, hij⟩ := red_mem h h' hp
    exact mem_image.2 ⟨(i, j), mem_univ _, hij⟩
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - hij
    obtain ⟨h1, h2⟩ := redSite_inj hij
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

lemma red_sum_eq (h : RedPar c.a₂ c.a₃ M N) (h' : RedPar c.a₄ c.a₅ M' N') {g : ℤ × ℤ → ℝ}
    (hg : ∀ (i : Fin N) (j : Fin N'), redSite M M' i j ∉ c.sites → g (redSite M M' i j) = 0) :
    ∑ i : Fin N, ∑ j : Fin N', g (redSite M M' i j) = ∑ p ∈ c.sites, g p := by
  classical
  rw [← Fintype.sum_prod_type' fun (i : Fin N) (j : Fin N') => g (redSite M M' i j)]
  rw [← sum_image (s := univ) (g := fun x : Fin N × Fin N' => redSite M M' x.1 x.2) (f := g)]
  · refine (sum_subset (fun p hp => ?_) fun p hp hp' => ?_).symm
    · obtain ⟨i, j, hij⟩ := red_mem h h' hp
      exact mem_image.2 ⟨(i, j), mem_univ _, hij⟩
    · obtain ⟨⟨i, j⟩, -, rfl⟩ := mem_image.1 hp
      exact hg i j hp'
  · rintro ⟨i, j⟩ - ⟨i', j'⟩ - hij
    obtain ⟨h1, h2⟩ := redSite_inj hij
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- `Z` on the rectangle is the sum of the two Stark matrices. -/
lemma red_Z_eq (h : RedPar c.a₂ c.a₃ M N) (h' : RedPar c.a₄ c.a₅ M' N') {f : ℤ × ℤ → ℝ}
    (hf : ∀ p ∉ c.sites, f p = 0) (i : Fin N) (j : Fin N') :
    c.Z f (redSite M M' i j) =
      (stark N ((M : ℝ) / 2) *ᵥ fun i' : Fin N => f (redSite M M' i' j)) i +
        (stark N' ((M' : ℝ) / 2) *ᵥ fun j' : Fin N' => f (redSite M M' i j')) j := by
  have h1 := red_row h (X := fun t => f (t, M' + 2 * (j : ℕ)))
    (fun t ht => hf _ fun hm => by have := mem_gridSite.1 hm; dsimp only at this; omega) i
  have h2 := red_row h' (X := fun t => f (M + 2 * (i : ℕ), t))
    (fun t ht => hf _ fun hm => by have := mem_gridSite.1 hm; dsimp only at this; omega) j
  unfold redSite
  rw [h1, h2]
  unfold Spins.Z linkOp Spins.linkX Spins.linkY el ek Spins.a Spins.b Spins.m Spins.n
  ring

/-- The product eigenbasis of `Z` on the rectangle. -/
lemma red_spectral (h : RedPar c.a₂ c.a₃ M N) (h' : RedPar c.a₄ c.a₅ M' N')
    {ψ : Fin N → Fin N → ℝ} {φ : Fin N' → Fin N' → ℝ}
    (e : ∀ k, stark N ((M : ℝ) / 2) *ᵥ ψ k = starkNode N k • ψ k)
    (e' : ∀ k, stark N' ((M' : ℝ) / 2) *ᵥ φ k = starkNode N' k • φ k)
    (hc : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0)
    (hc' : ∀ i j, ∑ k, φ k i * φ k j = if i = j then 1 else 0)
    {f : ℤ × ℤ → ℝ} (hf : ∀ p ∉ c.sites, f p = 0) :
    ∑ p ∈ c.sites, f p ^ 2 =
      ∑ k : Fin N, ∑ l : Fin N', redCoef ψ φ (fun i j => f (redSite M M' i j)) k l ^ 2 ∧
    ∑ i : Fin N, ∑ j : Fin N', c.Z f (redSite M M' i j) ^ 2 =
      ∑ k : Fin N, ∑ l : Fin N', ((starkNode N k + starkNode N' l) *
        redCoef ψ φ (fun i j => f (redSite M M' i j)) k l) ^ 2 := by
  constructor
  · rw [red_parseval hc hc', ← red_sum_eq h h' (g := fun p => f p ^ 2) fun i j hij => by simp [hf _ hij]]
  · simp_rw [red_Z_eq h h' hf]
    rw [← red_parseval hc hc']
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    rw [red_coef_sum (A := stark N ((M : ℝ) / 2)) (B := stark N' ((M' : ℝ) / 2))
      (jacobi_isHermitian _ _) (jacobi_isHermitian _ _) e e' (fun i j => f (redSite M M' i j)) k l]

/-- `‖Z‖ ≤ a + b` for every choice of the spins. -/
lemma red_Z_norm {f : ℤ × ℤ → ℝ} (hf : ∀ p ∉ c.sites, f p = 0) :
    ∑ q ∈ c.sites, c.Z f q ^ 2 ≤ (c.a + c.b) ^ 2 * ∑ p ∈ c.sites, f p ^ 2 := by
  obtain ⟨M, N, h⟩ := redPar_exists c.a₂ c.a₃
  obtain ⟨M', N', h'⟩ := redPar_exists c.a₄ c.a₅
  obtain ⟨ψ, e, -, hc⟩ := stark_exists_orthonormal N (m := (M : ℝ) / 2) (by positivity)
  obtain ⟨φ, e', -, hc'⟩ := stark_exists_orthonormal N' (m := (M' : ℝ) / 2) (by positivity)
  obtain ⟨h1, h2⟩ := red_spectral h h' e e' hc hc' hf
  refine (red_sum_le h h' fun p => sq_nonneg _).trans ?_
  rw [h1, h2, mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  have ha : c.a = M / 2 + N := h.half.1
  have hb : c.b = M' / 2 + N' := h'.half.1
  have h3 : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
  have h4 : (l : ℝ) + 1 ≤ N' := by exact_mod_cast l.2
  have h5 : (0 : ℝ) ≤ (k : ℕ) := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ (l : ℕ) := Nat.cast_nonneg _
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h8 : (0 : ℝ) ≤ M' := Nat.cast_nonneg _
  rw [ha, hb]
  unfold starkNode
  exact sq_le_sq' (by linarith) (by linarith)

end UniformGap
