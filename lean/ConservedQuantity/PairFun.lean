/-
A small library for the functions `matFun hA f = f(A)` of a Hermitian matrix and `pairFun a I K f = f(l_{IK})`
of `ConservedQuantity.Defs`: they do not depend on the eigenbasis (`matFun_eq_of_diagonal`), they act by `f(μ)` on
the eigenvectors (`matFun_mul_of_eigen`, `matFun_mulVec_of_eigen`), they commute with everything that commutes with
`A` (`matFun_commute`), and products, sums and adjoints are taken pointwise. `matFun_intertwine` proves relations
`f(A) B = B' f(A)` entry by entry in the eigenbasis (`eig hA B`).
-/
import ConservedQuantity.Defs

namespace ConservedQuantity

open Matrix Finset VolumeGap

section MatFun

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian)

/-- The unitary matrix of the eigenvectors. -/
noncomputable abbrev eigV : Matrix ι ι ℂ := (hA.eigenvectorUnitary : Matrix ι ι ℂ)

lemma eigV_star_mul : (eigV hA)ᴴ * eigV hA = 1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary

lemma eigV_mul_star : eigV hA * (eigV hA)ᴴ = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary

lemma matFun_def (f : ℝ → ℂ) :
    matFun hA f = eigV hA * diagonal (fun i => f (hA.eigenvalues i)) * (eigV hA)ᴴ := rfl

/-- `f(A) = A` for `f(μ) = μ`. -/
lemma matFun_id : matFun hA (fun x => (x : ℂ)) = A := by
  conv_rhs => rw [hA.spectral_theorem]
  rfl

/-- The matrix `B` in the eigenbasis of `A`. -/
noncomputable def eig (B : Matrix ι ι ℂ) : Matrix ι ι ℂ := (eigV hA)ᴴ * B * eigV hA

lemma eig_matFun (f : ℝ → ℂ) : eig hA (matFun hA f) = diagonal fun i => f (hA.eigenvalues i) := by
  have h := eigV_star_mul hA
  rw [eig, matFun_def, Matrix.mul_assoc, Matrix.mul_assoc, h, Matrix.mul_one, ← Matrix.mul_assoc, h, Matrix.one_mul]

lemma eig_self : eig hA A = diagonal fun i => (hA.eigenvalues i : ℂ) := by
  have := eig_matFun hA (fun x => (x : ℂ))
  rwa [matFun_id] at this

lemma eig_mul (B C : Matrix ι ι ℂ) : eig hA (B * C) = eig hA B * eig hA C := by
  simp only [eig, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (eigV hA) (eigV hA)ᴴ, eigV_mul_star, Matrix.one_mul]

lemma eig_add (B C : Matrix ι ι ℂ) : eig hA (B + C) = eig hA B + eig hA C := by
  simp only [eig, Matrix.mul_add, Matrix.add_mul]

lemma eig_sub (B C : Matrix ι ι ℂ) : eig hA (B - C) = eig hA B - eig hA C := by
  simp only [eig, Matrix.mul_sub, Matrix.sub_mul]

lemma eig_smul (c : ℂ) (B : Matrix ι ι ℂ) : eig hA (c • B) = c • eig hA B := by
  simp only [eig, Matrix.mul_smul, Matrix.smul_mul]

lemma eig_one : eig hA 1 = 1 := by rw [eig, Matrix.mul_one, eigV_star_mul]

lemma eig_conjTranspose (B : Matrix ι ι ℂ) : eig hA Bᴴ = (eig hA B)ᴴ := by
  simp only [eig, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

lemma eig_injective : Function.Injective (eig hA) := by
  intro B C h
  have : ∀ B, eigV hA * eig hA B * (eigV hA)ᴴ = B := fun B => by
    simp only [eig, Matrix.mul_assoc]
    rw [eigV_mul_star, Matrix.mul_one, ← Matrix.mul_assoc, eigV_mul_star, Matrix.one_mul]
  rw [← this B, h, this]

lemma eig_self_mul (B : Matrix ι ι ℂ) (i j : ι) : eig hA (A * B) i j = hA.eigenvalues i * eig hA B i j := by
  rw [eig_mul, eig_self, diagonal_mul]

lemma eig_mul_self (B : Matrix ι ι ℂ) (i j : ι) : eig hA (B * A) i j = eig hA B i j * hA.eigenvalues j := by
  rw [eig_mul, eig_self, mul_diagonal]

lemma eig_matFun_mul (f : ℝ → ℂ) (B : Matrix ι ι ℂ) (i j : ι) :
    eig hA (matFun hA f * B) i j = f (hA.eigenvalues i) * eig hA B i j := by
  rw [eig_mul, eig_matFun, diagonal_mul]

lemma eig_mul_matFun (f : ℝ → ℂ) (B : Matrix ι ι ℂ) (i j : ι) :
    eig hA (B * matFun hA f) i j = eig hA B i j * f (hA.eigenvalues j) := by
  rw [eig_mul, eig_matFun, mul_diagonal]

/-- A relation `f(A) B = B' f(A)` is proved entry by entry in the eigenbasis of `A`. -/
theorem matFun_intertwine {f : ℝ → ℂ} {B B' : Matrix ι ι ℂ}
    (h : ∀ i j, f (hA.eigenvalues i) * eig hA B i j = eig hA B' i j * f (hA.eigenvalues j)) :
    matFun hA f * B = B' * matFun hA f := by
  refine eig_injective hA ?_
  ext i j
  rw [eig_matFun_mul, eig_mul_matFun, h]

/-- An operator that commutes with `A` has no entries between different eigenvalues. -/
lemma eig_eq_zero_of_commute {B : Matrix ι ι ℂ} (h : A * B = B * A) {i j : ι}
    (hij : hA.eigenvalues i ≠ hA.eigenvalues j) : eig hA B i j = 0 := by
  have h1 := eig_self_mul hA B i j
  rw [h, eig_mul_self, mul_comm] at h1
  have h2 : ((hA.eigenvalues j : ℂ) - hA.eigenvalues i) * eig hA B i j = 0 := by rw [sub_mul, h1, sub_self]
  refine (mul_eq_zero.1 h2).resolve_left ?_
  rw [sub_eq_zero]
  exact fun h => hij (Complex.ofReal_injective h).symm

/-- `f(A)` commutes with everything that commutes with `A`. -/
theorem matFun_commute {B : Matrix ι ι ℂ} (h : A * B = B * A) (f : ℝ → ℂ) :
    matFun hA f * B = B * matFun hA f := by
  refine matFun_intertwine hA fun i j => ?_
  by_cases hij : hA.eigenvalues i = hA.eigenvalues j
  · rw [hij, mul_comm]
  · rw [eig_eq_zero_of_commute hA h hij, mul_zero, zero_mul]

lemma matFun_mul (f g : ℝ → ℂ) : matFun hA f * matFun hA g = matFun hA fun x => f x * g x := by
  refine eig_injective hA ?_
  rw [eig_mul, eig_matFun, eig_matFun, eig_matFun, diagonal_mul_diagonal]

lemma matFun_add (f g : ℝ → ℂ) : matFun hA f + matFun hA g = matFun hA fun x => f x + g x := by
  refine eig_injective hA ?_
  rw [eig_add, eig_matFun, eig_matFun, eig_matFun, diagonal_add]

lemma matFun_const (c : ℂ) : matFun hA (fun _ => c) = c • 1 := by
  refine eig_injective hA ?_
  rw [eig_smul, eig_matFun, eig_one, smul_one_eq_diagonal]

lemma matFun_conjTranspose (f : ℝ → ℂ) : (matFun hA f)ᴴ = matFun hA fun x => star (f x) := by
  refine eig_injective hA ?_
  rw [eig_conjTranspose, eig_matFun, eig_matFun, diagonal_conjTranspose]
  rfl

/-- `f(A)` depends only on the values of `f` on the eigenvalues. -/
lemma matFun_congr {f g : ℝ → ℂ} (h : ∀ i, f (hA.eigenvalues i) = g (hA.eigenvalues i)) :
    matFun hA f = matFun hA g := by
  rw [matFun_def, matFun_def]
  simp only [h]

/-- `f(A) W = W diag(f(d))` if the columns of `W` are eigenvectors of `A` with the eigenvalues `d`. -/
theorem matFun_mul_of_columns [DecidableEq κ] [Fintype κ] {W : Matrix ι κ ℂ} {d : κ → ℝ}
    (h : A * W = W * diagonal fun k => (d k : ℂ)) (f : ℝ → ℂ) : matFun hA f * W = W * diagonal fun k => f (d k) := by
  have hV := eigV_star_mul hA
  have hV' := eigV_mul_star hA
  have h1 : (eigV hA)ᴴ * (A * W) = diagonal (fun i => (hA.eigenvalues i : ℂ)) * ((eigV hA)ᴴ * W) := by
    rw [← eig_self hA, eig]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (eigV hA) (eigV hA)ᴴ, hV', Matrix.one_mul]
  have h2 : diagonal (fun i => f (hA.eigenvalues i)) * ((eigV hA)ᴴ * W) =
      (eigV hA)ᴴ * W * diagonal fun k => f (d k) := by
    ext i k
    have h3 := congrFun (congrFun h1 i) k
    rw [h, ← Matrix.mul_assoc, diagonal_mul, mul_diagonal] at h3
    rw [diagonal_mul, mul_diagonal]
    by_cases hik : hA.eigenvalues i = d k
    · rw [hik, mul_comm]
    · have h4 : ((d k : ℂ) - hA.eigenvalues i) * ((eigV hA)ᴴ * W) i k = 0 := by rw [sub_mul, ← h3]; ring
      have h5 := (mul_eq_zero.1 h4).resolve_left (by
        rw [sub_eq_zero]; exact fun h => hik (Complex.ofReal_injective h).symm)
      rw [h5, mul_zero, zero_mul]
  rw [matFun_def, Matrix.mul_assoc, Matrix.mul_assoc, h2, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV', Matrix.one_mul]

/-- **Independence of the eigenbasis.** -/
theorem matFun_eq_of_diagonal {W : Matrix ι ι ℂ} {d : ι → ℝ} (hW : W * Wᴴ = 1)
    (h : A * W = W * diagonal fun k => (d k : ℂ)) (f : ℝ → ℂ) :
    matFun hA f = W * diagonal (fun k => f (d k)) * Wᴴ := by
  rw [← matFun_mul_of_columns hA h, Matrix.mul_assoc, hW, Matrix.mul_one]

/-- `f(A)` acts by `f(μ)` on the eigenspace of `μ`. -/
theorem matFun_mul_of_eigen [Fintype κ] {W : Matrix ι κ ℂ} {μ : ℝ} (h : A * W = (μ : ℂ) • W)
    (f : ℝ → ℂ) : matFun hA f * W = f μ • W := by
  classical
  have h1 := matFun_mul_of_columns hA (W := W) (d := fun _ => μ) (by
    rw [h]; ext i k; rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]) f
  rw [h1]; ext i k; rw [mul_diagonal, Matrix.smul_apply, smul_eq_mul, mul_comm]

theorem matFun_mulVec_of_eigen {v : ι → ℂ} {μ : ℝ} (h : A *ᵥ v = (μ : ℂ) • v) (f : ℝ → ℂ) :
    matFun hA f *ᵥ v = f μ • v := by
  have h1 := matFun_mul_of_eigen hA (W := replicateCol Unit v) (μ := μ) (by
    ext i k; exact congrFun h i) f
  ext i; exact congrFun (congrFun h1 i) ()

lemma eigen_col (i : ι) : A *ᵥ (eigV hA).col i = (hA.eigenvalues i : ℂ) • (eigV hA).col i := by
  have h := congrArg (fun M => eigV hA * M) (eig_self hA)
  simp only [eig, ← Matrix.mul_assoc, eigV_mul_star, Matrix.one_mul] at h
  ext x
  have := congrFun (congrFun h x) i
  rw [mul_diagonal, mul_comm] at this
  exact this

lemma eigen_col_ne_zero (i : ι) : (eigV hA).col i ≠ 0 := by
  intro h
  have h1 := congrFun (congrFun (eigV_star_mul hA) i) i
  rw [mul_apply, one_apply_eq] at h1
  have h2 : ∀ x, eigV hA x i = 0 := fun x => congrFun h x
  refine zero_ne_one (h1.symm.trans ?_).symm
  exact Finset.sum_eq_zero fun x _ => by rw [h2, mul_zero]

end MatFun

section PairFun

variable {n : ℕ} (a : Fin n → ℕ) (I K : Fin n)

/-- `f(l)` commutes with everything that commutes with `(J_I + J_K)²`. -/
theorem pairFun_commute {B : Op a} (h : pairCas a I K * B = B * pairCas a I K) (f : ℝ → ℂ) :
    pairFun a I K f * B = B * pairFun a I K f := matFun_commute _ h _

lemma pairFun_mul (f g : ℝ → ℂ) : pairFun a I K f * pairFun a I K g = pairFun a I K fun l => f l * g l :=
  matFun_mul _ _ _

lemma pairFun_add (f g : ℝ → ℂ) : pairFun a I K f + pairFun a I K g = pairFun a I K fun l => f l + g l :=
  matFun_add _ _ _

lemma pairFun_const (c : ℂ) : pairFun a I K (fun _ => c) = c • 1 := matFun_const _ _

lemma pairFun_conjTranspose (f : ℝ → ℂ) : (pairFun a I K f)ᴴ = pairFun a I K fun l => star (f l) :=
  matFun_conjTranspose _ _

lemma spinOf_cas {l : ℝ} (hl : 0 ≤ l) : spinOf (l * (l + 1)) = l := by
  unfold spinOf
  rw [show 1 + 4 * (l * (l + 1)) = (2 * l + 1) ^ 2 by ring, Real.sqrt_sq (by linarith)]
  ring

/-- `f(l)` acts by `f(l)` on the states in which the pair has the spin `l ≥ 0`. -/
theorem pairFun_mul_of_spin {κ : Type*} [Fintype κ] {W : Matrix (SpinIndex a) κ ℂ} {l : ℝ} (hl : 0 ≤ l)
    (h : pairCas a I K * W = ((l * (l + 1) : ℝ) : ℂ) • W) (f : ℝ → ℂ) : pairFun a I K f * W = f l • W := by
  have := matFun_mul_of_eigen (pairCas_isHermitian a I K) h fun c => f (spinOf c)
  rwa [spinOf_cas hl] at this

theorem pairFun_mulVec_of_spin {v : SpinIndex a → ℂ} {l : ℝ} (hl : 0 ≤ l)
    (h : pairCas a I K *ᵥ v = ((l * (l + 1) : ℝ) : ℂ) • v) (f : ℝ → ℂ) : pairFun a I K f *ᵥ v = f l • v := by
  have := matFun_mulVec_of_eigen (pairCas_isHermitian a I K) h fun c => f (spinOf c)
  rwa [spinOf_cas hl] at this

end PairFun

end ConservedQuantity
