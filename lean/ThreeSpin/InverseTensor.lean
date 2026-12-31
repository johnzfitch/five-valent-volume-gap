/-
Helper for Sections 4 to 6 of "The Three-Spin Limit of the Five-Valent Volume Operator": the sum
`X ⊗ 1 + 1 ⊗ Y` of two real symmetric matrices with orthonormal eigenbases, acting on matrices `ψ`.

* `EigBasis X x ξ`: the rows of `ξ` are an orthonormal eigenbasis of `X` with the eigenvalues `x`;
* `sumOp X Y ψ = X ψ + ψ Y`, `sqn ψ = ∑ ψ i j ^ 2`, `invHat ξ χ ψ = ξ ψ χᵀ`;
* `solve`: the solution `p + φ` of `sumOp X Y ψ = r` with the resonant part `h`, its norm
  (`sqn_solve_le`) and its rows (`solve_apply`).
-/
import VolumeGap.StarkSpectrum

namespace ThreeSpin

open Matrix Finset VolumeGap

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- The rows of `ξ` are an orthonormal eigenbasis of the symmetric matrix `X`. -/
structure EigBasis (X : Matrix ι ι ℝ) (x : ι → ℝ) (ξ : Matrix ι ι ℝ) : Prop where
  symm : Xᵀ = X
  eig : ξ * X = diagonal x * ξ
  left : ξ * ξᵀ = 1
  right : ξᵀ * ξ = 1

lemma EigBasis.of_family {X : Matrix ι ι ℝ} {x : ι → ℝ} {ξ : ι → ι → ℝ} (hX : X.IsHermitian)
    (h1 : ∀ k, X *ᵥ ξ k = x k • ξ k) (h2 : ∀ k l, ξ k ⬝ᵥ ξ l = if k = l then 1 else 0)
    (h3 : ∀ i j, ∑ k, ξ k i * ξ k j = if i = j then 1 else 0) : EigBasis X x (Matrix.of ξ) := by
  have hs : Xᵀ = X := hX.isSymm
  refine ⟨hs, ?_, ?_, ?_⟩
  · ext k i
    rw [diagonal_mul]
    have := congrFun (h1 k) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, of_apply, ← this]
    refine sum_congr rfl fun j _ => ?_
    rw [of_apply, mul_comm, show X j i = X i j from congrFun (congrFun hs i) j]
  · ext k l
    rw [mul_apply, one_apply]
    exact h2 k l
  · ext i j
    rw [mul_apply, one_apply]
    exact h3 i j

variable {X : Matrix ι ι ℝ} {Y : Matrix κ κ ℝ} {x : ι → ℝ} {y : κ → ℝ} {ξ : Matrix ι ι ℝ}
  {χ : Matrix κ κ ℝ}

/-- `X ⊗ 1 + 1 ⊗ Y` on matrices. -/
def sumOp (X : Matrix ι ι ℝ) (Y : Matrix κ κ ℝ) (ψ : Matrix ι κ ℝ) : Matrix ι κ ℝ := X * ψ + ψ * Y

/-- The squared norm. -/
def sqn (ψ : Matrix ι κ ℝ) : ℝ := ∑ i, ∑ j, ψ i j ^ 2

omit [DecidableEq ι] [DecidableEq κ] in
lemma sqn_nonneg (ψ : Matrix ι κ ℝ) : 0 ≤ sqn ψ := by unfold sqn; positivity

omit [DecidableEq ι] [DecidableEq κ] in
lemma sqn_transpose (ψ : Matrix ι κ ℝ) : sqn ψᵀ = sqn ψ := by
  unfold sqn; rw [sum_comm]; rfl

omit [DecidableEq ι] [DecidableEq κ] in
lemma sqn_eq_trace (ψ : Matrix ι κ ℝ) : sqn ψ = (ψᵀ * ψ).trace := by
  unfold sqn trace
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [diag_apply, mul_apply]
  exact sum_congr rfl fun i _ => by rw [transpose_apply, sq]

omit [DecidableEq κ] in
lemma sqn_mul_left {A : Matrix ι ι ℝ} (h : Aᵀ * A = 1) (ψ : Matrix ι κ ℝ) :
    sqn (A * ψ) = sqn ψ := by
  rw [sqn_eq_trace, sqn_eq_trace, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Aᵀ, h,
    Matrix.one_mul]

omit [DecidableEq ι] in
lemma sqn_mul_right {A : Matrix κ κ ℝ} (h : A * Aᵀ = 1) (ψ : Matrix ι κ ℝ) :
    sqn (ψ * A) = sqn ψ := by
  rw [← sqn_transpose, transpose_mul, sqn_mul_left (by rw [transpose_transpose, h]), sqn_transpose]

/-- The coefficients in the product eigenbasis. -/
def invHat (ξ : Matrix ι ι ℝ) (χ : Matrix κ κ ℝ) (ψ : Matrix ι κ ℝ) : Matrix ι κ ℝ := ξ * ψ * χᵀ

/-- The matrix with given coefficients. -/
def unhat (ξ : Matrix ι ι ℝ) (χ : Matrix κ κ ℝ) (c : Matrix ι κ ℝ) : Matrix ι κ ℝ := ξᵀ * c * χ

lemma hat_unhat (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (c : Matrix ι κ ℝ) :
    invHat ξ χ (unhat ξ χ c) = c := by
  unfold invHat unhat
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hχ.left, Matrix.mul_one, ← Matrix.mul_assoc, hξ.left,
    Matrix.one_mul]

lemma unhat_hat (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (c : Matrix ι κ ℝ) :
    unhat ξ χ (invHat ξ χ c) = c := by
  unfold invHat unhat
  rw [Matrix.mul_assoc, Matrix.mul_assoc, hχ.right, Matrix.mul_one, ← Matrix.mul_assoc, hξ.right,
    Matrix.one_mul]

lemma sqn_hat (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (ψ : Matrix ι κ ℝ) :
    sqn (invHat ξ χ ψ) = sqn ψ := by
  unfold invHat
  rw [sqn_mul_right (by rw [transpose_transpose, hχ.right]), sqn_mul_left hξ.right]

lemma sqn_unhat (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (ψ : Matrix ι κ ℝ) :
    sqn (unhat ξ χ ψ) = sqn ψ := by
  rw [← sqn_hat hξ hχ (unhat ξ χ ψ), hat_unhat hξ hχ]

lemma hat_sumOp (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (ψ : Matrix ι κ ℝ) (k : ι) (l : κ) :
    invHat ξ χ (sumOp X Y ψ) k l = (x k + y l) * invHat ξ χ ψ k l := by
  have h1 : Y * χᵀ = χᵀ * diagonal y := by
    have := congrArg transpose hχ.eig
    rwa [transpose_mul, transpose_mul, hχ.symm, diagonal_transpose] at this
  have : invHat ξ χ (sumOp X Y ψ) = diagonal x * invHat ξ χ ψ + invHat ξ χ ψ * diagonal y := by
    unfold invHat sumOp
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc, hξ.eig]
    congr 1
    · simp only [Matrix.mul_assoc]
    · simp only [Matrix.mul_assoc]; rw [h1]
  rw [this, Matrix.add_apply, diagonal_mul, mul_diagonal]; ring

lemma hat_injective (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) {ψ φ : Matrix ι κ ℝ}
    (h : invHat ξ χ ψ = invHat ξ χ φ) : ψ = φ := by
  rw [← unhat_hat hξ hχ ψ, h, unhat_hat hξ hχ]

omit [DecidableEq ι] [DecidableEq κ] in
lemma unhat_apply (c : Matrix ι κ ℝ) (i : ι) (j : κ) :
    unhat ξ χ c i j = ∑ l, χ l j * ∑ k, ξ k i * c k l := by
  unfold unhat
  rw [mul_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [mul_apply, mul_comm]; rfl

omit [DecidableEq ι] in
/-- Parseval in the second coordinate only, for one row. -/
lemma sum_row_unhat (hχ : EigBasis Y y χ) (c : Matrix ι κ ℝ) (i : ι) :
    ∑ j, unhat ξ χ c i j ^ 2 = ∑ l, (∑ k, ξ k i * c k l) ^ 2 := by
  have h := sqn_mul_right (ι := Unit) hχ.left
    (Matrix.of fun (_ : Unit) (l : κ) => ∑ k, ξ k i * c k l)
  unfold sqn at h
  simp only [univ_unique, sum_singleton, of_apply] at h
  rw [← h]
  refine sum_congr rfl fun j _ => ?_
  rw [unhat_apply, mul_apply]
  exact congrArg (· ^ 2) (sum_congr rfl fun l _ => by rw [of_apply, mul_comm])

/-! ### Solutions with a given resonant part -/

/-- The match of the nodes: `x (ν l) = - y l`, and all other sums are at least two in modulus. -/
structure NodeMatch (x : ι → ℝ) (y : κ → ℝ) (ν : κ → ι) : Prop where
  res : ∀ l, x (ν l) + y l = 0
  gap : ∀ k l, k ≠ ν l → 4 ≤ (x k + y l) ^ 2

/-- The coefficients of the solution with the resonant part `h`. -/
noncomputable def solveHat (x : ι → ℝ) (y : κ → ℝ) (ν : κ → ι) (ξ : Matrix ι ι ℝ) (χ : Matrix κ κ ℝ)
    (r : Matrix ι κ ℝ) (h : κ → ℝ) : Matrix ι κ ℝ :=
  Matrix.of fun k l => if k = ν l then h l else invHat ξ χ r k l / (x k + y l)

/-- The solution `p + φ` with the resonant part `h`. -/
noncomputable def solve (x : ι → ℝ) (y : κ → ℝ) (ν : κ → ι) (ξ : Matrix ι ι ℝ) (χ : Matrix κ κ ℝ)
    (r : Matrix ι κ ℝ) (h : κ → ℝ) : Matrix ι κ ℝ := unhat ξ χ (solveHat x y ν ξ χ r h)

variable {ν : κ → ι}

lemma sumOp_solve (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (hν : NodeMatch x y ν)
    (ψ₀ : Matrix ι κ ℝ) (h : κ → ℝ) :
    sumOp X Y (solve x y ν ξ χ (sumOp X Y ψ₀) h) = sumOp X Y ψ₀ := by
  refine hat_injective hξ hχ ?_
  ext k l
  rw [hat_sumOp hξ hχ, solve, hat_unhat hξ hχ, solveHat, of_apply]
  by_cases hk : k = ν l
  · rw [hat_sumOp hξ hχ, hk, hν.res]; ring
  · rw [ite_eq_right hk]
    have : x k + y l ≠ 0 := fun h0 => by have := hν.gap k l hk; rw [h0] at this; norm_num at this
    field_simp

/-- Every solution is of this form. -/
lemma solve_hat (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (hν : NodeMatch x y ν)
    (ψ : Matrix ι κ ℝ) :
    solve x y ν ξ χ (sumOp X Y ψ) (fun l => invHat ξ χ ψ (ν l) l) = ψ := by
  refine hat_injective hξ hχ ?_
  ext k l
  rw [solve, hat_unhat hξ hχ, solveHat, of_apply]
  by_cases hk : k = ν l
  · rw [ite_eq_left hk, hk]
  · rw [ite_eq_right hk, hat_sumOp hξ hχ]
    have : x k + y l ≠ 0 := fun h0 => by have := hν.gap k l hk; rw [h0] at this; norm_num at this
    field_simp

omit [DecidableEq κ] in
/-- The part of the squared norm off the resonance. -/
lemma sum_off_le (hν : NodeMatch x y ν) (c : Matrix ι κ ℝ) :
    ∑ k, ∑ l, (if k = ν l then 0 else (c k l / (x k + y l)) ^ 2) ≤ 1 / 4 * sqn c := by
  unfold sqn
  rw [mul_sum]
  refine sum_le_sum fun k _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun l _ => ?_
  by_cases hk : k = ν l
  · rw [ite_eq_left hk]; positivity
  · rw [ite_eq_right hk, div_pow, div_le_iff₀ (by linarith [hν.gap k l hk])]
    nlinarith [hν.gap k l hk, sq_nonneg (c k l)]

lemma sqn_solve_le (hξ : EigBasis X x ξ) (hχ : EigBasis Y y χ) (hν : NodeMatch x y ν)
    (r : Matrix ι κ ℝ) (h : κ → ℝ) :
    sqn (solve x y ν ξ χ r h) ≤ 1 / 4 * sqn r + ∑ l, h l ^ 2 := by
  rw [solve, sqn_unhat hξ hχ, ← sqn_hat hξ hχ r]
  refine le_trans (le_of_eq ?_) (add_le_add_left (sum_off_le hν (invHat ξ χ r)) _)
  have : ∑ l, h l ^ 2 = ∑ k, ∑ l, if k = ν l then h l ^ 2 else 0 := by
    rw [sum_comm]; simp
  rw [this, sqn, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun l _ => ?_
  rw [solveHat, of_apply]
  split_ifs <;> ring

omit [DecidableEq κ] in
/-- The rows of the solution. -/
lemma solve_apply (r : Matrix ι κ ℝ) (h : κ → ℝ) (i : ι) (j : κ) :
    solve x y ν ξ χ r h i j = ∑ l, χ l j * (ξ (ν l) i * h l +
      ∑ k ∈ univ.erase (ν l), ξ k i * (invHat ξ χ r k l / (x k + y l))) := by
  rw [solve, unhat_apply]
  refine sum_congr rfl fun l _ => ?_
  rw [← add_sum_erase _ _ (mem_univ (ν l))]
  congr 2
  · rw [solveHat, of_apply, ite_eq_left rfl]
  · refine sum_congr rfl fun k hk => ?_
    rw [solveHat, of_apply, ite_eq_right (ne_of_mem_erase hk)]

lemma sum_row_solve (hχ : EigBasis Y y χ) (r : Matrix ι κ ℝ) (h : κ → ℝ) (i : ι) :
    ∑ j, solve x y ν ξ χ r h i j ^ 2 = ∑ l, (ξ (ν l) i * h l +
      ∑ k ∈ univ.erase (ν l), ξ k i * (invHat ξ χ r k l / (x k + y l))) ^ 2 := by
  rw [solve, sum_row_unhat hχ]
  refine sum_congr rfl fun l _ => ?_
  rw [← add_sum_erase _ _ (mem_univ (ν l))]
  congr 2
  · rw [solveHat, of_apply, ite_eq_left rfl]
  · refine sum_congr rfl fun k hk => ?_
    rw [solveHat, of_apply, ite_eq_right (ne_of_mem_erase hk)]

end ThreeSpin
