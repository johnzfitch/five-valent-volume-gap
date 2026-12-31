/-
"The Volume Gap at Five-Valent Vertices", Theorem 11.2 (the su(2) ladder without defect): the matrix `W`,
the chains `J_x(S)` and `J(κ)`, and the action of `W` level by level.
-/
import VolumeGap.LadderSplitCore

namespace VolumeGap

open Matrix Finset Module.End

/-! ### Definitions -/

/-- `J_x` in the spin `N / 2`: the zero-diagonal Jacobi matrix on `d = -N/2, …, N/2`, the site number `i`
being `d = i - N/2`, with the link `ℓ(d) = √((N/2 - d)(N/2 + d + 1)) / 2` between `d` and `d + 1`. -/
noncomputable def jxChain (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  jacobi (N + 1) fun k => jxLink ((N : ℝ) / 2) ((k : ℝ) - 1 - N / 2)

/-- The link `√(κ - d(d + 1)/4)` of the chain `J(κ)` between `d` and `d + 1`. -/
noncomputable def ladderLink (κ d : ℝ) : ℝ := √(κ - d * (d + 1) / 4)

/-- The chain `J(κ)` on `d = -N/2, …, N/2`, the site number `i` being `d = i - N/2`: the zero-diagonal
Jacobi matrix with the links `√(κ - d(d + 1)/4)`. -/
noncomputable def ladderChain (N : ℕ) (κ : ℝ) : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  jacobi (N + 1) fun k => ladderLink κ ((k : ℝ) - 1 - N / 2)

/-- The bipartite block of `J(κ)`: rows are the sites of even number, columns those of odd number. -/
noncomputable def ladderBlock (N : ℕ) (κ : ℝ) :
    Matrix {i : Fin (N + 1) // Even (i : ℕ)} {i : Fin (N + 1) // ¬Even (i : ℕ)} ℝ :=
  (ladderChain N κ).submatrix Subtype.val Subtype.val

/-- `∑_k M_k` on `V_0 ⊕ ⋯ ⊕ V_{t+1}`, `V_k = ℝ^{n k}`: the block from `V_k` to `V_{k+1}` is `M k`. -/
def ladderRaise {t : ℕ} {n : ℕ → ℕ} (M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ) :
    Matrix (Σ k : Fin (t + 2), Fin (n k)) (Σ k : Fin (t + 2), Fin (n k)) ℝ := fun x y =>
  if h : (x.1 : ℕ) = y.1 + 1 then M y.1 (Fin.cast (congrArg n h) x.2) y.2 else 0

/-- `W = ∑_k (M_k + M_kᵀ)` on `V_0 ⊕ ⋯ ⊕ V_{t+1}`, `V_k = ℝ^{n k}`. -/
def ladderMatrix {t : ℕ} {n : ℕ → ℕ} (M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ) :
    Matrix (Σ k : Fin (t + 2), Fin (n k)) (Σ k : Fin (t + 2), Fin (n k)) ℝ :=
  ladderRaise M + (ladderRaise M)ᵀ

/-! ### The chains -/

/-- `J(s(s + 1)/4) = J_x(s)`. -/
theorem ladderChain_bottom_aux (N : ℕ) :
    ladderChain N ((N : ℝ) / 2 * ((N : ℝ) / 2 + 1) / 4) = jxChain N := by
  unfold ladderChain jxChain
  congr 1
  funext k
  unfold ladderLink jxLink
  rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_div' _ (by positivity),
    Real.sqrt_sq (by norm_num)]
  congr 1
  ring

/-- `J(κ)` has no entry between two sites of the same parity, so it consists of its bipartite block and
the transpose of the block. -/
theorem ladderChain_eq_fromBlocks (N : ℕ) (κ : ℝ) :
    (ladderChain N κ).submatrix (Equiv.sumCompl fun i : Fin (N + 1) => Even (i : ℕ))
        (Equiv.sumCompl fun i : Fin (N + 1) => Even (i : ℕ)) =
      fromBlocks 0 (ladderBlock N κ) (ladderBlock N κ)ᵀ 0 := by
  have hb : ∀ i j : Fin (N + 1), (Even (i : ℕ) ↔ Even (j : ℕ)) → ladderChain N κ i j = 0 := fun i j h =>
    jacobi_bipartite _ _ i j (by unfold oddSite; simp only [← Nat.not_even_iff_odd, h])
  have hs : ∀ i j : Fin (N + 1), ladderChain N κ i j = ladderChain N κ j i := fun i j =>
    (congrFun₂ (jacobi_isHermitian (N + 1) fun k => ladderLink κ ((k : ℝ) - 1 - N / 2)).isSymm j i)
  ext (i | i) (j | j)
  · exact hb _ _ (iff_of_true i.2 j.2)
  · rfl
  · exact hs _ _
  · exact hb _ _ (iff_of_false i.2 j.2)

/-! ### The action of the ladder, level by level -/

section Action

variable {t : ℕ} {n : ℕ → ℕ} {M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ}

lemma ladderRaise_level (x y : Σ k : Fin (t + 2), Fin (n k)) (h : ladderRaise M x y ≠ 0) :
    (x.1 : ℕ) = y.1 + 1 := by
  by_contra hne
  exact h (dite_eq_right hne)

lemma ladderRaise_mulVec_succ (x : (Σ k : Fin (t + 2), Fin (n k)) → ℝ) (j : ℕ) (hj : j + 1 < t + 2)
    (i : Fin (n (j + 1))) :
    (ladderRaise M *ᵥ x) ⟨⟨j + 1, hj⟩, i⟩ = (M j *ᵥ fun a => x ⟨⟨j, by omega⟩, a⟩) i := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (⟨j, by omega⟩ : Fin (t + 2))]
  · refine sum_congr rfl fun a _ => ?_
    simp [ladderRaise]
  · intro b hb
    refine sum_eq_zero fun a _ => ?_
    have : ¬ (j + 1 = (b : ℕ) + 1) := fun h => hb (Fin.ext (by simp; omega))
    simp only [ladderRaise]
    rw [dite_eq_right this, zero_mul]

lemma ladderRaise_mulVec_zero (x : (Σ k : Fin (t + 2), Fin (n k)) → ℝ) (i : Fin (n 0)) :
    (ladderRaise M *ᵥ x) ⟨⟨0, by omega⟩, i⟩ = 0 := by
  refine sum_eq_zero fun y _ => ?_
  have : ¬ (0 = (y.1 : ℕ) + 1) := by omega
  simp only [ladderRaise]
  rw [dite_eq_right this, zero_mul]

lemma ladderRaise_transpose_mulVec (x : (Σ k : Fin (t + 2), Fin (n k)) → ℝ) (j : ℕ) (hj : j + 1 < t + 2)
    (i : Fin (n j)) :
    ((ladderRaise M)ᵀ *ᵥ x) ⟨⟨j, by omega⟩, i⟩ = ((M j)ᵀ *ᵥ fun a => x ⟨⟨j + 1, hj⟩, a⟩) i := by
  simp only [mulVec, dotProduct]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (⟨j + 1, hj⟩ : Fin (t + 2))]
  · refine sum_congr rfl fun a _ => ?_
    simp [ladderRaise]
  · intro b hb
    refine sum_eq_zero fun a _ => ?_
    have : ¬ ((b : ℕ) = j + 1) := fun h => hb (Fin.ext h)
    simp only [ladderRaise, transpose_apply]
    rw [dite_eq_right this, zero_mul]

lemma ladderRaise_transpose_mulVec_top (x : (Σ k : Fin (t + 2), Fin (n k)) → ℝ) (i : Fin (n (t + 1))) :
    ((ladderRaise M)ᵀ *ᵥ x) ⟨⟨t + 1, by omega⟩, i⟩ = 0 := by
  refine sum_eq_zero fun y _ => ?_
  have : ¬ ((y.1 : ℕ) = t + 1 + 1) := by omega
  simp only [ladderRaise, transpose_apply]
  rw [dite_eq_right this, zero_mul]

lemma dot_of_level {k : ℕ} (hk : k < t + 2) {x : (Σ k : Fin (t + 2), Fin (n k)) → ℝ}
    (hx : OnLevel (fun y : Σ k : Fin (t + 2), Fin (n k) => (y.1 : ℕ)) k x) :
    x ⬝ᵥ x = (fun a => x ⟨⟨k, hk⟩, a⟩) ⬝ᵥ fun a => x ⟨⟨k, hk⟩, a⟩ := by
  simp only [dotProduct]
  rw [Fintype.sum_sigma, Fintype.sum_eq_single (⟨k, hk⟩ : Fin (t + 2))]
  intro b hb
  exact sum_eq_zero fun a _ => by rw [hx ⟨b, a⟩ (fun h => hb (Fin.ext h)), zero_mul]

end Action

end VolumeGap
