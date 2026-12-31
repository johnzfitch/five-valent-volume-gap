/-
"The Volume Gap at Five-Valent Vertices", Lemma 5.1 (even chains), complete: the block `B`, its inverse, the
determinant of the chain, and its eigenvalues `±σ`, `σ` the singular values of `B`, with multiplicities. The two
bounds of `q_min` are in `EvenChain.lean`; `even_chain` collects the whole lemma.
-/
import VolumeGap.EvenChain
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

namespace VolumeGap

open Matrix Finset Module.End Polynomial

/-! ### The spectrum of `(0 B; C 0)` -/

section Block

variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- `det (x - (0 B; C 0)) = det (x² - B C)`. -/
theorem charpoly_offDiagonal (B C : Matrix n n R) :
    (fromBlocks 0 B C 0).charpoly = (B * C).charpoly.comp (X ^ 2) := by
  have hX : charmatrix (0 : Matrix n n R) = scalar n (X : R[X]) := by simp [charmatrix]
  set b : Matrix n n R[X] := B.map Polynomial.C
  set c : Matrix n n R[X] := C.map Polynomial.C
  have hbc : ∀ i j, (b * c) i j = Polynomial.C ((B * C) i j) := fun i j => by
    rw [← map_apply (f := Polynomial.C) (M := B * C), Matrix.map_mul]
  have h1 : (B * C).charpoly.comp (X ^ 2) = det (scalar n ((X : R[X]) ^ 2) - b * c) := by
    rw [Matrix.charpoly, ← coe_compRingHom_apply, RingHom.map_det]
    congr 1
    ext i j : 2
    rw [RingHom.mapMatrix_apply, map_apply, charmatrix_apply, coe_compRingHom_apply, sub_comp, Matrix.sub_apply,
      hbc, C_comp, scalar_apply]
    congr 1
    by_cases h : i = j
    · subst h; simp
    · simp [diagonal_apply_ne _ h]
  have h2 : charmatrix (fromBlocks 0 B C 0) * fromBlocks (scalar n (X : R[X])) 0 c 1 =
      fromBlocks (scalar n ((X : R[X]) ^ 2) - b * c) (-b) 0 (scalar n (X : R[X])) := by
    rw [charmatrix_fromBlocks, hX, fromBlocks_multiply]
    congr 1
    · rw [← map_mul, ← sq, Matrix.neg_mul, sub_eq_add_neg]
    · simp [b]
    · rw [Matrix.neg_mul, ← (scalar_commute (X : R[X]) (fun r => Commute.all _ _) c).eq]
      simp [c]
    · simp
  have h3 := congrArg det h2
  rw [det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁, det_one, mul_one] at h3
  have h4 : (scalar n (X : R[X])).det = X ^ Fintype.card n := by simp
  rw [h4] at h3
  rw [h1, Matrix.charpoly]
  exact (isRegular_X_pow _).right h3

end Block

/-! ### The block of the chain -/

/-- The lower bidiagonal matrix `B` of Lemma 5.1, with diagonal `c₁, c₃, …` and subdiagonal `c₂, c₄, …`. -/
def chainB (K : ℕ) (c : ℕ → ℝ) : Matrix (Fin K) (Fin K) ℝ := fun i j =>
  if (i : ℕ) = j then c (2 * i + 1) else if (i : ℕ) = j + 1 then c (2 * i) else 0

/-- The sites "odd, then even": the site `2i + 1` of the paper (index `2i`), then the site `2i + 2`. -/
def oddEven (K : ℕ) : Fin K ⊕ Fin K ≃ Fin (2 * K) where
  toFun := Sum.elim (fun i => ⟨2 * i, by omega⟩) fun i => ⟨2 * i + 1, by omega⟩
  invFun k := if (k : ℕ) % 2 = 0 then Sum.inl ⟨k / 2, by omega⟩ else Sum.inr ⟨k / 2, by omega⟩
  left_inv := by
    rintro (i | i)
    · change (if 2 * (i : ℕ) % 2 = 0 then (Sum.inl ⟨2 * (i : ℕ) / 2, by omega⟩ : Fin K ⊕ Fin K)
        else Sum.inr ⟨2 * (i : ℕ) / 2, by omega⟩) = _
      rw [ite_eq_left (by omega)]
      exact congrArg _ (Fin.ext (by change 2 * (i : ℕ) / 2 = i; omega))
    · change (if (2 * (i : ℕ) + 1) % 2 = 0 then (Sum.inl ⟨(2 * (i : ℕ) + 1) / 2, by omega⟩ : Fin K ⊕ Fin K)
        else Sum.inr ⟨(2 * (i : ℕ) + 1) / 2, by omega⟩) = _
      rw [ite_eq_right (by omega)]
      exact congrArg _ (Fin.ext (by change (2 * (i : ℕ) + 1) / 2 = i; omega))
  right_inv k := by
    dsimp only
    split_ifs with h
    · exact Fin.ext (by change 2 * ((k : ℕ) / 2) = k; omega)
    · exact Fin.ext (by change 2 * ((k : ℕ) / 2) + 1 = k; omega)

variable {K : ℕ} {c : ℕ → ℝ}

/-- **Lemma 5.1**: in the order odd-then-even the chain is `(0 B; Bᵀ 0)`. -/
theorem jacobi_oddEven (K : ℕ) (c : ℕ → ℝ) :
    (jacobi (2 * K) c).submatrix (oddEven K) (oddEven K) =
      fromBlocks 0 (chainB K c) (chainB K c)ᵀ 0 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j
  · change (if 2 * (j : ℕ) = 2 * (i : ℕ) + 1 then c (2 * j) else
      if 2 * (i : ℕ) = 2 * (j : ℕ) + 1 then c (2 * i) else 0) = 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  · change (if 2 * (j : ℕ) + 1 = 2 * (i : ℕ) + 1 then c (2 * j + 1) else
      if 2 * (i : ℕ) = 2 * (j : ℕ) + 1 + 1 then c (2 * i) else 0) =
        if (i : ℕ) = j then c (2 * i + 1) else if (i : ℕ) = j + 1 then c (2 * i) else 0
    split_ifs with h1 h2 h3 <;> first | rfl | omega | (rw [show (j : ℕ) = i by omega])
  · change (if 2 * (j : ℕ) = 2 * (i : ℕ) + 1 + 1 then c (2 * j) else
      if 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1 then c (2 * i + 1) else 0) =
        if (j : ℕ) = i then c (2 * j + 1) else if (j : ℕ) = i + 1 then c (2 * j) else 0
    split_ifs with h1 h2 h3 <;> first | rfl | omega | (rw [show (j : ℕ) = i by omega])
  · change (if 2 * (j : ℕ) + 1 = 2 * (i : ℕ) + 1 + 1 then c (2 * j + 1) else
      if 2 * (i : ℕ) + 1 = 2 * (j : ℕ) + 1 + 1 then c (2 * i + 1) else 0) = 0
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]

lemma det_chainB (K : ℕ) (c : ℕ → ℝ) : (chainB K c).det = ∏ i : Fin K, c (2 * i + 1) := by
  rw [det_of_isLowerTriangular]
  · exact prod_congr rfl fun i _ => by simp [chainB]
  · intro i j hij
    have : (i : ℕ) < j := hij
    rw [chainB, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- The characteristic polynomial of the chain is that of `Bᵀ B` at `x²`. -/
theorem charpoly_even_chain (K : ℕ) (c : ℕ → ℝ) :
    (jacobi (2 * K) c).charpoly = ((chainB K c)ᵀ * chainB K c).charpoly.comp (X ^ 2) := by
  have h := charpoly_reindex (oddEven K).symm (jacobi (2 * K) c)
  rw [reindex_apply, Equiv.symm_symm, jacobi_oddEven, charpoly_offDiagonal, charpoly_mul_comm] at h
  exact h.symm

/-- **Lemma 5.1**, the determinant: `det J = (-1)^K ∏ c_odd²`. -/
theorem det_even_chain (K : ℕ) (c : ℕ → ℝ) :
    (jacobi (2 * K) c).det = (-1) ^ K * ∏ i : Fin K, c (2 * i + 1) ^ 2 := by
  rw [det_eq_sign_charpoly_coeff, charpoly_even_chain, coeff_zero_eq_eval_zero, eval_comp, eval_pow, eval_X,
    zero_pow two_ne_zero, ← coeff_zero_eq_eval_zero]
  have h := det_eq_sign_charpoly_coeff ((chainB K c)ᵀ * chainB K c)
  rw [det_mul, det_transpose, det_chainB, ← sq, ← prod_pow, Fintype.card_fin] at h
  rw [h, ← mul_assoc, ← pow_add, Fintype.card_fin, ← two_mul, pow_mul]

/-- The singular values of `B`: the square roots of the eigenvalues of `Bᵀ B`, with multiplicities. -/
noncomputable def chainSigma (K : ℕ) (c : ℕ → ℝ) (i : Fin K) : ℝ :=
  √((isHermitian_conjTranspose_mul_self (chainB K c)).eigenvalues i)

/-- **Lemma 5.1**, the eigenvalues with multiplicities: `det (x - J) = ∏ (x - σ_i)(x + σ_i)`. -/
theorem charpoly_even_chain_prod (K : ℕ) (c : ℕ → ℝ) :
    (jacobi (2 * K) c).charpoly = ∏ i, (X - C (chainSigma K c i)) * (X + C (chainSigma K c i)) := by
  have h := (isHermitian_conjTranspose_mul_self (chainB K c)).charpoly_eq
  have e : (chainB K c)ᵀ * chainB K c = (chainB K c)ᴴ * chainB K c := by
    rw [conjTranspose_eq_transpose_of_trivial]
  rw [charpoly_even_chain, e, h, Polynomial.prod_comp]
  refine prod_congr rfl fun i _ => ?_
  have h0 := eigenvalues_conjTranspose_mul_self_nonneg (chainB K c) i
  have hs : chainSigma K c i ^ 2 = (isHermitian_conjTranspose_mul_self (chainB K c)).eigenvalues i :=
    Real.sq_sqrt h0
  rw [sub_comp, X_comp, C_comp]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← hs, C_pow]
  ring

lemma hasEigenvalue_iff_isRoot {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {μ : ℝ} :
    HasEigenvalue (toLin' M) μ ↔ M.charpoly.IsRoot μ := by
  rw [hasEigenvalue_iff_isRoot_charpoly, charpoly_toLin']

/-- **Lemma 5.1**: `μ` is an eigenvalue of the chain if and only if `μ²` is one of `Bᵀ B`. -/
theorem hasEigenvalue_even_chain (K : ℕ) (c : ℕ → ℝ) (μ : ℝ) :
    HasEigenvalue (toLin' (jacobi (2 * K) c)) μ ↔
      HasEigenvalue (toLin' ((chainB K c)ᵀ * chainB K c)) (μ ^ 2) := by
  rw [hasEigenvalue_iff_isRoot, hasEigenvalue_iff_isRoot, charpoly_even_chain, IsRoot.def, IsRoot.def, eval_comp,
    eval_pow, eval_X]

/-- **Lemma 5.1**, the inverse of the block: `(B⁻¹)_{ij} = (-1)^{i-j} E_{ij}`. -/
theorem chainB_inv (hc : ∀ i < K, c (2 * i + 1) ≠ 0) :
    (chainB K c)⁻¹ = Matrix.of fun i j : Fin K => (-1) ^ ((i : ℕ) + j) * chainE c i j := by
  refine inv_eq_right_inv ?_
  ext i j
  set r : ℕ → ℝ := fun k => if k = j then 1 else 0 with hr
  have hsol : ∀ k < K, chainSol c r K (k + 1) = (-1) ^ (k + (j : ℕ)) * chainE c k j := fun k hk => by
    rw [chainSol_succ c r hk]
    simp only [hr, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range]
    split_ifs with h
    · rfl
    · rw [chainE_of_lt c (by omega), mul_zero]
  have hspec := chainSol_spec (r := r) hc i i.2
  have h1 : (1 : Matrix (Fin K) (Fin K) ℝ) i j = r i := by
    rw [Matrix.one_apply, hr]; simp only [Fin.ext_iff]
  rw [h1, ← hspec, Matrix.mul_apply, hsol i i.2]
  simp only [of_apply]
  by_cases h0 : (i : ℕ) = 0
  · rw [sum_eq_single i]
    · rw [show chainSol c r K i = 0 by simp [chainSol, h0]]
      simp [chainB]
    · intro k _ hk
      have : (k : ℕ) ≠ i := fun h => hk (Fin.ext h)
      rw [chainB, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]
    · simp
  · obtain ⟨l, hl⟩ : ∃ l : Fin K, (i : ℕ) = l + 1 := ⟨⟨i - 1, by omega⟩, by simp only; omega⟩
    have hil : i ≠ l := fun h => by rw [h] at hl; omega
    rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_erase.2 ⟨hil.symm, mem_univ l⟩),
      sum_eq_zero, add_zero]
    · rw [chainB, chainB, ite_eq_left rfl, ite_eq_right (by omega), ite_eq_left hl]
      have := hsol l l.2
      rw [← hl] at this
      rw [this]; ring
    · intro k hk
      simp only [mem_erase, mem_univ, and_true] at hk
      have a1 : (k : ℕ) ≠ i := fun h => hk.2 (Fin.ext h)
      have a2 : (k : ℕ) ≠ l := fun h => hk.1 (Fin.ext h)
      rw [chainB, ite_eq_right (by omega), ite_eq_right (by omega), zero_mul]

/-- **Lemma 5.1 (even chains)**, complete. For a chain with `2K ≥ 2` sites and positive links: it is invertible;
its eigenvalues are exactly `±σ`, `σ > 0` a singular value of `B` (`σ²` an eigenvalue of `Bᵀ B`), with
multiplicities as the characteristic polynomial says; `(B⁻¹)_{ij} = (-1)^{i-j} E_{ij}`; and
`1 / ‖E‖_F ≤ q_min ≤ 1 / max E_{ij} ≤ 1 / E_{K1}` (the indices of `E` are counted from `0` here). -/
theorem even_chain (hK : 0 < K) (hc : ∀ k, 1 ≤ k → k < 2 * K → 0 < c k) :
    IsUnit (jacobi (2 * K) c) ∧
    (∀ μ : ℝ, HasEigenvalue (toLin' (jacobi (2 * K) c)) μ ↔
      ∃ σ : ℝ, 0 < σ ∧ HasEigenvalue (toLin' ((chainB K c)ᵀ * chainB K c)) (σ ^ 2) ∧ (μ = σ ∨ μ = -σ)) ∧
    (jacobi (2 * K) c).charpoly = ∏ i, (X - C (chainSigma K c i)) * (X + C (chainSigma K c i)) ∧
    ((chainB K c)⁻¹ = Matrix.of fun i j : Fin K => (-1) ^ ((i : ℕ) + j) * chainE c i j) ∧
    1 / √(chainESq c K) ≤ qmin (jacobi (2 * K) c) ∧
    (∃ i j : Fin K, (∀ i' j' : Fin K, chainE c i' j' ≤ chainE c i j) ∧
      qmin (jacobi (2 * K) c) ≤ 1 / chainE c i j ∧ 1 / chainE c i j ≤ 1 / chainE c (K - 1) 0) := by
  have hdet : (jacobi (2 * K) c).det ≠ 0 := by
    rw [det_even_chain]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.2 fun i _ => ?_)
    exact pow_ne_zero _ (hc _ (by omega) (by omega)).ne'
  refine ⟨(isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet), fun μ => ?_, charpoly_even_chain_prod K c,
    chainB_inv fun i hi => (hc _ (by omega) (by omega)).ne', one_div_le_qmin_even_chain hK hc, ?_⟩
  · rw [hasEigenvalue_even_chain]
    constructor
    · intro h
      have h0 : μ ≠ 0 := by
        rintro rfl
        rw [← hasEigenvalue_even_chain, hasEigenvalue_iff_mulVec] at h
        obtain ⟨x, hx, h⟩ := h
        rw [zero_smul] at h
        exact hdet (exists_mulVec_eq_zero_iff.1 ⟨x, hx, h⟩)
      refine ⟨|μ|, abs_pos.2 h0, by rwa [sq_abs], ?_⟩
      rcases abs_choice μ with e | e
      · exact Or.inl e.symm
      · exact Or.inr (by rw [e, neg_neg])
    · rintro ⟨σ, -, h, rfl | rfl⟩
      · exact h
      · rwa [neg_sq]
  · have : Nonempty (Fin K × Fin K) := ⟨⟨0, hK⟩, ⟨0, hK⟩⟩
    obtain ⟨⟨i, j⟩, hij⟩ := Finite.exists_max fun p : Fin K × Fin K => chainE c p.1 p.2
    have h1 : chainE c (K - 1) 0 ≤ chainE c i j := hij (⟨K - 1, by omega⟩, ⟨0, hK⟩)
    have h0 : 0 < chainE c (K - 1) 0 := chainE_pos hc (Nat.zero_le _) (by omega)
    have hle : (j : ℕ) ≤ i := by
      by_contra hlt
      rw [chainE_of_lt c (not_le.1 hlt)] at h1
      exact absurd h0 (not_lt.2 h1)
    exact ⟨i, j, fun i' j' => hij (i', j'), qmin_even_chain_le hc hle i.2, one_div_le_one_div_of_le h0 h1⟩

end VolumeGap
