/-
"The Volume Gap at Five-Valent Vertices", Proposition 4.5: at equal weights the operator is, up to sign, a
symmetric expression in the legs `2, 3, 4, 5`.
-/
import VolumeGap.OperatorGrid
import VolumeGap.NormalForm

namespace VolumeGap

open Matrix Finset Racah

/-! ### The characteristic polynomial under a unitary change of the index type -/

lemma charpoly_of_intertwine {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℂ} {B : Matrix n n ℂ} {W : Matrix m n ℂ} (h1 : W * Wᴴ = 1) (h2 : Wᴴ * W = 1)
    (h : A * W = W * B) : A.charpoly = B.charpoly := by
  have hc : Fintype.card m = Fintype.card n := by
    have := Matrix.trace_mul_comm W Wᴴ
    rw [h1, h2, trace_one, trace_one] at this
    exact_mod_cast this
  have hA : A = (W * B) * Wᴴ := by rw [← h, Matrix.mul_assoc, h1, Matrix.mul_one]
  have := charpoly_mul_comm' (W * B) Wᴴ
  rw [← hA, ← Matrix.mul_assoc, h2, Matrix.one_mul, hc] at this
  exact (Polynomial.isRegular_X_pow _).left.eq_iff.mp this

/-- The rotation of the four outer legs. -/
lemma charpoly_rotate (t : ℝ) (S b₀ b₁ b₂ b₃ : ℕ) :
    (gridMatrix t t S b₁ b₂ b₃ b₀).charpoly = (gridMatrix t t S b₀ b₁ b₂ b₃).charpoly := by
  set a : Fin 5 → ℕ := ![S, b₀, b₁, b₂, b₃] with ha
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_grid_basis t t a
  obtain ⟨V', h1', h2', h3', h4'⟩ := exists_grid_basis t t (a ∘ rot)
  set e := relabelEquiv5 a rot
  set U : Matrix (SpinIndex (a ∘ rot)) (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) ℂ :=
    V.submatrix e id with hU
  have hUU : Uᴴ * U = 1 := by
    rw [hU, conjTranspose_submatrix, submatrix_mul_equiv, h1]; exact submatrix_id_id 1
  have hUt : ∀ k, tot (a ∘ rot) k * U = 0 := fun k => by
    rw [tot_relabel, hU, submatrix_mul_equiv, h2]; rfl
  have col : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] {κ' : Type} [Fintype κ'] [DecidableEq κ']
      (X : Matrix (SpinIndex (a ∘ rot)) κ ℂ) (Y : Matrix (SpinIndex (a ∘ rot)) κ' ℂ),
      Xᴴ * X = 1 → (∀ j, ∃ w, (fun p => Y p j) = X *ᵥ w) → X * (Xᴴ * Y) = Y := by
    intro κ _ _ κ' _ _ X Y hX hY
    ext p j
    obtain ⟨w, hw⟩ := hY j
    have e1 : (X * (Xᴴ * Y)) p j = (X *ᵥ (Xᴴ *ᵥ fun p => Y p j)) p := by
      rw [mulVec_mulVec, ← Matrix.mul_assoc]; rfl
    have e2 : Xᴴ *ᵥ (X *ᵥ w) = w := by rw [mulVec_mulVec, hX, one_mulVec]
    rw [e1, hw, e2]
    exact (congrFun hw p).symm
  have hinvU : ∀ φ, (∀ k, tot (a ∘ rot) k *ᵥ φ = 0) → ∃ w, φ = U *ᵥ w := by
    intro φ hφ
    obtain ⟨w, hw⟩ := h3 (φ ∘ e.symm) fun k => by
      have := hφ k
      rw [tot_relabel] at this
      have h5 := relabel_mulVec a rot (tot a k) (φ ∘ e.symm)
      have h6 : (φ ∘ e.symm) ∘ e = φ := by ext x; simp
      rw [h6] at h5
      change (tot a k).submatrix e e *ᵥ φ = _ at h5
      rw [this] at h5
      ext x
      have h7 := congrFun h5 (e.symm x)
      have h8 : e (e.symm x) = x := e.apply_symm_apply x
      change (0 : ℂ) = (tot a k *ᵥ φ ∘ e.symm) (e (e.symm x)) at h7
      rw [h8] at h7
      exact h7.symm
    refine ⟨w, ?_⟩
    ext x
    have := congrFun hw (e x)
    simpa [hU, mulVec, dotProduct] using this
  have cU : ∀ j, ∃ w, (fun p => U p j) = V' *ᵥ w := fun j =>
    h3' _ fun k => by ext p; exact congrFun (congrFun (hUt k) p) j
  have cV : ∀ j, ∃ w, (fun p => V' p j) = U *ᵥ w := fun j =>
    hinvU _ fun k => by ext p; exact congrFun (congrFun (h2' k) p) j
  have k1 := col V' U h1' cU
  have k2 := col U V' hUU cV
  -- the operator on `U`
  have hN : (Complex.I • normalForm t t (a ∘ rot)) * U =
      U * (gridMatrix t t (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ)) := by
    have e1 : Complex.I • normalForm t t (a ∘ rot) =
        ((Complex.I * (-4 * Complex.I) * t) •
          (tripleProduct a 0 2 3 + tripleProduct a 0 4 1)).submatrix e e := by
      rw [normalForm, tripleProduct_relabel, tripleProduct_relabel, ← smul_add, smul_smul, smul_smul]
      rfl
    have e2 : Complex.I • normalForm t t a = (Complex.I * (-4 * Complex.I) * t) •
        (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) := by
      rw [normalForm, ← smul_add, smul_smul, smul_smul]
    have e3 : ((Complex.I * (-4 * Complex.I) * t) •
        (tripleProduct a 0 2 3 + tripleProduct a 0 4 1)) * V = (Complex.I • normalForm t t a) * V := by
      ext p j
      have hv : ∀ k, tot a k *ᵥ (fun p => V p j) = 0 := fun k => by
        ext p; exact congrFun (congrFun (h2 k) p) j
      have := congrFun (cyclic_on_inv a hv) p
      rw [e2, smul_mul, smul_mul, Matrix.smul_apply, Matrix.smul_apply]
      exact congrArg _ this.symm
    rw [e1, hU, submatrix_mul_equiv, e3, h4]
    rfl
  set G := (gridMatrix t t (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ))
  set G' := (gridMatrix t t ((a ∘ rot) 0) ((a ∘ rot) 1) ((a ∘ rot) 2) ((a ∘ rot) 3)
    ((a ∘ rot) 4)).map (fun x : ℝ => (x : ℂ))
  have key : G'.charpoly = G.charpoly := by
    refine charpoly_of_intertwine (W := V'ᴴ * U) ?_ ?_ ?_
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, k2, h1']
    · rw [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc, k1, hUU]
    · calc G' * (V'ᴴ * U) = V'ᴴ * (V' * G') * (V'ᴴ * U) := by
            rw [← Matrix.mul_assoc V'ᴴ V', h1', Matrix.one_mul]
        _ = V'ᴴ * ((Complex.I • normalForm t t (a ∘ rot)) * (V' * (V'ᴴ * U))) := by
            rw [← h4']; simp only [Matrix.mul_assoc]
        _ = V'ᴴ * U * G := by rw [k1, hN, Matrix.mul_assoc]
  have r1 : G'.charpoly = ((gridMatrix t t S b₁ b₂ b₃ b₀).charpoly).map (algebraMap ℝ ℂ) :=
    charpoly_map _ (algebraMap ℝ ℂ)
  have r2 : G.charpoly = ((gridMatrix t t S b₀ b₁ b₂ b₃).charpoly).map (algebraMap ℝ ℂ) :=
    charpoly_map _ (algebraMap ℝ ℂ)
  rw [r1, r2] at key
  exact Polynomial.map_injective _ (algebraMap ℝ ℂ).injective key

lemma charpoly_swap (t : ℝ) (S b₀ b₁ b₂ b₃ : ℕ) :
    (gridMatrix t t S b₁ b₀ b₂ b₃).charpoly = (gridMatrix t t S b₀ b₁ b₂ b₃).charpoly := by
  have h1 : gridSite S b₁ b₀ b₂ b₃ = gridSite S b₀ b₁ b₂ b₃ := by
    ext p; rw [mem_gridSite, mem_gridSite]; constructor <;> intro h <;> omega
  have h2 : gridX S b₁ b₀ = gridX S b₀ b₁ := by
    ext p
    unfold gridX pairLinkSq
    rw [add_comm (b₁ : ℝ), show (((b₁ : ℝ) - b₀) / 2) ^ 2 = (((b₀ : ℝ) - b₁) / 2) ^ 2 by ring]
  set e : gridSite S b₁ b₀ b₂ b₃ ≃ gridSite S b₀ b₁ b₂ b₃ := Equiv.subtypeEquivRight fun p => by rw [h1]
  have h : gridMatrix t t S b₁ b₀ b₂ b₃ = (gridMatrix t t S b₀ b₁ b₂ b₃).submatrix e e := by
    ext p q
    simp only [submatrix_apply, gridMatrix, gridEntry, h2]
    rfl
  have h3 := charpoly_reindex e.symm (gridMatrix t t S b₀ b₁ b₂ b₃)
  rw [reindex_apply, Equiv.symm_symm] at h3
  rw [h, h3]

theorem charpoly_perm_aux (t : ℝ) (S : ℕ) (π : Equiv.Perm (Fin 4)) : ∀ a : Fin 4 → ℕ,
    (gridMatrix t t S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))).charpoly =
      (gridMatrix t t S (a 0) (a 1) (a 2) (a 3)).charpoly := by
  have hπ : π ∈ Subgroup.closure ({finRotate 4, Equiv.swap 0 (finRotate 4 0)} :
      Set (Equiv.Perm (Fin 4))) := by
    rw [Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0]
    trivial
  induction hπ using Subgroup.closure_induction with
  | mem σ hσ =>
    intro a
    rcases hσ with rfl | hσ
    · exact charpoly_rotate t S (a 0) (a 1) (a 2) (a 3)
    · rw [Set.mem_singleton_iff] at hσ
      subst hσ
      exact charpoly_swap t S (a 0) (a 1) (a 2) (a 3)
  | one => intro a; rfl
  | mul σ τ _ _ h1 h2 => intro a; exact (h2 (a ∘ σ)).trans (h1 a)
  | inv σ _ h =>
    intro a
    have := h (a ∘ (σ⁻¹ : Equiv.Perm (Fin 4)))
    have e : ∀ i, (a ∘ (σ⁻¹ : Equiv.Perm (Fin 4))) (σ i) = a i := fun i =>
      congrArg a (σ.symm_apply_apply i)
    rw [e, e, e, e] at this
    exact this.symm

/-! ### The commutators of the scalar products -/

lemma pairCasimir_eq_spinDot {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (h : I ≠ K) :
    pairCasimir a I K = (2 : ℂ) • spinDot a I K +
      ((a I : ℂ) / 2 * ((a I : ℂ) / 2 + 1) + (a K : ℂ) / 2 * ((a K : ℂ) / 2 + 1)) • 1 := by
  have e : ∀ k, (spinOn a I k + spinOn a K k) ^ 2 =
      spinOn a I k * spinOn a I k + spinOn a K k * spinOn a K k + (2 : ℂ) • (spinOn a I k * spinOn a K k) := by
    intro k
    rw [sq, add_mul, mul_add, mul_add, ← spinOn_commute a h k k, two_smul]
    abel
  unfold pairCasimir spinDot
  simp only [e, sum_add_distrib, spinOn_casimir, ← smul_sum]
  module

lemma commutator_spinDot {n : ℕ} (a : Fin n → ℕ) {I K L : Fin n} (h1 : I ≠ K) (h2 : K ≠ L)
    (h3 : I ≠ L) : spinDot a I K * spinDot a K L - spinDot a K L * spinDot a I K =
      -Complex.I • tripleProduct a I K L := by
  have h := commutator_pairCasimir a h1 h2 h3
  rw [pairCasimir_eq_spinDot a h1, pairCasimir_eq_spinDot a h2] at h
  have e : ∀ (c d : ℂ) (x y : Matrix (SpinIndex a) (SpinIndex a) ℂ),
      ((2 : ℂ) • x + c • 1) * ((2 : ℂ) • y + d • 1) - ((2 : ℂ) • y + d • 1) * ((2 : ℂ) • x + c • 1) =
        (4 : ℂ) • (x * y - y * x) := by
    intro c d x y
    simp only [add_mul, mul_add, smul_mul_smul_comm, Matrix.mul_one, Matrix.one_mul]
    module
  rw [e] at h
  have h4 : (4 : ℂ) • (spinDot a I K * spinDot a K L - spinDot a K L * spinDot a I K) =
      (4 : ℂ) • (-Complex.I • tripleProduct a I K L) := by rw [h]; module
  exact smul_right_injective _ (by norm_num : (4 : ℂ) ≠ 0) h4

lemma spinDot_comm {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (h : I ≠ K) : spinDot a I K = spinDot a K I :=
  sum_congr rfl fun k _ => spinOn_commute a h k k

/-! ### FROZEN statements -/

/-- **Proposition 4.5**, the two formulas on the invariant space, `T = J₁·(J₂ × J₃) + J₁·(J₄ × J₅)`:
`T = -∑_{2 ≤ a < b < c ≤ 5} J_a·(J_b × J_c)` and
`T = -i [J₂·J₃ - J₄·J₅, J₃·J₄ - J₂·J₅]`. -/
theorem equal_weight_formulas (a : Fin 5 → ℕ) {ψ : EuclideanSpace ℂ (SpinIndex a)}
    (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) ψ =
        toEuclideanLin (-(tripleProduct a 1 2 3 + tripleProduct a 1 2 4 + tripleProduct a 1 3 4 +
          tripleProduct a 2 3 4)) ψ ∧
      toEuclideanLin (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) ψ =
        toEuclideanLin (-Complex.I • ((spinDot a 1 2 - spinDot a 3 4) * (spinDot a 2 3 - spinDot a 1 4) -
          (spinDot a 2 3 - spinDot a 1 4) * (spinDot a 1 2 - spinDot a 3 4))) ψ := by
  have c1 := sum_tripleProduct_ne (show (1 : Fin 5) ≠ 2 by decide) hψ
  have c2 := sum_tripleProduct_ne (show (3 : Fin 5) ≠ 4 by decide) hψ
  rw [Fin.sum_univ_five] at c1 c2
  simp only [Fin.isValue, Fin.reduceEq, or_false, or_true, or_self, ite_true, ite_false, add_zero] at c1 c2
  have s1 : tripleProduct a 0 1 2 = tripleProduct a 1 2 0 := tripleProduct_cycle a (by decide) (by decide)
  have s2 : tripleProduct a 0 3 4 = tripleProduct a 3 4 0 := tripleProduct_cycle a (by decide) (by decide)
  have s3 : tripleProduct a 1 3 4 = tripleProduct a 3 4 1 := tripleProduct_cycle a (by decide) (by decide)
  have s4 : tripleProduct a 2 3 4 = tripleProduct a 3 4 2 := tripleProduct_cycle a (by decide) (by decide)
  have f1 : toEuclideanLin (tripleProduct a 0 1 2 + tripleProduct a 0 3 4) ψ =
      toEuclideanLin (-(tripleProduct a 1 2 3 + tripleProduct a 1 2 4 + tripleProduct a 1 3 4 +
        tripleProduct a 2 3 4)) ψ := by
    rw [s1, s2, s3, s4]
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply]
    rw [← sub_eq_zero]
    refine Eq.trans ?_ (congrArg₂ (· + ·) c1 c2 |>.trans (add_zero 0))
    abel
  refine ⟨f1, f1.trans (congrArg (fun M => toEuclideanLin M ψ) ?_)⟩
  have k1 := commutator_spinDot a (show (1 : Fin 5) ≠ 2 by decide) (show (2 : Fin 5) ≠ 3 by decide) (by decide)
  have k2 := commutator_spinDot a (show (2 : Fin 5) ≠ 1 by decide) (show (1 : Fin 5) ≠ 4 by decide) (by decide)
  have k3 := commutator_spinDot a (show (4 : Fin 5) ≠ 3 by decide) (show (3 : Fin 5) ≠ 2 by decide) (by decide)
  have k4 := commutator_spinDot a (show (3 : Fin 5) ≠ 4 by decide) (show (4 : Fin 5) ≠ 1 by decide) (by decide)
  have t2 : tripleProduct a 2 1 4 = -tripleProduct a 1 2 4 := by
    rw [tripleProduct_cycle a (show (2 : Fin 5) ≠ 1 by decide) (by decide),
      tripleProduct_swap a (show (4 : Fin 5) ≠ 2 by decide)]
  have t3 : tripleProduct a 4 3 2 = -tripleProduct a 2 3 4 := by
    rw [tripleProduct_cycle a (show (4 : Fin 5) ≠ 3 by decide) (by decide),
      tripleProduct_cycle a (show (3 : Fin 5) ≠ 2 by decide) (by decide),
      tripleProduct_swap a (show (4 : Fin 5) ≠ 3 by decide)]
  rw [spinDot_comm a (show (2 : Fin 5) ≠ 1 by decide), t2] at k2
  rw [spinDot_comm a (show (4 : Fin 5) ≠ 3 by decide), spinDot_comm a (show (3 : Fin 5) ≠ 2 by decide), t3] at k3
  rw [spinDot_comm a (show (4 : Fin 5) ≠ 1 by decide), ← s3] at k4
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e : (spinDot a 1 2 - spinDot a 3 4) * (spinDot a 2 3 - spinDot a 1 4) -
      (spinDot a 2 3 - spinDot a 1 4) * (spinDot a 1 2 - spinDot a 3 4) =
      -Complex.I • (tripleProduct a 1 2 3 + tripleProduct a 1 2 4 + tripleProduct a 1 3 4 +
        tripleProduct a 2 3 4) := by
    have : (spinDot a 1 2 - spinDot a 3 4) * (spinDot a 2 3 - spinDot a 1 4) -
        (spinDot a 2 3 - spinDot a 1 4) * (spinDot a 1 2 - spinDot a 3 4) =
        (spinDot a 1 2 * spinDot a 2 3 - spinDot a 2 3 * spinDot a 1 2) -
        (spinDot a 1 2 * spinDot a 1 4 - spinDot a 1 4 * spinDot a 1 2) -
        (spinDot a 3 4 * spinDot a 2 3 - spinDot a 2 3 * spinDot a 3 4) +
        (spinDot a 3 4 * spinDot a 1 4 - spinDot a 1 4 * spinDot a 3 4) := by noncomm_ring
    rw [this, k1, k2, k3, k4]
    module
  rw [e, smul_smul, neg_mul_neg, hI, neg_one_smul]

/-- **Proposition 4.5**, the symmetry: the spectrum with multiplicities of the equal-weight grid does not
change under a permutation of the legs `2, 3, 4, 5`. -/
theorem charpoly_perm (S : ℕ) (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) :
    (gridMatrix 1 1 S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3))).charpoly =
      (gridMatrix 1 1 S (a 0) (a 1) (a 2) (a 3)).charpoly := by
  exact charpoly_perm_aux 1 S σ a

/-- The gap of `8T` does not depend on the order of the legs `2, 3, 4, 5`. -/
theorem gap_perm (S : ℕ) (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) (g : ℝ) :
    GapAtLeast (gridMatrix 2 2 S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3))) g ↔
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) g := by
  exact forall_congr' fun μ => by rw [gridMatrix_perm]

end VolumeGap
