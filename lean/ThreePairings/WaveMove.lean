/-
"The Three Pairings on One State" (`pairings.tex`): the change of the order of the outer spins by an operator that is known. It carries the invariant space, `T` and the
pair functions that commute with it (`move`). The two generators of all orders are the rotation (`move_rot`) and the exchange of the first two spins (`move_swap`).
-/
import ThreePairings.Levels
import ThreePairings.WordMain
import ConservedQuantity.Order

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity Set Filter Topology ThreePairings.Word

variable {a : Fin 5 → ℕ}

/-- A pair function of the relabelled spins. -/
lemma pairFun_relabel (a : Fin 5 → ℕ) (ρ : Equiv.Perm (Fin 5)) (I K : Fin 5) (f : ℝ → ℂ) :
    pairFun (a ∘ ρ) I K f = (pairFun a (ρ I) (ρ K) f).submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ) := by
  set e := relabelEquiv5 a ρ
  have hc : pairCas (a ∘ ρ) I K = (pairCas a (ρ I) (ρ K)).submatrix e e := by
    simp only [pairCas, Fin.sum_univ_three, submatrix_add, Pi.add_apply, spinOn_relabel, ← submatrix_mul_equiv _ _ _ e]
    rfl
  have hA := pairCas_isHermitian a (ρ I) (ρ K)
  have h1 : (eigV hA).submatrix e e * ((eigV hA).submatrix e e)ᴴ = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, eigV_mul_star, submatrix_one_equiv]
  have hd : ∀ g : SpinIndex a → ℂ, diagonal (fun k => g (e k)) = (diagonal g).submatrix e e := fun g => (submatrix_diagonal_equiv g e).symm
  have h2 : pairCas a (ρ I) (ρ K) * eigV hA = eigV hA * diagonal fun k => (hA.eigenvalues k : ℂ) := by
    rw [← eig_self hA, eig, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigV_mul_star, Matrix.one_mul]
  have h3 : pairCas (a ∘ ρ) I K * (eigV hA).submatrix e e = (eigV hA).submatrix e e * diagonal fun k => ((hA.eigenvalues (e k) : ℝ) : ℂ) := by
    rw [hc, submatrix_mul_equiv, h2, hd fun k => (hA.eigenvalues k : ℂ), submatrix_mul_equiv]
  unfold pairFun
  rw [matFun_eq_of_diagonal (pairCas_isHermitian (a ∘ ρ) I K) h1 h3, hd fun k => f (spinOf (hA.eigenvalues k)), conjTranspose_submatrix, submatrix_mul_equiv,
    submatrix_mul_equiv, matFun_def]

/-- An isometry between the invariant spaces of `a` and `a'` that carries `T` to `T`, and the functions of the pairs `P` to those of the pairs `P'`. -/
def Moves (a a' : Fin 5 → ℕ) (P : Set ((Fin 5 × Fin 5) × (Fin 5 × Fin 5))) : Prop :=
  ∃ W : Sp a →ₗ[ℂ] Sp a', (∀ ψ, ‖W ψ‖ = ‖ψ‖) ∧ (∀ ψ ∈ invariantSpace a, W ψ ∈ invariantSpace a' ∧ toEuclideanLin (opT a') (W ψ) = W (toEuclideanLin (opT a) ψ)) ∧
    ∀ x ∈ P, ∀ (f : ℝ → ℂ) (ψ : Sp a), toEuclideanLin (pairFun a' x.1.1 x.1.2 f) (W ψ) = W (toEuclideanLin (pairFun a x.2.1 x.2.2 f) ψ)

theorem move (σ : Equiv.Perm (Fin 4)) {V : Op a} (h1 : Vᴴ * V = 1) (h3 : IsScalar a V) (h4 : ∀ u, V * transfer a u = transferOf a σ u * V)
    (P : Set ((Fin 5 × Fin 5) × (Fin 5 × Fin 5)))
    (hP : ∀ x ∈ P, ∀ f, pairFun a (extPerm σ x.1.1) (extPerm σ x.1.2) f = pairFun a x.2.1 x.2.2 f ∧ V * pairFun a x.2.1 x.2.2 f = pairFun a x.2.1 x.2.2 f * V) :
    Moves a (a ∘ extPerm σ) P := by
  set τ := relabelEquiv5 a (extPerm σ)
  let W : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (a ∘ extPerm σ)) :=
    { toFun := fun ψ => WithLp.toLp 2 ((V *ᵥ ψ.ofLp) ∘ τ)
      map_add' := fun x y => by ext i; simp [mulVec_add]
      map_smul' := fun c x => by ext i; simp [mulVec_smul] }
  have hW : ∀ ψ, W ψ = WithLp.toLp 2 ((V *ᵥ ψ.ofLp) ∘ τ) := fun _ => rfl
  have key : ∀ {A : Op (a ∘ extPerm σ)} {B B' : Op a}, A = B.submatrix τ τ → V * B' = B * V → ∀ ψ : Sp a, toEuclideanLin A (W ψ) = W (toEuclideanLin B' ψ) := by
    intro A B B' hA hB ψ
    have h7 : A *ᵥ ((V *ᵥ ψ.ofLp) ∘ τ) = (V *ᵥ (B' *ᵥ ψ.ofLp)) ∘ τ := by
      rw [hA, relabel_mulVec, mulVec_mulVec, ← hB, ← mulVec_mulVec]
    exact congrArg (WithLp.toLp 2) h7
  refine ⟨W, fun ψ => ?_, fun ψ hψ => ?_, fun x hx f ψ => ?_⟩
  · have e1 : star (V *ᵥ ψ.ofLp) ⬝ᵥ (V *ᵥ ψ.ofLp) = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]
    have e4 : ∀ x : SpinIndex a → ℂ, ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := fun x => by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have e2 : ‖W ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have e3 : ∑ i, ‖W ψ i‖ ^ 2 = ∑ i, ‖(V *ᵥ ψ.ofLp) i‖ ^ 2 := Equiv.sum_comp τ fun i => ‖(V *ᵥ ψ.ofLp) i‖ ^ 2
      rw [e3]
      have := (e4 _).trans (e1.trans (e4 _).symm)
      exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2
  · have hφ : W ψ ∈ invariantSpace (a ∘ extPerm σ) := by
      rw [mem_invariantSpace] at hψ ⊢
      intro k
      have h5 : toEuclideanLin (tot a k) ψ = 0 := hψ k
      have h6 : toEuclideanLin (tot (a ∘ extPerm σ) k) (W ψ) = 0 := by rw [key (tot_relabel a (extPerm σ) k) (h3 k).symm, h5, map_zero]
      exact h6
    have ht : ∀ u, toEuclideanLin (transfer (a ∘ extPerm σ) u) (W ψ) = W (toEuclideanLin (transfer a u) ψ) := fun u => key (transfer_relabel σ u) (h4 u) ψ
    have hc : casR ((a ∘ extPerm σ) 0) - (casR ((a ∘ extPerm σ) 1) + casR ((a ∘ extPerm σ) 2) + casR ((a ∘ extPerm σ) 3) + casR ((a ∘ extPerm σ) 4)) =
        casR (a 0) - (casR (a 1) + casR (a 2) + casR (a 3) + casR (a 4)) := by
      have e0 : (a ∘ extPerm σ) 0 = a 0 := by rw [Function.comp_apply, extPerm_zero]
      have e1 : ∑ i : Fin 4, casR ((a ∘ extPerm σ) i.succ) = ∑ i : Fin 4, casR (a i.succ) := by
        simp only [Function.comp_apply, extPerm_succ]
        exact Equiv.sum_comp σ fun i => casR (a i.succ)
      simp only [Fin.sum_univ_four] at e1
      rw [e0]
      exact congrArg (fun r => casR (a 0) - r) e1
    have h8 : ∀ u, _ := fun u => (transfer_vec u hφ).symm.trans ((ht u).trans (congrArg W (transfer_vec u hψ)))
    simp only [hc, map_add, map_sub, map_smul] at h8
    have hQ : toEuclideanLin (opQ (a ∘ extPerm σ)) (W ψ) = W (toEuclideanLin (opQ a) ψ) := by simpa using h8 0
    refine ⟨hφ, ?_⟩
    have hq1 := h8 1
    rw [hQ] at hq1
    have hq2 := sub_right_injective (add_right_cancel hq1)
    rwa [one_smul, one_smul] at hq2
  · obtain ⟨p1, p2⟩ := hP x hx f
    exact key ((pairFun_relabel a (extPerm σ) _ _ f).trans (by rw [p1])) p2 ψ

/-- The rotation of the four outer spins: a relabelling. -/
theorem move_rot (a : Fin 5 → ℕ) : Moves a (a ∘ extPerm (finRotate 4)) {((1, 2), (2, 3)), ((4, 1), (1, 2))} := by
  refine move (V := 1) _ (by simp) (fun k => by simp) (fun u => ?_) _ fun x hx f => ?_
  · have := transferOf_rot (a := a) 1 u
    rw [one_mul] at this
    rw [one_mul, mul_one, this]; rfl
  · refine ⟨?_, by simp⟩
    rcases hx with rfl | rfl <;> rfl

/-- The exchange of the first two outer spins by the exchange operator, a function of the spin of the pair. -/
theorem move_swap (a : Fin 5 → ℕ) : Moves a (a ∘ extPerm (Equiv.swap 0 1)) {((1, 2), (1, 2))} := by
  have hne : (1 : Fin 5) ≠ 2 := by decide
  have h0 : ∀ u, exchangeOp a 1 2 0 * transfer a u = transferOf a (Equiv.swap 0 1) u * exchangeOp a 1 2 0 := fun u => by
    have key := exchange_four (a := a) hne (L := 3) (N := 4) (by decide) (by decide) (by decide) (by decide) u
    unfold transfer transferOf
    rw [mul_smul_comm, smul_mul_assoc, key]; rfl
  refine move (V := exchangeOp a 1 2 0) _ (exchangeOp_unitary a hne 0).1 (isScalar_pairFun _ _ _) h0 _ fun x hx f => ?_
  rw [mem_singleton_iff.1 hx]
  refine ⟨?_, ?_⟩
  · exact pairFun_symm _ _ _ _
  · unfold exchangeOp; rw [pairFun_mul, pairFun_mul]; congr 1; funext l; ring

end ThreePairings.Wave
