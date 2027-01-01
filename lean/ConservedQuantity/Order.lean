/-
"The Other Conserved Quantity" (`conserved.tex`), Section 2: the transfer polynomials for different orders of the four outer spins are unitarily equivalent
(`order_transfer`). The unitary operators are products of the exchange operators (10) at `s = 0`; they commute with the total spin.
-/
import ConservedQuantity.Main

namespace ConservedQuantity

open Matrix Finset VolumeGap

variable {a : Fin 5 → ℕ}

/-- The transfer polynomial with the four outer spins in the order `σ`. -/
noncomputable def transferOf (a : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 4)) (u : ℂ) : Op a :=
  (1 / 2 : ℂ) • Matrix.trace (lax a (σ 0).succ u * lax a (σ 1).succ u * lax a (σ 2).succ u * lax a (σ 3).succ u)

/-- Two families of operators are conjugate by a unitary operator that commutes with the total spin. -/
def Conj (a : Fin 5 → ℕ) (X Y : ℂ → Op a) : Prop := ∃ V : Op a, Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧ IsScalar a V ∧ ∀ u, V * X u = Y u * V

theorem Conj.refl (X : ℂ → Op a) : Conj a X X := ⟨1, by simp, by simp, fun k => by simp, fun u => by simp⟩

theorem Conj.symm {X Y : ℂ → Op a} (h : Conj a X Y) : Conj a Y X := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  have com : ∀ {A B : Op a}, V * A = B * V → Vᴴ * B = A * Vᴴ := fun {A B} h => by
    calc Vᴴ * B = Vᴴ * (B * V) * Vᴴ := by rw [mul_assoc, mul_assoc, h2, mul_one]
      _ = A * Vᴴ := by rw [← h, ← mul_assoc, h1, one_mul]
  exact ⟨Vᴴ, by rw [conjTranspose_conjTranspose, h2], by rw [conjTranspose_conjTranspose, h1], fun k => (com (h3 k).symm).symm, fun u => com (h4 u)⟩

theorem Conj.trans {X Y Z : ℂ → Op a} (h : Conj a X Y) (h' : Conj a Y Z) : Conj a X Z := by
  obtain ⟨V, h1, h2, h3, h4⟩ := h
  obtain ⟨V', h1', h2', h3', h4'⟩ := h'
  refine ⟨V' * V, ?_, ?_, fun k => ?_, fun u => ?_⟩
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc V'ᴴ, h1', one_mul, h1]
  · rw [conjTranspose_mul, mul_assoc, ← mul_assoc V, h2, one_mul, h2']
  · rw [← mul_assoc, h3', mul_assoc, h3, mul_assoc]
  · rw [mul_assoc, h4, ← mul_assoc, h4', mul_assoc]

/-- Factors of different sites commute, entry by entry. -/
theorem lax_comm {I K : Fin 5} (h : I ≠ K) (u v : ℂ) (p q p' q' : Fin 2) : Commute (lax a I u p q) (lax a K v p' q') := by
  unfold lax
  have h1 : ∀ k k', Commute (spinOn a I k) (spinOn a K k') := fun k k' => spinOn_commute a h k k'
  have h2 : ∀ (c : ℂ) (B : Op a), Commute (if p = q then c • (1 : Op a) else 0) B := fun c B => by
    split_ifs
    · exact (Commute.one_left B).smul_left c
    · exact Commute.zero_left B
  have h3 : ∀ (c : ℂ) (B : Op a), Commute B (if p' = q' then c • (1 : Op a) else 0) := fun c B => by
    split_ifs
    · exact (Commute.one_right B).smul_right c
    · exact Commute.zero_right B
  refine Commute.add_left (h2 _ _) (Commute.add_right (h3 _ _) ?_)
  refine (Commute.sum_left _ _ _ fun k _ => Commute.sum_right _ _ _ fun k' _ => ?_).smul_left _ |>.smul_right _
  exact ((h1 k k').smul_left _).smul_right _

section

variable {A : Type*} [Ring A]

/-- The trace of a product, if the entries commute. -/
theorem trace_swap {X Y : Matrix (Fin 2) (Fin 2) A} (h : ∀ p q p' q', Commute (X p q) (Y p' q')) : Matrix.trace (X * Y) = Matrix.trace (Y * X) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => (h _ _ _ _).eq

theorem entry_comm {X Y Z : Matrix (Fin 2) (Fin 2) A} (h : ∀ p q p' q', Commute (X p q) (Z p' q')) (h' : ∀ p q p' q', Commute (Y p q) (Z p' q')) (p q p' q' : Fin 2) :
    Commute ((X * Y) p q) (Z p' q') := by
  rw [Matrix.mul_apply]
  exact Commute.sum_left _ _ _ fun j _ => (h _ _ _ _).mul_left (h' _ _ _ _)

/-- A cyclic change of four factors. -/
theorem trace_cycle {X Y Z W : Matrix (Fin 2) (Fin 2) A} (h1 : ∀ p q p' q', Commute (Y p q) (X p' q')) (h2 : ∀ p q p' q', Commute (Z p q) (X p' q'))
    (h3 : ∀ p q p' q', Commute (W p q) (X p' q')) : Matrix.trace (Y * Z * W * X) = Matrix.trace (X * Y * Z * W) := by
  rw [trace_swap (entry_comm (entry_comm h1 h2) h3), ← Matrix.mul_assoc, ← Matrix.mul_assoc]

/-- An exchange of the first two factors by an operator that commutes with the last two. -/
theorem trace_exchange {V V' : A} {X Y Z W X' Y' : Matrix (Fin 2) (Fin 2) A} (hV : V' * V = 1) (h : ∀ p q, V * (X * Y) p q * V' = (Y' * X') p q)
    (h1 : ∀ p q, Commute V (Z p q)) (h2 : ∀ p q, Commute V (W p q)) : V * Matrix.trace (X * Y * Z * W) = Matrix.trace (Y' * X' * Z * W) * V := by
  have e : ∀ p q, V * (X * Y) p q = (Y' * X') p q * V := fun p q => by rw [← h, mul_assoc, hV, mul_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_assoc _ Z W]
  rw [mul_sum, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, mul_sum, sum_mul]
  refine sum_congr rfl fun j _ => ?_
  have hc : Commute V ((Z * W) j i) := by rw [Matrix.mul_apply]; exact Commute.sum_right _ _ _ fun k _ => (h1 _ _).mul_right (h2 _ _)
  rw [← mul_assoc, e, mul_assoc, hc.eq, mul_assoc]

end

/-- A cyclic change of the order does not change the polynomial. -/
theorem transferOf_rot (σ : Equiv.Perm (Fin 4)) (u : ℂ) : transferOf a (σ * finRotate 4) u = transferOf a σ u := by
  have ne : ∀ i, i ≠ 0 → (σ i).succ ≠ (σ 0).succ := fun i hi h => hi (σ.injective (Fin.succ_injective _ h))
  have e0 : (σ * finRotate 4 : Equiv.Perm (Fin 4)) 0 = σ 1 := by rw [Equiv.Perm.mul_apply]; rfl
  have e1 : (σ * finRotate 4 : Equiv.Perm (Fin 4)) 1 = σ 2 := by rw [Equiv.Perm.mul_apply]; rfl
  have e2 : (σ * finRotate 4 : Equiv.Perm (Fin 4)) 2 = σ 3 := by rw [Equiv.Perm.mul_apply]; rfl
  have e3 : (σ * finRotate 4 : Equiv.Perm (Fin 4)) 3 = σ 0 := by rw [Equiv.Perm.mul_apply]; rfl
  unfold transferOf
  rw [e0, e1, e2, e3]
  have c1 := lax_comm (a := a) (ne 1 (by decide)) u u
  have c2 := lax_comm (a := a) (ne 2 (by decide)) u u
  have c3 := lax_comm (a := a) (ne 3 (by decide)) u u
  rw [trace_cycle c1 c2 c3]

/-- The exchange operator of two spins commutes with the factor of a third one. -/
theorem exchange_comm_lax {I K L : Fin 5} (h1 : I ≠ L) (h2 : K ≠ L) (s : ℝ) (u : ℂ) (p q : Fin 2) : Commute (exchangeOp a I K s) (lax a L u p q) := by
  have h3 : ∀ k, Commute (spinOn a I k + spinOn a K k) (lax a L u p q) := fun k => by
    have h4 : ∀ k', Commute (spinOn a I k + spinOn a K k) (spinOn a L k') := fun k' =>
      Commute.add_left (show Commute _ _ from spinOn_commute a h1 k k') (show Commute _ _ from spinOn_commute a h2 k k')
    unfold lax
    refine Commute.add_right ?_ ((Commute.sum_right _ _ _ fun k' _ => (h4 k').smul_right _).smul_right _)
    split_ifs
    · exact (Commute.one_right _).smul_right _
    · exact Commute.zero_right _
  have h5 : Commute (pairCas a I K) (lax a L u p q) := by
    unfold pairCas
    exact Commute.sum_left _ _ _ fun k _ => (h3 k).mul_left (h3 k)
  exact pairFun_commute a _ _ h5.eq _

theorem exchange_four {I K L N : Fin 5} (hIK : I ≠ K) (h1 : I ≠ L) (h2 : K ≠ L) (h3 : I ≠ N) (h4 : K ≠ N) (u : ℂ) :
    exchangeOp a I K 0 * Matrix.trace (lax a I u * lax a K u * lax a L u * lax a N u) = Matrix.trace (lax a K u * lax a I u * lax a L u * lax a N u) * exchangeOp a I K 0 := by
  refine trace_exchange (exchangeOp_unitary a hIK 0).1 (fun p q => ?_) (exchange_comm_lax h1 h2 0 u) (exchange_comm_lax h3 h4 0 u)
  have := exchangeOp_lax a hIK 0 u p q
  simpa only [Complex.ofReal_zero, zero_div, add_zero, sub_zero] using this

/-- An exchange of the first two spins is a conjugation. -/
theorem transferOf_swap (σ : Equiv.Perm (Fin 4)) : Conj a (transferOf a σ) (transferOf a (σ * Equiv.swap 0 1)) := by
  have hne : ∀ i j, i ≠ j → (σ i).succ ≠ (σ j).succ := fun i j hij h => hij (σ.injective (Fin.succ_injective _ h))
  have h01 := hne 0 1 (by decide)
  obtain ⟨u1, u2⟩ := exchangeOp_unitary a h01 0
  refine ⟨exchangeOp a (σ 0).succ (σ 1).succ 0, u1, u2, isScalar_pairFun _ _ _, fun u => ?_⟩
  have e0 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 0 = σ 1 := by simp
  have e1 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 1 = σ 0 := by simp
  have e2 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 2 = σ 2 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have e3 : (σ * Equiv.swap 0 1 : Equiv.Perm (Fin 4)) 3 = σ 3 := by simp [Equiv.swap_apply_of_ne_of_ne]
  have key := exchange_four (a := a) h01 (hne 0 2 (by decide)) (hne 1 2 (by decide)) (hne 0 3 (by decide)) (hne 1 3 (by decide)) u
  unfold transferOf
  rw [e0, e1, e2, e3, mul_smul_comm, smul_mul_assoc, key]

/-- **All orders are conjugate.** -/
theorem order_transfer (σ : Equiv.Perm (Fin 4)) : ∀ τ, Conj a (transferOf a (τ * σ)) (transferOf a τ) := by
  have hσ : σ ∈ Subgroup.closure ({finRotate 4, Equiv.swap 0 (finRotate 4 0)} : Set (Equiv.Perm (Fin 4))) := by
    rw [Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0]; trivial
  induction hσ using Subgroup.closure_induction with
  | mem x hx =>
    intro τ
    rcases hx with rfl | hx
    · rw [show transferOf a (τ * finRotate 4) = transferOf a τ from funext fun u => transferOf_rot τ u]; exact Conj.refl _
    · rw [Set.mem_singleton_iff.1 hx]; exact (transferOf_swap τ).symm
  | one => intro τ; rw [mul_one]; exact Conj.refl _
  | mul x y _ _ hx hy => intro τ; rw [← mul_assoc]; exact (hy (τ * x)).trans (hx τ)
  | inv x _ hx => intro τ; have := hx (τ * x⁻¹); rw [inv_mul_cancel_right] at this; exact this.symm

/-- The permutation of the five edges that fixes the first one. -/
def extPerm (σ : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 5) := Equiv.Perm.decomposeFin.symm (0, σ)

theorem extPerm_zero (σ : Equiv.Perm (Fin 4)) : extPerm σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 σ

theorem extPerm_succ (σ : Equiv.Perm (Fin 4)) (i : Fin 4) : extPerm σ i.succ = (σ i).succ := by
  rw [extPerm, Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self]; rfl

theorem lax_relabel (ρ : Equiv.Perm (Fin 5)) (I : Fin 5) (u : ℂ) (p q : Fin 2) :
    lax (a ∘ ρ) I u p q = Matrix.reindexAlgEquiv ℂ ℂ (relabelEquiv5 a ρ).symm (lax a (ρ I) u p q) := by
  have h : ∀ k, spinOn (a ∘ ρ) I k = Matrix.reindexAlgEquiv ℂ ℂ (relabelEquiv5 a ρ).symm (spinOn a (ρ I) k) := fun k => by
    rw [spinOn_relabel]; rfl
  unfold lax
  rw [map_add, map_smul, map_sum]
  congr 1
  · split_ifs
    · rw [map_smul, map_one]
    · rw [map_zero]
  · congr 1
    exact sum_congr rfl fun k _ => by rw [map_smul, h]

theorem transfer_relabel (σ : Equiv.Perm (Fin 4)) (u : ℂ) :
    transfer (a ∘ extPerm σ) u = (transferOf a σ u).submatrix (relabelEquiv5 a (extPerm σ)) (relabelEquiv5 a (extPerm σ)) := by
  have e1 : extPerm σ 1 = (σ 0).succ := extPerm_succ σ 0
  have e2 : extPerm σ 2 = (σ 1).succ := extPerm_succ σ 1
  have e3 : extPerm σ 3 = (σ 2).succ := extPerm_succ σ 2
  have e4 : extPerm σ 4 = (σ 3).succ := extPerm_succ σ 3
  change _ = Matrix.reindexAlgEquiv ℂ ℂ (relabelEquiv5 a (extPerm σ)).symm (transferOf a σ u)
  unfold transfer transferOf
  rw [map_smul]
  congr 1
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, map_sum, map_mul, lax_relabel, e1, e2, e3, e4]

/-- The invariant spaces for two orders are identified by an isometry that carries `T` to `T` and `Q` to `Q`. -/
theorem order_map (σ : Equiv.Perm (Fin 4)) : ∃ W : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (a ∘ extPerm σ)), (∀ ψ, ‖W ψ‖ = ‖ψ‖) ∧
    ∀ ψ ∈ invariantSpace a, W ψ ∈ invariantSpace (a ∘ extPerm σ) ∧ toEuclideanLin (opT (a ∘ extPerm σ)) (W ψ) = W (toEuclideanLin (opT a) ψ) ∧
      toEuclideanLin (opQ (a ∘ extPerm σ)) (W ψ) = W (toEuclideanLin (opQ a) ψ) := by
  obtain ⟨V, h1, h2, h3, h4⟩ := (order_transfer (a := a) σ 1).symm
  have h1' : transferOf a 1 = transfer a := rfl
  rw [h1', one_mul] at h4
  set τ := relabelEquiv5 a (extPerm σ)
  let W : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (a ∘ extPerm σ)) :=
    { toFun := fun ψ => WithLp.toLp 2 ((V *ᵥ ψ.ofLp) ∘ τ)
      map_add' := fun x y => by ext i; simp [mulVec_add]
      map_smul' := fun c x => by ext i; simp [mulVec_smul] }
  have hW : ∀ ψ, W ψ = WithLp.toLp 2 ((V *ᵥ ψ.ofLp) ∘ τ) := fun _ => rfl
  refine ⟨W, fun ψ => ?_, fun ψ hψ => ?_⟩
  · have e1 : star (V *ᵥ ψ.ofLp) ⬝ᵥ (V *ᵥ ψ.ofLp) = star ψ.ofLp ⬝ᵥ ψ.ofLp := by
      rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]
    have e4 : ∀ x : SpinIndex a → ℂ, ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) = star x ⬝ᵥ x := fun x => by
      rw [Complex.ofReal_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have e2 : ‖W ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have e3 : ∑ i, ‖W ψ i‖ ^ 2 = ∑ i, ‖(V *ᵥ ψ.ofLp) i‖ ^ 2 := Equiv.sum_comp τ fun i => ‖(V *ᵥ ψ.ofLp) i‖ ^ 2
      rw [e3]
      have := (e4 _).trans (e1.trans (e4 _).symm)
      exact_mod_cast this
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 e2
  have hφ : W ψ ∈ invariantSpace (a ∘ extPerm σ) := by
    rw [mem_invariantSpace] at hψ ⊢
    intro k
    have h5 : tot a k *ᵥ ψ.ofLp = 0 := congrArg WithLp.ofLp (hψ k)
    have h6 : tot (a ∘ extPerm σ) k *ᵥ ((V *ᵥ ψ.ofLp) ∘ τ) = 0 := by
      rw [tot_relabel, relabel_mulVec, mulVec_mulVec, h3 k, ← mulVec_mulVec, h5, mulVec_zero]; rfl
    exact congrArg (WithLp.toLp 2) h6
  have ht : ∀ u, toEuclideanLin (transfer (a ∘ extPerm σ) u) (W ψ) = W (toEuclideanLin (transfer a u) ψ) := fun u => by
    have h7 : transfer (a ∘ extPerm σ) u *ᵥ ((V *ᵥ ψ.ofLp) ∘ τ) = (V *ᵥ (transfer a u *ᵥ ψ.ofLp)) ∘ τ := by
      rw [transfer_relabel, relabel_mulVec, mulVec_mulVec, ← h4 u, ← mulVec_mulVec]
    exact congrArg (WithLp.toLp 2) h7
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
  refine ⟨hφ, ?_, hQ⟩
  have hq1 := h8 1
  rw [hQ] at hq1
  have hq2 := sub_right_injective (add_right_cancel hq1)
  rwa [one_smul, one_smul] at hq2

end ConservedQuantity
