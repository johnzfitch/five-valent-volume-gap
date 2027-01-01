/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: two changes of the order of the outer spins that keep the pair `(0, 4)`. The exchange of the edges 1 and 3 is a
relabelling and changes the sign of `T` (`rev_opT`), the exchange of the edges 1 and 2 needs the exchange operator (`swap_opT`).
-/
import ThreePairings.WaveMove
import PairingMeasurements.StateQuad

namespace PairingMeasurements.StateTurn

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Word Racah

variable {a : Fin 5 → ℕ}

/-- A relabelling after a unitary operator. -/
noncomputable def tw (a : Fin 5 → ℕ) (σ : Equiv.Perm (Fin 4)) (V : Op a) : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (a ∘ extPerm σ)) where
  toFun := fun ψ => WithLp.toLp 2 ((V *ᵥ ψ.ofLp) ∘ relabelEquiv5 a (extPerm σ))
  map_add' := fun x y => by ext i; simp [mulVec_add]
  map_smul' := fun c x => by ext i; simp [mulVec_smul]

variable {σ : Equiv.Perm (Fin 4)} {V : Op a}

lemma tw_ofLp (ψ : EuclideanSpace ℂ (SpinIndex a)) : (tw a σ V ψ).ofLp = (V *ᵥ ψ.ofLp) ∘ relabelEquiv5 a (extPerm σ) := rfl

lemma tw_act {A : Op (a ∘ extPerm σ)} {B B' : Op a} (hA : A = B.submatrix (relabelEquiv5 a (extPerm σ)) (relabelEquiv5 a (extPerm σ))) (hB : V * B' = B * V) (ψ : EuclideanSpace ℂ (SpinIndex a)) :
    toEuclideanLin A (tw a σ V ψ) = tw a σ V (toEuclideanLin B' ψ) := by
  have h7 : A *ᵥ ((V *ᵥ ψ.ofLp) ∘ relabelEquiv5 a (extPerm σ)) = (V *ᵥ (B' *ᵥ ψ.ofLp)) ∘ relabelEquiv5 a (extPerm σ) := by
    rw [hA, relabel_mulVec, mulVec_mulVec, ← hB, ← mulVec_mulVec]
  exact congrArg (WithLp.toLp 2) h7

/-- The scalar products of the images. -/
lemma tw_dot (h1 : Vᴴ * V = 1) (v w : SpinIndex a → ℂ) : star ((V *ᵥ v) ∘ relabelEquiv5 a (extPerm σ)) ⬝ᵥ ((V *ᵥ w) ∘ relabelEquiv5 a (extPerm σ)) = star v ⬝ᵥ w := by
  have e1 : star ((V *ᵥ v) ∘ relabelEquiv5 a (extPerm σ)) ⬝ᵥ ((V *ᵥ w) ∘ relabelEquiv5 a (extPerm σ)) = star (V *ᵥ v) ⬝ᵥ (V *ᵥ w) :=
    Equiv.sum_comp (relabelEquiv5 a (extPerm σ)) fun i => star ((V *ᵥ v) i) * (V *ᵥ w) i
  rw [e1, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h1, vecMul_one]

lemma tw_norm (h1 : Vᴴ * V = 1) (ψ : EuclideanSpace ℂ (SpinIndex a)) : ‖tw a σ V ψ‖ = ‖ψ‖ := by
  have h : (inner ℂ (tw a σ V ψ) (tw a σ V ψ) : ℂ) = inner ℂ ψ ψ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm, dotProduct_comm ψ.ofLp]
    exact tw_dot h1 _ _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h2 : ‖tw a σ V ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

lemma tw_inv (h3 : IsScalar a V) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) : tw a σ V ψ ∈ invariantSpace (a ∘ extPerm σ) := by
  rw [mem_invariantSpace] at hψ ⊢
  intro k
  have h5 : toEuclideanLin (tot a k) ψ = 0 := hψ k
  have h6 : toEuclideanLin (tot (a ∘ extPerm σ) k) (tw a σ V ψ) = 0 := by rw [tw_act (tot_relabel a (extPerm σ) k) (h3 k).symm, h5, map_zero]
  exact h6

/-- The operators that satisfy the exchange relation carry `T` to `T`. -/
theorem tw_opT (h3 : IsScalar a V) (h4 : ∀ u, V * transfer a u = transferOf a σ u * V) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (opT (a ∘ extPerm σ)) (tw a σ V ψ) = tw a σ V (toEuclideanLin (opT a) ψ) := by
  have hφ := tw_inv (σ := σ) h3 hψ
  have ht : ∀ u, toEuclideanLin (transfer (a ∘ extPerm σ) u) (tw a σ V ψ) = tw a σ V (toEuclideanLin (transfer a u) ψ) := fun u => tw_act (transfer_relabel σ u) (h4 u) ψ
  have hc : casR ((a ∘ extPerm σ) 0) - (casR ((a ∘ extPerm σ) 1) + casR ((a ∘ extPerm σ) 2) + casR ((a ∘ extPerm σ) 3) + casR ((a ∘ extPerm σ) 4)) =
      casR (a 0) - (casR (a 1) + casR (a 2) + casR (a 3) + casR (a 4)) := by
    have e0 : (a ∘ extPerm σ) 0 = a 0 := by rw [Function.comp_apply, extPerm_zero]
    have e1 : ∑ i : Fin 4, casR ((a ∘ extPerm σ) i.succ) = ∑ i : Fin 4, casR (a i.succ) := by
      simp only [Function.comp_apply, extPerm_succ]
      exact Equiv.sum_comp σ fun i => casR (a i.succ)
    simp only [Fin.sum_univ_four] at e1
    rw [e0]
    exact congrArg (fun r => casR (a 0) - r) e1
  have h8 : ∀ u, _ := fun u => (transfer_vec u hφ).symm.trans ((ht u).trans (congrArg (tw a σ V) (transfer_vec u hψ)))
  simp only [hc, map_add, map_sub, map_smul] at h8
  have hQ : toEuclideanLin (opQ (a ∘ extPerm σ)) (tw a σ V ψ) = tw a σ V (toEuclideanLin (opQ a) ψ) := by simpa using h8 0
  have hq1 := h8 1
  rw [hQ] at hq1
  have hq2 := sub_right_injective (add_right_cancel hq1)
  rwa [one_smul, one_smul] at hq2

/-- The exchange of the edges 1 and 2. -/
theorem swap_opT {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (opT (a ∘ extPerm (Equiv.swap 0 1))) (tw a (Equiv.swap 0 1) (exchangeOp a 1 2 0) ψ) = tw a (Equiv.swap 0 1) (exchangeOp a 1 2 0) (toEuclideanLin (opT a) ψ) := by
  have h0 : ∀ u, exchangeOp a 1 2 0 * transfer a u = transferOf a (Equiv.swap 0 1) u * exchangeOp a 1 2 0 := fun u => by
    have key := exchange_four (a := a) (by decide : (1 : Fin 5) ≠ 2) (L := 3) (N := 4) (by decide) (by decide) (by decide) (by decide) u
    unfold transfer transferOf
    rw [mul_smul_comm, smul_mul_assoc, key]; rfl
  exact tw_opT (isScalar_pairFun _ _ _) h0 hψ

/-- `J₀ · (N × (J₀ + N)) = 0`. -/
lemma triple_zero {X N : Fin 3 → Op a} (h : ∀ k l, X k * N l = N l * X k) (hX : ∀ k, X k * X (k + 1) - X (k + 1) * X k = Complex.I • X (k + 2)) (hN : ∀ k, N k * N (k + 1) - N (k + 1) * N k = Complex.I • N (k + 2)) :
    ∑ k, X k * (N (k + 1) * (X (k + 2) + N (k + 2)) - N (k + 2) * (X (k + 1) + N (k + 1))) = 0 := by
  have x0 := hX 0; have x1 := hX 1; have x2 := hX 2
  have n0 := hN 0; have n1 := hN 1; have n2 := hN 2
  simp only [Fin.sum_univ_three, Fin.isValue, zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl] at *
  have e : ∀ i j k : Fin 3, X i * (N j * (X k + N k) - N k * (X j + N j)) = N j * (X i * X k) - N k * (X i * X j) + X i * (N j * N k - N k * N j) := fun i j k => by
    rw [mul_sub, mul_add, mul_add, mul_add, mul_add, ← mul_assoc, ← mul_assoc (X i) (N k), h i j, h i k]; noncomm_ring
  rw [e, e, e, n0, n1, n2]
  simp only [mul_smul_comm]
  rw [h 0 0, h 1 1, h 2 2]
  have q0 : N 0 * (X 1 * X 2 - X 2 * X 1) = Complex.I • (N 0 * X 0) := by rw [x1, mul_smul_comm]
  have q1 : N 1 * (X 2 * X 0 - X 0 * X 2) = Complex.I • (N 1 * X 1) := by rw [x2, mul_smul_comm]
  have q2 : N 2 * (X 0 * X 1 - X 1 * X 0) = Complex.I • (N 2 * X 2) := by rw [x0, mul_smul_comm]
  rw [← q0, ← q1, ← q2]
  noncomm_ring

/-- The exchange of the edges 1 and 3 changes the sign of `T`. -/
theorem rev_opT {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (opT (a ∘ extPerm (Equiv.swap 0 2))) (tw a (Equiv.swap 0 2) 1 ψ) = -tw a (Equiv.swap 0 2) 1 (toEuclideanLin (opT a) ψ) := by
  have h1 : opT (a ∘ extPerm (Equiv.swap 0 2)) = (tripleProduct a 0 3 2 + tripleProduct a 0 1 4).submatrix (relabelEquiv5 a (extPerm (Equiv.swap 0 2))) (relabelEquiv5 a (extPerm (Equiv.swap 0 2))) := by
    unfold opT
    rw [tripleProduct_relabel, tripleProduct_relabel, submatrix_add]; rfl
  rw [tw_act (B' := tripleProduct a 0 3 2 + tripleProduct a 0 1 4) h1 (by rw [one_mul, mul_one]), ← map_neg]
  congr 1
  rw [eq_neg_iff_add_eq_zero, ← Form.act_add]
  obtain ⟨N, hN⟩ : ∃ N : Fin 3 → Op a, N = fun k => spinOn a 1 k + spinOn a 3 k := ⟨_, rfl⟩
  have hT : tripleProduct a 0 3 2 + tripleProduct a 0 1 4 + opT a = ∑ k, spinOn a 0 k * (N (k + 1) * tot a (k + 2) - N (k + 2) * tot a (k + 1)) -
      ∑ k, spinOn a 0 k * (N (k + 1) * (spinOn a 0 (k + 2) + N (k + 2)) - N (k + 2) * (spinOn a 0 (k + 1) + N (k + 1))) := by
    unfold opT tripleProduct
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    have ht : ∀ j, tot a j = spinOn a 0 j + spinOn a 1 j + spinOn a 2 j + spinOn a 3 j + spinOn a 4 j := fun j => Fin.sum_univ_five _
    rw [ht, ht, hN]; noncomm_ring
  rw [hT, triple_zero (fun k l => ?_) (spinOn_comm a 0) (fun k => ?_), sub_zero, StateQuad.act_sum]
  · refine sum_eq_zero fun k _ => ?_
    have hz : ∀ j, toEuclideanLin (tot a j) ψ = 0 := mem_invariantSpace.1 hψ
    rw [Form.act_mul, StateQuad.act_sub, Form.act_mul, Form.act_mul, hz, hz, map_zero, map_zero, sub_zero, map_zero]
  · rw [hN]; dsimp only
    rw [mul_add, add_mul, spinOn_commute a (by decide : (0 : Fin 5) ≠ 1), spinOn_commute a (by decide : (0 : Fin 5) ≠ 3)]
  · have c1 := spinOn_comm a 1 k; have c3 := spinOn_comm a 3 k
    have c13 := spinOn_commute a (by decide : (1 : Fin 5) ≠ 3) k (k + 1)
    have c31 := spinOn_commute a (by decide : (1 : Fin 5) ≠ 3) (k + 1) k
    rw [hN]; dsimp only
    rw [smul_add, ← c1, ← c3]
    linear_combination (norm := noncomm_ring) c13 - c31

end PairingMeasurements.StateTurn
