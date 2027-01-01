/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: what the two changes of the order do to the pairs and to the links of a sector (`exists_rev`, `exists_swp`).
-/
import PairingMeasurements.StateTurn
import PairingMeasurements.StateMass

namespace PairingMeasurements.StateTurn

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Word ThreePairings.Wave Racah PairingMeasurements.State

variable {a : Fin 5 → ℕ}

/-- An isometry of the invariant spaces that keeps the functions of the pair `(0, 4)` and turns those of `(1, 2)` into those of `(J, L)`. -/
structure Carry (a a' : Fin 5 → ℕ) (J L : Fin 5) (s : ℂ) (U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')) : Prop where
  norm : ∀ v, ‖U v‖ = ‖v‖
  dot : ∀ v w : EuclideanSpace ℂ (SpinIndex a), star (U v).ofLp ⬝ᵥ (U w).ofLp = star v.ofLp ⬝ᵥ w.ofLp
  inv : ∀ v ∈ invariantSpace a, U v ∈ invariantSpace a'
  tee : ∀ v ∈ invariantSpace a, toEuclideanLin (opT a') (U v) = s • U (toEuclideanLin (opT a) v)
  one : ∀ (f : ℝ → ℂ) v, toEuclideanLin (pairFun a' J L f) (U v) = U (toEuclideanLin (pairFun a 1 2 f) v)
  sec : ∀ (f : ℝ → ℂ) v, toEuclideanLin (pairFun a' 0 4 f) (U v) = U (toEuclideanLin (pairFun a 0 4 f) v)

/-- The exchange of the edges 1 and 3. -/
theorem exists_rev (a : Fin 5 → ℕ) : ∃ U, Carry a (a ∘ extPerm (Equiv.swap 0 2)) 2 3 (-1) U ∧ ∀ v, toEuclideanLin (pairCas (a ∘ extPerm (Equiv.swap 0 2)) 1 2) (U v) = U (toEuclideanLin (pairCas a 2 3) v) := by
  have h1 : (1 : Op a)ᴴ * 1 = 1 := by rw [conjTranspose_one, one_mul]
  have hc : ∀ I K f, pairFun a (extPerm (Equiv.swap 0 2) I) (extPerm (Equiv.swap 0 2) K) f = pairFun a (extPerm (Equiv.swap 0 2) K) (extPerm (Equiv.swap 0 2) I) f := fun _ _ _ => pairFun_symm _ _ _ _
  have hs : ∀ B : Op a, (1 : Op a) * B = B * 1 := fun B => by rw [one_mul, mul_one]
  refine ⟨tw a _ 1, ⟨tw_norm h1, fun v w => tw_dot h1 _ _, fun v hv => tw_inv (fun k => by simp) hv, fun v hv => by rw [rev_opT hv, neg_one_smul], fun f v => ?_, fun f v => ?_⟩, fun v => ?_⟩
  · exact tw_act ((pairFun_relabel a _ 2 3 f).trans (by rw [hc]; rfl)) (hs _) v
  · exact tw_act (pairFun_relabel a _ 0 4 f) (hs _) v
  · rw [← pairFun_cas _ (by decide : (1 : Fin 5) ≠ 2), ← pairFun_cas _ (by decide : (2 : Fin 5) ≠ 3)]
    exact tw_act ((pairFun_relabel a _ 1 2 _).trans (by rw [hc]; rfl)) (hs _) v

/-- The sum of the three pairs of the edges 1, 2, 3 on the invariant space. -/
lemma three_sum {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (pairCas a 1 2) ψ + toEuclideanLin (pairCas a 2 3) ψ + toEuclideanLin (pairCas a 1 3) ψ = (cas (a 1) + cas (a 2) + cas (a 3)) • ψ + toEuclideanLin (pairCas a 0 4) ψ := by
  have hc : ∀ (I K : Fin 5), I ≠ K → toEuclideanLin (pairCas a I K) ψ = (cas (a I) + cas (a K)) • ψ + (2 : ℂ) • toEuclideanLin (dot (spinOn a I) (spinOn a K)) ψ := fun I K h => by
    rw [pairCas_eq a h, Form.act_add, StateQuad.act_smul, StateQuad.act_smul, Form.act_one]
  have dc : ∀ {I K : Fin 5}, I ≠ K → dot (spinOn a I) (spinOn a K) = dot (spinOn a K) (spinOn a I) := fun h => dot_comm (spinComm a h)
  have h0 := StateQuad.dot_last (spinOn a 0) hψ
  have k1 := StateQuad.dot_last (spinOn a 1) hψ
  have k2 := StateQuad.dot_last (spinOn a 2) hψ
  have k3 := StateQuad.dot_last (spinOn a 3) hψ
  have k4 := StateQuad.dot_last (spinOn a 4) hψ
  rw [StateQuad.dot_self] at h0
  rw [StateQuad.dot_self, dc (by decide : (1 : Fin 5) ≠ 0)] at k1
  rw [StateQuad.dot_self, dc (by decide : (2 : Fin 5) ≠ 0), dc (by decide : (2 : Fin 5) ≠ 1)] at k2
  rw [StateQuad.dot_self, dc (by decide : (3 : Fin 5) ≠ 0), dc (by decide : (3 : Fin 5) ≠ 1), dc (by decide : (3 : Fin 5) ≠ 2)] at k3
  rw [StateQuad.dot_self, dc (by decide : (4 : Fin 5) ≠ 0), dc (by decide : (4 : Fin 5) ≠ 1), dc (by decide : (4 : Fin 5) ≠ 2), dc (by decide : (4 : Fin 5) ≠ 3)] at k4
  rw [hc 1 2 (by decide), hc 2 3 (by decide), hc 1 3 (by decide), hc 0 4 (by decide)]
  linear_combination (norm := module) k1 + k2 + k3 - k4 - h0

/-- The phase of the exchange operator changes its sign with the spin. -/
lemma exFun_step (m : ℝ) {l : ℝ} (hl : 0 ≤ l) : star (exFun m 0 l) * exFun m 0 (l + 1) = -1 := by
  have g : ∀ x : ℝ, 0 ≤ x → exFun m 0 x = Complex.exp (Real.pi * Complex.I * ((x - m : ℝ) : ℂ)) := fun x hx => by
    have g1 : Complex.Gamma (1 + x) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
    unfold exFun
    rw [Complex.ofReal_zero, mul_zero, sub_zero, add_zero, div_self g1, mul_one]
  have h1 := exFun_unit m 0 hl
  have h2 : exFun m 0 (l + 1) = -exFun m 0 l := by
    rw [g _ hl, g _ (by linarith), show (Real.pi * Complex.I * ((l + 1 - m : ℝ) : ℂ)) = Real.pi * Complex.I * ((l - m : ℝ) : ℂ) + Real.pi * Complex.I by push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  rw [h2, mul_neg, h1]

/-- The exchange of the edges 1 and 2: the links of the second pair between neighbouring vectors stay the same. -/
theorem exists_swp (a : Fin 5 → ℕ) : ∃ U, Carry a (a ∘ extPerm (Equiv.swap 0 1)) 1 2 1 U ∧ ∀ (l c : ℝ) (v w : EuclideanSpace ℂ (SpinIndex a)), 0 ≤ l → w ∈ invariantSpace a →
    pairCas a 1 2 *ᵥ v.ofLp = ((l * (l + 1) : ℝ) : ℂ) • v.ofLp → pairCas a 1 2 *ᵥ w.ofLp = (((l + 1) * (l + 1 + 1) : ℝ) : ℂ) • w.ofLp → pairCas a 0 4 *ᵥ w.ofLp = (c : ℂ) • w.ofLp → star v.ofLp ⬝ᵥ w.ofLp = 0 →
      star (U v).ofLp ⬝ᵥ (pairCas (a ∘ extPerm (Equiv.swap 0 1)) 2 3 *ᵥ (U w).ofLp) = star v.ofLp ⬝ᵥ (pairCas a 2 3 *ᵥ w.ofLp) := by
  have hne : (1 : Fin 5) ≠ 2 := by decide
  have h1 := (exchangeOp_unitary a hne 0).1
  refine ⟨tw a _ (exchangeOp a 1 2 0), ⟨tw_norm h1, fun v w => tw_dot h1 _ _, fun v hv => tw_inv (isScalar_pairFun _ _ _) hv, fun v hv => by rw [swap_opT hv, one_smul], fun f v => ?_, fun f v => ?_⟩, ?_⟩
  · have h2 : pairFun a (extPerm (Equiv.swap 0 1) 1) (extPerm (Equiv.swap 0 1) 2) f = pairFun a 1 2 f := by
      rw [show extPerm (Equiv.swap 0 1) 1 = 2 from rfl, show extPerm (Equiv.swap 0 1) 2 = 1 from rfl]; exact pairFun_symm _ _ _ _
    have h3 := pairFun_relabel a (extPerm (Equiv.swap 0 1)) 1 2 f
    rw [h2] at h3
    have h4 : exchangeOp a 1 2 0 * pairFun a 1 2 f = pairFun a 1 2 f * exchangeOp a 1 2 0 := by
      unfold exchangeOp; rw [pairFun_mul, pairFun_mul]; congr 1; funext l; ring
    exact tw_act h3 h4 v
  · refine tw_act (pairFun_relabel a _ 0 4 f) ?_ v
    have e : pairCas a 1 2 * pairCas a 0 4 = pairCas a 0 4 * pairCas a 1 2 := by
      rw [pairCas_eq a hne, pairCas_eq a (by decide : (0 : Fin 5) ≠ 4)]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        StateQuad.dot_dot_comm (spinComm a (by decide : (1 : Fin 5) ≠ 0)) (spinComm a (by decide : (1 : Fin 5) ≠ 4)) (spinComm a (by decide : (2 : Fin 5) ≠ 0)) (spinComm a (by decide : (2 : Fin 5) ≠ 4))]
      module
    have e2 := pairFun_commute a 1 2 e
    unfold exchangeOp
    exact (pairFun_commute a 0 4 (e2 _).symm f).symm
  · intro l c v w hl hw hv1 hw1 hw2 hvw
    have g1 : exchangeOp a 1 2 0 *ᵥ v.ofLp = exFun |(a 1 : ℝ) / 2 - (a 2 : ℝ) / 2| 0 l • v.ofLp := by rw [exchangeOp_eq]; exact pairFun_mulVec_of_spin a 1 2 hl hv1 _
    have g2 : exchangeOp a 1 2 0 *ᵥ w.ofLp = exFun |(a 1 : ℝ) / 2 - (a 2 : ℝ) / 2| 0 (l + 1) • w.ofLp := by rw [exchangeOp_eq]; exact pairFun_mulVec_of_spin a 1 2 (by linarith) hw1 _
    have hr : pairCas (a ∘ extPerm (Equiv.swap 0 1)) 2 3 = (pairCas a 1 3).submatrix (relabelEquiv5 a (extPerm (Equiv.swap 0 1))) (relabelEquiv5 a (extPerm (Equiv.swap 0 1))) := by
      rw [← pairFun_cas _ (by decide : (2 : Fin 5) ≠ 3), pairFun_relabel, ← pairFun_cas _ (by decide : (1 : Fin 5) ≠ 3)]; rfl
    rw [tw_ofLp, tw_ofLp, hr, relabel_mulVec]
    have e1 : star ((exchangeOp a 1 2 0 *ᵥ v.ofLp) ∘ relabelEquiv5 a (extPerm (Equiv.swap 0 1))) ⬝ᵥ ((pairCas a 1 3 *ᵥ (exchangeOp a 1 2 0 *ᵥ w.ofLp)) ∘ relabelEquiv5 a (extPerm (Equiv.swap 0 1))) =
        star (exchangeOp a 1 2 0 *ᵥ v.ofLp) ⬝ᵥ (pairCas a 1 3 *ᵥ (exchangeOp a 1 2 0 *ᵥ w.ofLp)) :=
      Equiv.sum_comp (relabelEquiv5 a (extPerm (Equiv.swap 0 1))) fun i => star ((exchangeOp a 1 2 0 *ᵥ v.ofLp) i) * (pairCas a 1 3 *ᵥ (exchangeOp a 1 2 0 *ᵥ w.ofLp)) i
    rw [e1, g1, g2, mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_smul, exFun_step _ hl, neg_one_smul]
    have h3 : pairCas a 1 2 *ᵥ w.ofLp + pairCas a 2 3 *ᵥ w.ofLp + pairCas a 1 3 *ᵥ w.ofLp = (cas (a 1) + cas (a 2) + cas (a 3)) • w.ofLp + pairCas a 0 4 *ᵥ w.ofLp := congrArg WithLp.ofLp (three_sum hw)
    rw [hw1, hw2] at h3
    have h4 := congrArg (fun x => star v.ofLp ⬝ᵥ x) h3
    simp only [dotProduct_add, dotProduct_smul, hvw, smul_zero, zero_add, add_zero] at h4
    exact (eq_neg_of_add_eq_zero_left h4).symm

end PairingMeasurements.StateTurn
