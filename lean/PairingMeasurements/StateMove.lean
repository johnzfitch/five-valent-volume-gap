/-
"What the Three Pairings Measure" (`digammas.tex`), the proposition on the same projections: the changes of the order of the outer edges that carry one of the operators `D_i` into another one. The
exchange of the edges 1 and 2 carries `D₁` into `D₀` and keeps the basis of the pair `(1, 2)` (`exists_swp_D`), and the exchange of the edges 1 and 3 carries `D₂` into `D₁` and `D₀` into `D₀`
(`exists_rev_D`).
-/
import PairingMeasurements.StateTurnB
import PairingMeasurements.StateTurnC
import PairingMeasurements.JointLevels

namespace PairingMeasurements.StateTurn

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings ThreePairings.Word ThreePairings.Wave Racah PairingMeasurements.State PairingMeasurements.JointP

/-- The exchange of the edges 1 and 2, with the operator `D₁`. -/
theorem exists_swp_D (a : Fin 5 → ℕ) : ∃ U, Carry a (a ∘ extPerm (Equiv.swap 0 1)) 1 2 1 U ∧
    (∀ (L : ℝ) v, toEuclideanLin (opD (a ∘ extPerm (Equiv.swap 0 1)) L 0) (U v) = U (toEuclideanLin (opD a L 1) v)) ∧ ∀ (l c : ℝ) (v w : EuclideanSpace ℂ (SpinIndex a)), 0 ≤ l → w ∈ invariantSpace a →
    pairCas a 1 2 *ᵥ v.ofLp = ((l * (l + 1) : ℝ) : ℂ) • v.ofLp → pairCas a 1 2 *ᵥ w.ofLp = (((l + 1) * (l + 1 + 1) : ℝ) : ℂ) • w.ofLp → pairCas a 0 4 *ᵥ w.ofLp = (c : ℂ) • w.ofLp → star v.ofLp ⬝ᵥ w.ofLp = 0 →
      star (U v).ofLp ⬝ᵥ (pairCas (a ∘ extPerm (Equiv.swap 0 1)) 2 3 *ᵥ (U w).ofLp) = star v.ofLp ⬝ᵥ (pairCas a 2 3 *ᵥ w.ofLp) := by
  have hne : (1 : Fin 5) ≠ 2 := by decide
  have h1 := (exchangeOp_unitary a hne 0).1
  refine ⟨tw a _ (exchangeOp a 1 2 0), ⟨tw_norm h1, fun v w => tw_dot h1 _ _, fun v hv => tw_inv (isScalar_pairFun _ _ _) hv, fun v hv => by rw [swap_opT hv, one_smul], fun f v => ?_, fun f v => ?_⟩, fun L v => ?_, ?_⟩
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
  · have g1 : toEuclideanLin (funX (a ∘ extPerm (Equiv.swap 0 1)) 0 fun x => x) (tw a _ (exchangeOp a 1 2 0) v) = tw a _ (exchangeOp a 1 2 0) (toEuclideanLin (funX a 1 fun x => x) v) := by
      have h3 := pairFun_relabel a (extPerm (Equiv.swap 0 1)) 1 2 fun l => ((Real.log (1 + l) : ℝ) : ℂ)
      rw [show extPerm (Equiv.swap 0 1) 1 = 2 from rfl, show extPerm (Equiv.swap 0 1) 2 = 1 from rfl, pairFun_symm a 2 1] at h3
      exact tw_act h3 (ex_comm a 1 2 0 _) v
    have g2 : toEuclideanLin (funY (a ∘ extPerm (Equiv.swap 0 1)) L 0 fun x => x) (tw a _ (exchangeOp a 1 2 0) v) = tw a _ (exchangeOp a 1 2 0) (toEuclideanLin (funY a L 1 fun x => x) v) :=
      tw_act (pairFun_relabel a (extPerm (Equiv.swap 0 1)) 2 3 fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) (sign_conj hne _) v
    unfold opD; rw [Form.act_add, Form.act_add, map_add, g1, g2]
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

/-- The shift by `L`. -/
lemma log_shift (a : Fin 5 → ℕ) (I K : Fin 5) (L : ℝ) : pairFun a I K (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) = pairFun a I K (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) - (L : ℂ) • 1 := by
  rw [eq_sub_iff_add_eq, ← pairFun_const (a := a) (I := I) (K := K) (L : ℂ), pairFun_add]
  congr 1; funext l; push_cast; ring

lemma opD_zero (a : Fin 5 → ℕ) (L : ℝ) : opD a L 0 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + pairFun a 2 3 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) - (L : ℂ) • 1 := by
  rw [add_sub_assoc, ← log_shift]; rfl

lemma opD_one (a : Fin 5 → ℕ) (L : ℝ) : opD a L 1 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + signOp a 1 2 * pairFun a 1 3 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) * signOp a 1 2 - (L : ℂ) • 1 := by
  have h : opD a L 1 = pairFun a 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) + signOp a 1 2 * pairFun a 1 3 (fun l => ((Real.log (1 + l) - L : ℝ) : ℂ)) * signOp a 1 2 := rfl
  rw [h, log_shift, mul_sub, sub_mul, mul_smul_comm, mul_one, smul_mul_assoc, sign_sq a (by decide), add_sub_assoc]

lemma opD_two (a : Fin 5 → ℕ) (L : ℝ) : opD a L 2 = signOp a 2 3 * pairFun a 1 3 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) * signOp a 2 3 + pairFun a 2 3 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) - (L : ℂ) • 1 := by
  rw [add_sub_assoc, ← log_shift]; rfl

/-- What the exchange of the edges 1 and 3 does. -/
structure Rev (a a' : Fin 5 → ℕ) (U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')) : Prop where
  norm : ∀ v, ‖U v‖ = ‖v‖
  mem : ∀ H, ∀ v ∈ sectorSpace a H, U v ∈ sectorSpace a' H
  zero : ∀ (L : ℝ) v, toEuclideanLin (opD a' L 0) (U v) = U (toEuclideanLin (opD a L 0) v)
  two : ∀ (L : ℝ) v, toEuclideanLin (opD a' L 1) (U v) = U (toEuclideanLin (opD a L 2) v)
  one : ∀ (L : ℝ) v, toEuclideanLin (opD a' L 2) (U v) = U (toEuclideanLin (opD a L 1) v)

/-- The exchange of the edges 1 and 3. -/
theorem exists_rev_D (a : Fin 5 → ℕ) : ∃ U, Rev a (a ∘ extPerm (Equiv.swap 0 2)) U := by
  have h1 : (1 : Op a)ᴴ * 1 = 1 := by rw [conjTranspose_one, one_mul]
  have hs : ∀ B : Op a, (1 : Op a) * B = B * 1 := fun B => by rw [one_mul, mul_one]
  have r1 : extPerm (Equiv.swap 0 2) 1 = 3 := rfl
  have r2 : extPerm (Equiv.swap 0 2) 2 = 2 := rfl
  have r3 : extPerm (Equiv.swap 0 2) 3 = 1 := rfl
  have p12 := fun f => pairFun_relabel a (extPerm (Equiv.swap 0 2)) 1 2 f
  have p23 := fun f => pairFun_relabel a (extPerm (Equiv.swap 0 2)) 2 3 f
  have p13 := fun f => pairFun_relabel a (extPerm (Equiv.swap 0 2)) 1 3 f
  rw [r1, r2] at p12
  rw [r2, r3] at p23
  rw [r1, r3] at p13
  have s12 : signOp (a ∘ extPerm (Equiv.swap 0 2)) 1 2 = (signOp a 2 3).submatrix (relabelEquiv5 a (extPerm (Equiv.swap 0 2))) (relabelEquiv5 a (extPerm (Equiv.swap 0 2))) := by
    unfold signOp
    rw [p12, pairFun_symm a 3 2]
    change (pairFun a 2 3 fun l => ((Real.cos (Real.pi * (l - |(a 3 : ℝ) - a 2| / 2)) : ℝ) : ℂ)).submatrix _ _ = _
    rw [abs_sub_comm (a 3 : ℝ)]
  have s23 : signOp (a ∘ extPerm (Equiv.swap 0 2)) 2 3 = (signOp a 1 2).submatrix (relabelEquiv5 a (extPerm (Equiv.swap 0 2))) (relabelEquiv5 a (extPerm (Equiv.swap 0 2))) := by
    unfold signOp
    rw [p23, pairFun_symm a 2 1]
    change (pairFun a 1 2 fun l => ((Real.cos (Real.pi * (l - |(a 2 : ℝ) - a 1| / 2)) : ℝ) : ℂ)).submatrix _ _ = _
    rw [abs_sub_comm (a 2 : ℝ)]
  have hsec : ∀ (H : ℤ) v, toEuclideanLin (sector (a ∘ extPerm (Equiv.swap 0 2)) H) (tw a (Equiv.swap 0 2) 1 v) = tw a _ 1 (toEuclideanLin (sector a H) v) := fun H v => tw_act (pairFun_relabel a _ 0 4 _) (hs _) v
  refine ⟨tw a _ 1, tw_norm h1, fun H v hv => ?_, fun L v => tw_act ?_ (hs _) v, fun L v => tw_act ?_ (hs _) v, fun L v => tw_act ?_ (hs _) v⟩
  · obtain ⟨k1, k2⟩ := mem_sector.1 hv
    exact mem_sector.2 ⟨tw_inv (fun k => by simp) k1, (hsec H v).trans (congrArg _ k2)⟩
  · rw [opD_zero, opD_zero, p12, p23, pairFun_symm a 3 2, pairFun_symm a 2 1, add_comm (pairFun a 1 2 _)]
    simp only [submatrix_sub, submatrix_add, submatrix_smul, submatrix_one_equiv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  · rw [opD_one, opD_two, p12, p13, s12, pairFun_symm a 3 2, pairFun_symm a 3 1, submatrix_mul_equiv, submatrix_mul_equiv, add_comm (_ * _ * _)]
    simp only [submatrix_sub, submatrix_add, submatrix_smul, submatrix_one_equiv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]
  · rw [opD_one, opD_two, p23, p13, s23, pairFun_symm a 2 1, pairFun_symm a 3 1, submatrix_mul_equiv, submatrix_mul_equiv, add_comm (pairFun a 1 2 _)]
    simp only [submatrix_sub, submatrix_add, submatrix_smul, submatrix_one_equiv, Pi.sub_apply, Pi.add_apply, Pi.smul_apply]

/-- The levels do not change. -/
lemma low_move {a a' : Fin 5 → ℕ} {A : Op a} {A' : Op a'} {H : ℤ} {U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')} {U' : EuclideanSpace ℂ (SpinIndex a') →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a)}
    (h1 : ∀ v, ‖U v‖ = ‖v‖) (h2 : ∀ v ∈ sectorSpace a H, U v ∈ sectorSpace a' H) (h3 : ∀ v, toEuclideanLin A' (U v) = U (toEuclideanLin A v)) (h1' : ∀ v, ‖U' v‖ = ‖v‖) (h2' : ∀ v ∈ sectorSpace a' H, U' v ∈ sectorSpace a H)
    (s : ℕ) : lowest (toEuclideanLin A') (sectorSpace a' H) s = lowest (toEuclideanLin A) (sectorSpace a H) s := by
  have hinj : Function.Injective U := (⟨U, h1⟩ : EuclideanSpace ℂ (SpinIndex a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a')).injective
  have hinj' : Function.Injective U' := (⟨U', h1'⟩ : EuclideanSpace ℂ (SpinIndex a') →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a)).injective
  have hm : (sectorSpace a H).map U = sectorSpace a' H := by
    refine Submodule.eq_of_le_of_finrank_le (Submodule.map_le_iff_le_comap.2 fun v hv => h2 v hv) ?_
    rw [← (Submodule.equivMapOfInjective U hinj (sectorSpace a H)).finrank_eq, (Submodule.equivMapOfInjective U' hinj' (sectorSpace a' H)).finrank_eq]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.2 fun v hv => h2' v hv)
  exact lowest_iso h1 hm (fun v _ => h3 v) s

end PairingMeasurements.StateTurn
