/-
Three spins with a fixed total: the invariant space of the vertex in the recoupling basis of the pairs `(1, 2)`, `(3, 4)`, with the Casimir of the pair `(0, 2)` in this basis.
The proof is that of `VolumeGap.exists_small`, with one more relation.
-/
import ConservedQuantity.Defs
import VolumeGap.SpinLinks
import VolumeGap.SpinRelabel

namespace PairingMeasurements.SectorBasis

open Matrix Finset VolumeGap Racah ConservedQuantity

variable (a : Fin 5 → ℕ)

lemma pairCas_eq {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) : pairCas a I K = dot (spinOn a I + spinOn a K) (spinOn a I + spinOn a K) := rfl

theorem exists_small_M :
    ∃ (E : Matrix (SpinIndex a) (Site a) ℂ) (m : Matrix (Site a) (Site a) ℂ),
      Eᴴ * E = 1 ∧ (∀ k, tot a k * E = 0) ∧
      (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → φ = E *ᵥ (Eᴴ *ᵥ φ)) ∧
      LinkRel (cas (a 1)) (cas (a 2)) (siteK a) (siteL a) (siteG a) m ∧
      pairCas a 1 2 * E = E * siteK a ∧ pairCas a 3 4 * E = E * siteL a ∧
      pairCas a 0 2 * E = E * ((cas (a 0) + cas (a 1)) • 1 - siteK a - siteG a + m) := by
  obtain ⟨e, h1, h2, h3, h4, h5, h6⟩ := exists_site_basis a
  let E : Matrix (SpinIndex a) (Site a) ℂ := of fun x p => e p x
  have hmul : ∀ (B : Matrix (SpinIndex a) (SpinIndex a) ℂ) x p, (B * E) x p = (B *ᵥ e p) x :=
    fun B x p => rfl
  have hiso : Eᴴ * E = 1 := by
    ext p q
    change star (e p) ⬝ᵥ e q = _
    by_cases h : p = q
    · subst h; rw [h2]; simp
    · rw [h3 p q h, one_apply, ite_eq_right h]
  have htot : ∀ k, tot a k * E = 0 := by
    intro k; ext x p; rw [hmul]; exact congrFun (h1 p k) x
  have hcomp : ∀ φ, (∀ k, tot a k *ᵥ φ = 0) → φ = E *ᵥ (Eᴴ *ᵥ φ) := by
    intro φ hφ
    conv_lhs => rw [h4 φ hφ]
    ext x
    rw [Finset.sum_apply]
    refine sum_congr rfl fun p _ => ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_comm]; rfl
  -- a scalar operator acts on the invariant space
  have hpres : ∀ B, (∀ k, tot a k * B = B * tot a k) → B * E = E * (Eᴴ * B * E) := by
    intro B hB
    ext x p
    have := hcomp (B *ᵥ e p) fun k => by
      rw [mulVec_mulVec, hB, ← mulVec_mulVec, show tot a k *ᵥ e p = 0 from h1 p k, mulVec_zero]
    rw [hmul]
    have h7 := congrFun this x
    rw [mulVec_mulVec] at h7
    rw [h7, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc _ B E]
    simp only [mulVec, mul_apply, dotProduct]
    rfl
  let ρ : Matrix (SpinIndex a) (SpinIndex a) ℂ → Matrix (Site a) (Site a) ℂ := fun B => Eᴴ * B * E
  have ρmul : ∀ B C, C * E = E * ρ C → ρ (B * C) = ρ B * ρ C := by
    intro B C hC
    simp only [ρ] at hC ⊢
    rw [Matrix.mul_assoc, Matrix.mul_assoc B, hC]
    simp only [Matrix.mul_assoc]
  have ρadd : ∀ B C, ρ (B + C) = ρ B + ρ C := fun B C => by
    simp only [ρ, Matrix.mul_add, Matrix.add_mul]
  have ρsub : ∀ B C, ρ (B - C) = ρ B - ρ C := fun B C => by
    simp only [ρ, Matrix.mul_sub, Matrix.sub_mul]
  have ρsmul : ∀ (c : ℂ) B, ρ (c • B) = c • ρ B := fun c B => by
    simp only [ρ, Matrix.mul_smul, Matrix.smul_mul]
  have ρneg : ∀ B, ρ (-B) = -ρ B := fun B => by
    simp only [ρ, Matrix.mul_neg, Matrix.neg_mul]
  have ρdiag : ∀ B D, B * E = E * D → ρ B = D := by
    intro B D h
    simp only [ρ]
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hiso, Matrix.one_mul]
  -- the scalars
  have vK : IsVec (tot a) (opK a) := (isVec_tot a 1).add (isVec_tot a 2)
  have vL : IsVec (tot a) (opL a) := (isVec_tot a 3).add (isVec_tot a 4)
  have vU : IsVec (tot a) (opU a) := (isVec_tot a 1).sub (isVec_tot a 2)
  have vV : IsVec (tot a) (opV a) := (isVec_tot a 3).sub (isVec_tot a 4)
  have cc : ∀ {I K : Fin 5}, I ≠ K → Comm (spinOn a I) (spinOn a K) := spinOn_Comm a
  have cL1 : ∀ {I : Fin 5}, I ≠ 3 → I ≠ 4 → Comm (opL a) (spinOn a I) := fun h h' =>
    Comm.add_left' (cc (Ne.symm h)) (cc (Ne.symm h'))
  have cK1 : ∀ {I : Fin 5}, I ≠ 1 → I ≠ 2 → Comm (opK a) (spinOn a I) := fun h h' =>
    Comm.add_left' (cc (Ne.symm h)) (cc (Ne.symm h'))
  have cKL : Comm (opK a) (opL a) := Comm.add_left' (Comm.symm' (cL1 (by decide) (by decide)))
    (Comm.symm' (cL1 (by decide) (by decide)))
  have cUL : Comm (opU a) (opL a) := Comm.sub_left' (Comm.symm' (cL1 (by decide) (by decide)))
    (Comm.symm' (cL1 (by decide) (by decide)))
  have cVK : Comm (opV a) (opK a) := Comm.sub_left' (Comm.symm' (cK1 (by decide) (by decide)))
    (Comm.symm' (cK1 (by decide) (by decide)))
  have cUV : Comm (opU a) (opV a) := Comm.symm' (Comm.sub_left'
    (Comm.symm' (Comm.sub_left' (cc (by decide)) (cc (by decide))))
    (Comm.symm' (Comm.sub_left' (cc (by decide)) (cc (by decide)))))
  have aK : IsAng (opK a) := by
    have : IsVec (opK a) (opK a) :=
      ((spinOn_isAng a 1).isVec.add_left (cc (by decide))).add
        (by rw [add_comm (spinOn a 1)]; exact (spinOn_isAng a 2).isVec.add_left (cc (by decide)))
    exact fun k => (this k).2.1
  have aL : IsAng (opL a) := by
    have : IsVec (opL a) (opL a) :=
      ((spinOn_isAng a 3).isVec.add_left (cc (by decide))).add
        (by rw [add_comm (spinOn a 3)]; exact (spinOn_isAng a 4).isVec.add_left (cc (by decide)))
    exact fun k => (this k).2.1
  have uK : IsVec (opK a) (opU a) :=
      ((spinOn_isAng a 1).isVec.add_left (cc (by decide))).sub
        (by rw [add_comm (spinOn a 1)]; exact (spinOn_isAng a 2).isVec.add_left (cc (by decide)))
  have vL' : IsVec (opL a) (opV a) :=
      ((spinOn_isAng a 3).isVec.add_left (cc (by decide))).sub
        (by rw [add_comm (spinOn a 3)]; exact (spinOn_isAng a 4).isVec.add_left (cc (by decide)))
  have hCas : ∀ I, dot (spinOn a I) (spinOn a I) = cas (a I) • 1 := fun I => spinOn_casimir a I
  -- the diagonal operators
  have dK : dot (opK a) (opK a) * E = E * siteK a := by
    ext x p
    rw [hmul, siteK, mul_diagonal]
    exact (congrFun (h5 p) x).trans (mul_comm _ _)
  have dL : dot (opL a) (opL a) * E = E * siteL a := by
    ext x p
    rw [hmul, siteL, mul_diagonal]
    exact (congrFun (h6 p) x).trans (mul_comm _ _)
  have hs : ∀ k, spinOn a 0 k * E = -((opK a k + opL a k) * E) := by
    intro k
    have := htot k
    rw [tot_eq] at this
    simp only [Pi.add_apply, Matrix.add_mul] at this ⊢
    rw [← sub_eq_zero, ← this]; abel
  have dG : dot (opK a) (opL a) * E = E * siteG a := by
    have e1 : dot (opK a + opL a) (opK a + opL a) * E = cas (a 0) • E := by
      have e2 : ∀ k, (opK a k + opL a k) * (opK a k + opL a k) * E =
          spinOn a 0 k * spinOn a 0 k * E := by
        intro k
        have e3 : (opK a k + opL a k) * E = -(spinOn a 0 k * E) := by rw [hs, neg_neg]
        have e4 : (opK a k + opL a k) * spinOn a 0 k = spinOn a 0 k * (opK a k + opL a k) := by
          rw [add_mul, mul_add, cK1 (by decide) (by decide), cL1 (by decide) (by decide)]
        rw [Matrix.mul_assoc, e3, Matrix.mul_neg, ← Matrix.mul_assoc, e4, Matrix.mul_assoc, e3,
          Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      have e5 : dot (spinOn a 0) (spinOn a 0) * E = cas (a 0) • E := by
        rw [hCas, Matrix.smul_mul, Matrix.one_mul]
      rw [← e5, dot_eq, dot_eq]
      simp only [Matrix.add_mul, Pi.add_apply] at e2 ⊢
      rw [e2, e2, e2]
    rw [dot_add_self cKL, Matrix.add_mul, Matrix.add_mul, dK, dL, Matrix.smul_mul] at e1
    have e2 : dot (opK a) (opL a) * E =
        (1 / 2 : ℂ) • (cas (a 0) • E - E * siteK a - E * siteL a) := by
      rw [← e1]; module
    rw [e2]
    ext x p
    simp only [siteK, siteL, siteG, mul_diagonal, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  -- abbreviations
  obtain ⟨M, hM⟩ : ∃ M, M = dot (opL a) (opU a) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = dot (opK a) (opV a) := ⟨_, rfl⟩
  obtain ⟨Ep, hEp⟩ : ∃ Ep, Ep = dot (opU a) (opV a) := ⟨_, rfl⟩
  obtain ⟨CK, hCK⟩ : ∃ CK, CK = dot (opK a) (opK a) := ⟨_, rfl⟩
  obtain ⟨CL, hCL⟩ : ∃ CL, CL = dot (opL a) (opL a) := ⟨_, rfl⟩
  obtain ⟨G, hG⟩ : ∃ G, G = dot (opK a) (opL a) := ⟨_, rfl⟩
  have hG' : G = dot (opL a) (opK a) := hG.trans (dot_comm cKL)
  rw [← hCK] at dK; rw [← hCL] at dL; rw [← hG] at dG
  have pM : M * E = E * ρ M := hpres M fun k => by rw [hM]; exact dot_comm_of_isVec vL vU k
  have pN : N * E = E * ρ N := hpres N fun k => by rw [hN]; exact dot_comm_of_isVec vK vV k
  have pE : Ep * E = E * ρ Ep := hpres Ep fun k => by rw [hEp]; exact dot_comm_of_isVec vU vV k
  have rK := ρdiag _ _ dK
  have rL := ρdiag _ _ dL
  have rG := ρdiag _ _ dG
  have pK : CK * E = E * ρ CK := by rw [rK, dK]
  have pL : CL * E = E * ρ CL := by rw [rL, dL]
  have pG : G * E = E * ρ G := by rw [rG, dG]
  have pmul : ∀ {B C}, B * E = E * ρ B → C * E = E * ρ C → (B * C) * E = E * ρ (B * C) := by
    intro B C hB hC
    rw [ρmul B C hC, Matrix.mul_assoc, hC, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have psub : ∀ {B C}, B * E = E * ρ B → C * E = E * ρ C → (B - C) * E = E * ρ (B - C) := by
    intro B C hB hC
    rw [ρsub, Matrix.sub_mul, hB, hC, Matrix.mul_sub]
  obtain ⟨M1, M2, M3⟩ := pair_relations (spinOn_isAng a 1) (spinOn_isAng a 2) aL (cc (by decide))
    (cL1 (by decide) (by decide)) (cL1 (by decide) (by decide)) (hCas 1) (hCas 2) hCK hM hG' rfl
  obtain ⟨N1, N2, N3⟩ := pair_relations (spinOn_isAng a 3) (spinOn_isAng a 4) aK (cc (by decide))
    (cK1 (by decide) (by decide)) (cK1 (by decide) (by decide)) (hCas 3) (hCas 4) hCL hN hG rfl
  rw [← hCL] at M3
  rw [← hCK] at N3
  have hK : ∀ I, ∀ k, (spinOn a I k).IsHermitian := fun I k => spinOn_isHermitian a I k
  have ρherm : ∀ {B : Matrix (SpinIndex a) (SpinIndex a) ℂ}, B.IsHermitian → (ρ B).IsHermitian :=
    fun {B} hB => isHermitian_conjTranspose_mul_mul E hB
  -- `L²` commutes with `M`, `K²` with `N`
  have cM : CL * M = M * CL := by
    have h7 : ∀ k, opL a k * CL = CL * opL a k := fun k => by
      rw [hCL]; exact dot_comm_of_isVec aL.isVec aL.isVec k
    have h8 : ∀ k, opU a k * CL = CL * opU a k := fun k => by
      rw [hCL, dot_eq]
      simp only [mul_add, add_mul, ← mul_assoc, cUL k _]
      simp only [mul_assoc, cUL k _]
    rw [hM, dot_eq]
    simp only [mul_add, add_mul, ← mul_assoc, ← h7]
    simp only [mul_assoc, ← h8]
  refine ⟨E, ρ M, hiso, htot, hcomp, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · refine ρherm ?_
    rw [hM]
    exact dot_isHermitian a (Comm.symm' cUL) (fun k => (hK 3 k).add (hK 4 k))
      fun k => (hK 1 k).sub (hK 2 k)
  · rw [← rL, ← ρmul _ _ pM, ← ρmul _ _ pL, cM]
  · have := congrArg ρ M2
    simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pM, ρmul _ _ pK, ρmul _ _ (psub (pmul pK pM) (pmul pM pK)),
      rK, rG] using this
  · have := congrArg ρ M3
    simpa only [ρsub, ρadd, ρsmul, ρneg, ρmul _ _ pM, ρmul _ _ pK, ρmul _ _ pG,
      ρmul _ _ (psub (pmul pK pM) (pmul pM pK)), rK, rG, rL] using this
  · rw [← dK, hCK]; rfl
  · rw [← dL, hCL]; rfl
  · have e1 : dot (spinOn a 0) (spinOn a 2) * E = -(dot (spinOn a 2) (opK a + opL a) * E) := by
      rw [dot_comm (cc (by decide : (0 : Fin 5) ≠ 2)), dot_eq, dot_eq]
      simp only [Matrix.add_mul, Matrix.mul_assoc, hs, Pi.add_apply, Matrix.mul_neg]
      abel
    have e2 : (2 : ℂ) • dot (spinOn a 2) (opK a) = CK + cas (a 2) • 1 - cas (a 1) • 1 := by
      have h1 : dot (spinOn a 1 + spinOn a 2) (spinOn a 1 + spinOn a 2) = CK := hCK.symm
      rw [dot_add_self (cc (by decide)), hCas, hCas] at h1
      have h2 : dot (spinOn a 2) (opK a) = dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 2) (spinOn a 2) := by
        rw [dot_comm (cc (by decide : (1 : Fin 5) ≠ 2))]
        simp only [dot_eq, opK, mul_add]; abel
      rw [h2, hCas, ← h1]; module
    have e3 : (2 : ℂ) • dot (spinOn a 2) (opL a) = G - M := by
      rw [hG', hM, dot_comm (Comm.symm' (cL1 (by decide : (2 : Fin 5) ≠ 3) (by decide)))]
      simp only [dot_eq, opK, opU, mul_add, mul_sub]; module
    have e4 : dot (spinOn a 2) (opK a + opL a) = dot (spinOn a 2) (opK a) + dot (spinOn a 2) (opL a) := by
      simp only [dot_eq, Pi.add_apply, mul_add]; abel
    have e5 : pairCas a 0 2 * E = (cas (a 0) + cas (a 2)) • E - ((2 : ℂ) • dot (spinOn a 2) (opK a) + (2 : ℂ) • dot (spinOn a 2) (opL a)) * E := by
      rw [pairCas_eq, dot_add_self (cc (by decide)), hCas, hCas, Matrix.add_mul, Matrix.smul_mul, e1, e4, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul]
      simp only [Matrix.add_mul, Matrix.smul_mul]; module
    rw [e5, e2, e3]
    simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, dK, pM, dG]
    module

lemma pairCas_comm {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) : pairCas a I K = pairCas a K I := by
  unfold pairCas; exact sum_congr rfl fun k _ => by rw [add_comm (spinOn a I k)]

lemma pairCas_relabel (ρ : Equiv.Perm (Fin 5)) (I K : Fin 5) :
    pairCas (a ∘ ρ) I K = (pairCas a (ρ I) (ρ K)).submatrix (relabelEquiv5 a ρ) (relabelEquiv5 a ρ) := by
  ext p q
  simp only [pairCas, Matrix.sum_apply, submatrix_apply, Matrix.mul_apply, Matrix.add_apply, spinOn_relabel]
  exact sum_congr rfl fun k _ => Equiv.sum_comp (relabelEquiv5 a ρ) fun j => (spinOn a (ρ I) k (relabelEquiv5 a ρ p) j + spinOn a (ρ K) k (relabelEquiv5 a ρ p) j) *
      (spinOn a (ρ I) k j (relabelEquiv5 a ρ q) + spinOn a (ρ K) k j (relabelEquiv5 a ρ q))

/-- The same for any three spins `ρ 0`, `ρ 1`, `ρ 2`. -/
theorem exists_basis (ρ : Equiv.Perm (Fin 5)) :
    ∃ (E : Matrix (SpinIndex a) (Site (a ∘ ρ)) ℂ) (m : Matrix (Site (a ∘ ρ)) (Site (a ∘ ρ)) ℂ),
      Eᴴ * E = 1 ∧ (∀ k, tot a k * E = 0) ∧ (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → φ = E *ᵥ (Eᴴ *ᵥ φ)) ∧
      LinkRel (cas (a (ρ 1))) (cas (a (ρ 2))) (siteK (a ∘ ρ)) (siteL (a ∘ ρ)) (siteG (a ∘ ρ)) m ∧
      pairCas a (ρ 1) (ρ 2) * E = E * siteK (a ∘ ρ) ∧ pairCas a (ρ 3) (ρ 4) * E = E * siteL (a ∘ ρ) ∧
      pairCas a (ρ 0) (ρ 2) * E = E * ((cas (a (ρ 0)) + cas (a (ρ 1))) • 1 - siteK (a ∘ ρ) - siteG (a ∘ ρ) + m) := by
  obtain ⟨E, m, h1, h2, h3, h4, h5, h6, h7⟩ := exists_small_M (a ∘ ρ)
  let τ := relabelEquiv5 a ρ
  have key : ∀ (B : Matrix (SpinIndex a) (SpinIndex a) ℂ) (N : Matrix (Site (a ∘ ρ)) (Site (a ∘ ρ)) ℂ), B.submatrix τ τ * E = E * N →
      B * E.submatrix τ.symm id = E.submatrix τ.symm id * N := fun B N h => by
    ext x p
    have h' := congrFun (congrFun h (τ.symm x)) p
    simp only [Matrix.mul_apply, submatrix_apply, id, Equiv.apply_symm_apply] at h' ⊢
    rw [← h', ← Equiv.sum_comp τ]
    simp
  have iso : (E.submatrix τ.symm id)ᴴ * E.submatrix τ.symm id = 1 := by
    rw [conjTranspose_submatrix, submatrix_mul_equiv, h1]; ext; simp [one_apply]
  refine ⟨E.submatrix τ.symm id, m, iso, fun k => ?_, fun φ hφ => ?_, h4, key _ _ ?_, key _ _ ?_, key _ _ ?_⟩
  · have := key (tot a k) 0 (by rw [← tot_relabel, h2, Matrix.mul_zero])
    rwa [Matrix.mul_zero] at this
  · have h8 := h3 (φ ∘ τ) fun k => by
      rw [tot_relabel, relabel_mulVec, hφ]; rfl
    ext x
    have h9 := congrFun h8 (τ.symm x)
    simp only [Function.comp, Equiv.apply_symm_apply] at h9
    rw [h9]
    simp only [mulVec, dotProduct, submatrix_apply, id, conjTranspose_apply]
    refine sum_congr rfl fun p _ => ?_
    rw [← Equiv.sum_comp τ]; simp
  · rw [← pairCas_relabel, h5]
  · rw [← pairCas_relabel, h6]
  · rw [← pairCas_relabel, h7]; rfl

end PairingMeasurements.SectorBasis
