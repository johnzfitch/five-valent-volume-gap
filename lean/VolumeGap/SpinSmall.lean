/-
The relations of the reduced matrices `m`, `n` on the sites of the grid (`exists_small`): the operators
of the vertex restricted to the invariant space, in the recoupling basis. "The Volume Gap at
Five-Valent Vertices", Proposition 4.4.
-/
import VolumeGap.SpinElements

namespace VolumeGap

open Matrix Finset Racah

/-- The relations of the matrix `m` of `M = l·(j - k)` with the diagonal matrices `κ` of `(j + k)²`,
`lam` of `l²` and `g` of `(j + k)·l`. -/
structure LinkRel {σ : Type*} [Fintype σ] [DecidableEq σ] (cj ck : ℂ) (κ lam g m : Matrix σ σ ℂ) :
    Prop where
  herm : m.IsHermitian
  comm : lam * m = m * lam
  double : κ * (κ * m - m * κ) - (κ * m - m * κ) * κ =
    (2 : ℂ) • (κ * m + m * κ) - (4 * (cj - ck)) • g
  link : m * (κ * m - m * κ) - (κ * m - m * κ) * m =
    -((2 : ℂ) • (m * m)) - (2 * (cj - ck)) • m + (2 : ℂ) • (g * g) - (2 : ℂ) • (g * κ)
      + (4 * (cj + ck)) • g - (4 : ℂ) • (lam * κ) + (4 * (cj + ck)) • lam

/-- The relation of the unit square. -/
def SquareRel {σ : Type*} [Fintype σ] [DecidableEq σ] (κ lam g m n ε : Matrix σ σ ℂ) : Prop :=
  (4 : ℂ) • (m * n) = (4 : ℂ) • (g * ε) + (2 : ℂ) • (κ * ε - ε * κ) +
    (κ * (lam * ε - ε * lam) - (lam * ε - ε * lam) * κ)

variable (a : Fin 5 → ℕ)

/-- The sites of the grid of the vertex. -/
abbrev Site : Type := gridSite (a 0) (a 1) (a 2) (a 3) (a 4)

/-- `K²` on the sites. -/
noncomputable def siteK : Matrix (Site a) (Site a) ℂ := diagonal fun p => casZ p.1.1
/-- `L²` on the sites. -/
noncomputable def siteL : Matrix (Site a) (Site a) ℂ := diagonal fun p => casZ p.1.2
/-- `K·L` on the sites. -/
noncomputable def siteG : Matrix (Site a) (Site a) ℂ :=
  diagonal fun p => (cas (a 0) - casZ p.1.1 - casZ p.1.2) / 2

lemma dot_isHermitian {x y : Fin 3 → Matrix (SpinIndex a) (SpinIndex a) ℂ} (h : Comm x y)
    (hx : ∀ k, (x k).IsHermitian) (hy : ∀ k, (y k).IsHermitian) : (dot x y).IsHermitian := by
  change (dot x y)ᴴ = _
  rw [dot_eq, conjTranspose_add, conjTranspose_add, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_mul]
  simp only [(hx _).eq, (hy _).eq, h _ _]

/-- **The vertex in the recoupling basis.** -/
theorem exists_small :
    ∃ (E : Matrix (SpinIndex a) (Site a) ℂ) (m n ε : Matrix (Site a) (Site a) ℂ),
      Eᴴ * E = 1 ∧ (∀ k, tot a k * E = 0) ∧
      (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → φ = E *ᵥ (Eᴴ *ᵥ φ)) ∧
      (∀ α β : ℝ, (Complex.I • normalForm α β a) * E =
        E * (Complex.I • ((α : ℂ) • (siteK a * m - m * siteK a) +
          (β : ℂ) • (siteL a * n - n * siteL a)))) ∧
      LinkRel (cas (a 1)) (cas (a 2)) (siteK a) (siteL a) (siteG a) m ∧
      LinkRel (cas (a 3)) (cas (a 4)) (siteL a) (siteK a) (siteG a) n ∧
      SquareRel (siteK a) (siteL a) (siteG a) m n ε ∧
      SquareRel (siteL a) (siteK a) (siteG a) n m ε := by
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
  have Q1 := mul_plaquette aK aL uK vL' cKL (Comm.symm' cVK) cUL cUV
  have Q2 := mul_plaquette aL aK vL' uK (Comm.symm' cKL) (Comm.symm' cUL) cVK (Comm.symm' cUV)
  rw [← hM, ← hN, ← hG, ← hEp, ← hCK, ← hCL] at Q1
  rw [← hM, ← hN, ← hG', ← dot_comm cUV, ← hEp, ← hCK, ← hCL] at Q2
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
  have cN : CK * N = N * CK := by
    have h7 : ∀ k, opK a k * CK = CK * opK a k := fun k => by
      rw [hCK]; exact dot_comm_of_isVec aK.isVec aK.isVec k
    have h8 : ∀ k, opV a k * CK = CK * opV a k := fun k => by
      rw [hCK, dot_eq]
      simp only [mul_add, add_mul, ← mul_assoc, cVK k _]
      simp only [mul_assoc, cVK k _]
    rw [hN, dot_eq]
    simp only [mul_add, add_mul, ← mul_assoc, ← h7]
    simp only [mul_assoc, ← h8]
  refine ⟨E, ρ M, ρ N, ρ Ep, hiso, htot, hcomp, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro α β
    have t1 := triple_on_inv a (spinOn_isAng a 1) (spinOn_isAng a 2) (cc (by decide))
      (cc (by decide)) (cc (by decide)) (cL1 (by decide) (by decide)) (cL1 (by decide) (by decide))
      (s := spinOn a 0) hs
    have t2 := triple_on_inv a (spinOn_isAng a 3) (spinOn_isAng a 4) (cc (by decide))
      (cc (by decide)) (cc (by decide)) (cK1 (by decide) (by decide)) (cK1 (by decide) (by decide))
      (s := spinOn a 0) (E := E) (fun i => by
        rw [hs]; congr 2; simp only [opL]; abel)
    have hI : (4 : ℂ) = -(Complex.I * (4 * Complex.I)) := by
      linear_combination (4 : ℂ) * Complex.I_mul_I
    have s1 : (4 : ℂ) • (dot (spinOn a 0) (cross (spinOn a 1) (spinOn a 2)) * E) =
        Complex.I • (E * (siteK a * ρ M - ρ M * siteK a)) := by
      rw [← rK, ← ρmul _ _ pM, ← ρmul _ _ pK, ← ρsub, ← psub (pmul pK pM) (pmul pM pK), M1, t1,
        Matrix.smul_mul, smul_smul, smul_neg, ← neg_smul]
      congr 1
      linear_combination -hI
    have s2 : (4 : ℂ) • (dot (spinOn a 0) (cross (spinOn a 3) (spinOn a 4)) * E) =
        Complex.I • (E * (siteL a * ρ N - ρ N * siteL a)) := by
      rw [← rL, ← ρmul _ _ pN, ← ρmul _ _ pL, ← ρsub, ← psub (pmul pL pN) (pmul pN pL), N1, t2,
        Matrix.smul_mul, smul_smul, smul_neg, ← neg_smul]
      congr 1
      linear_combination -hI
    rw [normalForm_eq, Matrix.smul_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, smul_add,
      smul_comm (4 : ℂ), smul_comm (4 : ℂ), s1, s2]
    simp only [Matrix.mul_smul, Matrix.mul_add, smul_add]
    rw [smul_comm (α : ℂ), smul_comm (β : ℂ)]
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
  · refine ρherm ?_
    rw [hN]
    exact dot_isHermitian a (Comm.symm' cVK) (fun k => (hK 1 k).add (hK 2 k))
      fun k => (hK 3 k).sub (hK 4 k)
  · rw [← rK, ← ρmul _ _ pN, ← ρmul _ _ pK, cN]
  · have := congrArg ρ N2
    simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pN, ρmul _ _ pL, ρmul _ _ (psub (pmul pL pN) (pmul pN pL)),
      rL, rG] using this
  · have := congrArg ρ N3
    simpa only [ρsub, ρadd, ρsmul, ρneg, ρmul _ _ pN, ρmul _ _ pL, ρmul _ _ pG,
      ρmul _ _ (psub (pmul pL pN) (pmul pN pL)), rK, rG, rL] using this
  · have := congrArg ρ Q1
    unfold SquareRel
    simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pN, ρmul _ _ pL, ρmul _ _ pK, ρmul _ _ pE,
      ρmul _ _ (psub (pmul pL pE) (pmul pE pL)), rK, rG, rL] using this
  · have := congrArg ρ Q2
    unfold SquareRel
    simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pM, ρmul _ _ pL, ρmul _ _ pK, ρmul _ _ pE,
      ρmul _ _ (psub (pmul pK pE) (pmul pE pK)), rK, rG, rL] using this

end VolumeGap
