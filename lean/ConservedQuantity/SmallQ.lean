/-
The vertex in the recoupling basis, with the operator `Q`: `VolumeGap.exists_small` with the additional relations
that determine the matrix of `Q` (`exists_small_Q`). The proof is that of `exists_small`, with four more relations.
-/
import ConservedQuantity.Vertex

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

set_option linter.unusedSectionVars false

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {j k l b c e : Fin 3 → A}

/-- The double commutator, without a condition on `l`. -/
lemma double_rel (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) (hlj : Comm l j) (hlk : Comm l k) {cj ck : ℂ}
    (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) {C M G : A} (hC : C = dot (j + k) (j + k))
    (hM : M = dot l (j - k)) (hG : G = dot l (j + k)) :
    C * (C * M - M * C) - (C * M - M * C) * C = (2 : ℂ) • (C * M + M * C) - (4 * (cj - ck)) • G := by
  have e1 := comm_pair hj hk hjk hlj hlk
  have e2 := comm_double hj hk hjk hlj hlk h1 h2
  have hC' : C = (cj + ck) • 1 + (2 : ℂ) • dot j k := by
    rw [hC, dot_add_self hjk, h1, h2]; module
  rw [← hM] at e1 e2
  rw [← hG] at e2
  have hD1 : C * M - M * C = (4 * Complex.I) • dot l (cross j k) := by
    have : C * M - M * C = (2 : ℂ) • (dot j k * M - M * dot j k) := by
      rw [hC']; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
      module
    rw [this, e1]; module
  have : C * (C * M - M * C) - (C * M - M * C) * C = (4 : ℂ) • ((2 * Complex.I) •
      (dot j k * dot l (cross j k) - dot l (cross j k) * dot j k)) := by
    rw [hD1, hC']; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  rw [this, e2, hC']; simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

lemma dot_single (y : Fin 3 → A) (k : Fin 3) : dot (Pi.single k 1) y = y k := by
  rw [dot, Finset.sum_eq_single k]
  · simp
  · intro l _ hl; simp [hl]
  · simp

lemma comm_single (y : Fin 3 → A) (k : Fin 3) : Comm (Pi.single k 1) y := by
  intro p q
  by_cases h : p = k
  · subst h; simp
  · simp [h]

/-- `[(j + k)², j - k] = 4 i j × k`. -/
lemma comm_sub (hj : IsAng j) (hk : IsAng k) (hjk : Comm j k) {cj ck : ℂ}
    (h1 : dot j j = cj • 1) (h2 : dot k k = ck • 1) {C : A} (hC : C = dot (j + k) (j + k)) (i : Fin 3) :
    C * (j - k) i - (j - k) i * C = (4 * Complex.I) • cross j k i := by
  have h := comm_pair hj hk hjk (comm_single j i) (comm_single k i)
  rw [dot_single, dot_single] at h
  rw [hC, dot_add_self hjk, h1, h2, show (4 * Complex.I : ℂ) = 2 * (2 * Complex.I) by ring, mul_smul, ← h]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  module

/-- `16 (a·b)(c·e) - 16 (a × b)·(c × e)` through the scalars of the two pairs. -/
lemma sixteen_Q {a : Fin 3 → A} (ha : IsAng a) (hb : IsAng b) (hc : IsAng c) (he : IsAng e) (hab : Comm a b)
    (hce : Comm c e) {ca cb cc ce : ℂ}
    (h1 : dot a a = ca • 1) (h2 : dot b b = cb • 1) (h3 : dot c c = cc • 1) (h4 : dot e e = ce • 1) {C D P : A}
    (hC : C = dot (a + b) (a + b)) (hD : D = dot (c + e) (c + e)) (hP : P = dot (a - b) (c - e))
    (hCD : C * D = D * C) (hCv : ∀ i, C * (c - e) i = (c - e) i * C) (hDu : ∀ i, D * (a - b) i = (a - b) i * D) :
    (16 : ℂ) • (dot a b * dot c e - dot (cross a b) (cross c e)) =
      (4 : ℂ) • ((C - (ca + cb) • 1) * (D - (cc + ce) • 1)) +
        (C * (D * P - P * D) - (D * P - P * D) * C) := by
  have k1 := comm_sub ha hb hab h1 h2 hC
  have k2 := comm_sub hc he hce h3 h4 hD
  have e1 : C - (ca + cb) • 1 = (2 : ℂ) • dot a b := by rw [hC, dot_add_self hab, h1, h2]; module
  have e2 : D - (cc + ce) • 1 = (2 : ℂ) • dot c e := by rw [hD, dot_add_self hce, h3, h4]; module
  have e3 : (16 : ℂ) • dot (cross a b) (cross c e) = -(C * (D * P - P * D) - (D * P - P * D) * C) := by
    have t : ∀ i, (16 : ℂ) • (cross a b i * cross c e i) =
        -(C * (D * ((a - b) i * (c - e) i) - (a - b) i * (c - e) i * D) -
          (D * ((a - b) i * (c - e) i) - (a - b) i * (c - e) i * D) * C) := by
      intro i
      have h5 : (16 : ℂ) • (cross a b i * cross c e i) =
          -(((4 * Complex.I) • cross a b i) * ((4 * Complex.I) • cross c e i)) := by
        rw [smul_mul_smul_comm, ← neg_smul]; congr 1; linear_combination (16 : ℂ) * Complex.I_mul_I
      rw [h5, ← k1, ← k2]
      have h6 := hCv i
      have h7 := hDu i
      generalize (a - b) i = u at *
      generalize (c - e) i = v at *
      have h8 : D * (u * v) - u * v * D = u * (D * v - v * D) := by
        rw [← mul_assoc, h7, mul_sub]; simp only [mul_assoc]
      have h9 : (D * v - v * D) * C = C * (D * v - v * D) := by
        rw [sub_mul, mul_sub, mul_assoc, ← h6, ← mul_assoc, ← hCD, mul_assoc v, ← hCD, ← mul_assoc v, ← h6]
        simp only [mul_assoc]
      rw [h8, mul_assoc u, h9, sub_mul]
      simp only [mul_assoc]
    rw [hP, dot_eq, dot_eq, smul_add, smul_add, t, t, t]
    simp only [mul_add, add_mul, mul_sub, sub_mul]
    abel
  rw [smul_sub, e3, e1, e2, smul_mul_smul_comm]
  module

end Algebra

variable (a : Fin 5 → ℕ)

lemma dots_commute {I K L M : Fin 5} (h1 : I ≠ L) (h2 : I ≠ M) (h3 : K ≠ L) (h4 : K ≠ M) :
    dot (spinOn a I) (spinOn a K) * dot (spinOn a L) (spinOn a M) =
      dot (spinOn a L) (spinOn a M) * dot (spinOn a I) (spinOn a K) := by
  have h : ∀ k, spinOn a I k * spinOn a K k * dot (spinOn a L) (spinOn a M) =
      dot (spinOn a L) (spinOn a M) * (spinOn a I k * spinOn a K k) := by
    intro k
    have e1 : ∀ J : Fin 5, J ≠ L → J ≠ M → spinOn a J k * dot (spinOn a L) (spinOn a M) =
        dot (spinOn a L) (spinOn a M) * spinOn a J k := by
      intro J h5 h6
      rw [dot_eq]
      simp only [mul_add, add_mul, ← mul_assoc, spinOn_Comm a h5 k _]
      simp only [mul_assoc, spinOn_Comm a h6 k _]
    rw [mul_assoc, e1 K h3 h4, ← mul_assoc, e1 I h1 h2, mul_assoc]
  rw [dot_eq (spinOn a I)]
  simp only [add_mul, mul_add, h]

lemma opQ_isHermitian : (opQ a).IsHermitian := by
  have hd : ∀ {I K : Fin 5}, I ≠ K → (dot (spinOn a I) (spinOn a K))ᴴ = dot (spinOn a I) (spinOn a K) := fun h =>
    dot_isHermitian a (spinOn_Comm a h) (spinOn_isHermitian a _) (spinOn_isHermitian a _)
  have hp : ∀ {I K L M : Fin 5}, I ≠ K → L ≠ M → I ≠ L → I ≠ M → K ≠ L → K ≠ M →
      (dot (spinOn a I) (spinOn a K) * dot (spinOn a L) (spinOn a M))ᴴ =
        dot (spinOn a I) (spinOn a K) * dot (spinOn a L) (spinOn a M) := fun h1 h2 h3 h4 h5 h6 => by
    rw [conjTranspose_mul, hd h1, hd h2, dots_commute a h3 h4 h5 h6]
  change (dot _ _ * dot _ _ - dot _ _ * dot _ _ + dot _ _ * dot _ _)ᴴ = _
  rw [conjTranspose_add, conjTranspose_sub, hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    hp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  rfl

/-- **The vertex in the recoupling basis**, with `Q`. -/
theorem exists_small_Q :
    ∃ (E : Matrix (SpinIndex a) (Site a) ℂ) (m n ε q : Matrix (Site a) (Site a) ℂ),
      Eᴴ * E = 1 ∧ (∀ k, tot a k * E = 0) ∧
      (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → φ = E *ᵥ (Eᴴ *ᵥ φ)) ∧
      (∀ α β : ℝ, (Complex.I • normalForm α β a) * E =
        E * (Complex.I • ((α : ℂ) • (siteK a * m - m * siteK a) +
          (β : ℂ) • (siteL a * n - n * siteL a)))) ∧
      LinkRel (cas (a 1)) (cas (a 2)) (siteK a) (siteL a) (siteG a) m ∧
      LinkRel (cas (a 3)) (cas (a 4)) (siteL a) (siteK a) (siteG a) n ∧
      SquareRel (siteK a) (siteL a) (siteG a) m n ε ∧
      SquareRel (siteL a) (siteK a) (siteG a) n m ε ∧
      pairCas a 1 2 * E = E * siteK a ∧ pairCas a 3 4 * E = E * siteL a ∧ opQ a * E = E * q ∧
      (16 : ℂ) • q = (4 : ℂ) • ((siteK a - (cas (a 1) + cas (a 2)) • 1) * (siteL a - (cas (a 3) + cas (a 4)) • 1)) +
        (siteK a * (siteL a * ε - ε * siteL a) - (siteL a * ε - ε * siteL a) * siteK a) ∧
      siteK a * (siteK a * ε - ε * siteK a) - (siteK a * ε - ε * siteK a) * siteK a =
        (2 : ℂ) • (siteK a * ε + ε * siteK a) - (4 * (cas (a 1) - cas (a 2))) • n ∧
      siteL a * (siteL a * ε - ε * siteL a) - (siteL a * ε - ε * siteL a) * siteL a =
        (2 : ℂ) • (siteL a * ε + ε * siteL a) - (4 * (cas (a 3) - cas (a 4))) • m ∧
      q.IsHermitian ∧
      (a 0 = 0 → ∃ m' : Matrix (Site a) (Site a) ℂ,
        LinkRel (cas (a 1)) (cas (a 2)) (siteK a) (cas (a 3) • 1) ((1 / 2 : ℂ) • ((cas (a 4) - cas (a 3)) • 1 - siteK a)) m' ∧
          ε = (2 : ℂ) • m' + (cas (a 1) - cas (a 2)) • 1) := by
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
  -- the operator `Q`
  have hCu : ∀ k, opU a k * CL = CL * opU a k := fun k => by
    rw [hCL, dot_eq]
    simp only [mul_add, add_mul, ← mul_assoc, cUL k _]
    simp only [mul_assoc, cUL k _]
  have hCv : ∀ k, opV a k * CK = CK * opV a k := fun k => by
    rw [hCK, dot_eq]
    simp only [mul_add, add_mul, ← mul_assoc, cVK k _]
    simp only [mul_assoc, cVK k _]
  have hKk : ∀ k, opL a k * CK = CK * opL a k := fun k => by
    rw [hCK, dot_eq]
    simp only [mul_add, add_mul, ← mul_assoc, Comm.symm' cKL k _]
    simp only [mul_assoc, Comm.symm' cKL k _]
  have hKL : CK * CL = CL * CK := by
    conv_lhs => rw [hCL, dot_eq]
    conv_rhs => rw [hCL, dot_eq]
    simp only [mul_add, add_mul, ← mul_assoc, ← hKk]
    simp only [mul_assoc, ← hKk]
  have hQ16 := sixteen_Q (spinOn_isAng a 1) (spinOn_isAng a 2) (spinOn_isAng a 3) (spinOn_isAng a 4) (cc (by decide))
    (cc (by decide)) (hCas 1) (hCas 2) (hCas 3) (hCas 4) hCK hCL hEp hKL (fun k => (hCv k).symm) (fun k => (hCu k).symm)
  have hQ : opQ a = dot (spinOn a 1) (spinOn a 2) * dot (spinOn a 3) (spinOn a 4) -
      dot (cross (spinOn a 1) (spinOn a 2)) (cross (spinOn a 3) (spinOn a 4)) := by
    rw [cross_dot_cross (cc (by decide)) (cc (by decide)) (cc (by decide)) (cc (by decide)) (cc (by decide)) (cc (by decide))]
    change dot _ _ * dot _ _ - dot _ _ * dot _ _ + dot _ _ * dot _ _ = _
    abel
  rw [← hQ] at hQ16
  have pQ : opQ a * E = E * ρ (opQ a) := hpres _ isScalar_opQ
  have ρone : ρ 1 = 1 := by simp only [ρ, Matrix.mul_one, hiso]
  have pone : ∀ c : ℂ, (c • (1 : Matrix (SpinIndex a) (SpinIndex a) ℂ)) * E = E * ρ (c • 1) := fun c => by
    rw [ρsmul, ρone, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
  have D1 := double_rel (spinOn_isAng a 1) (spinOn_isAng a 2) (l := opV a) (cc (by decide))
    (Comm.sub_left' (cc (by decide)) (cc (by decide))) (Comm.sub_left' (cc (by decide)) (cc (by decide)))
    (hCas 1) (hCas 2) hCK (hEp.trans (dot_comm cUV)) (hN.trans (dot_comm (Comm.symm' cVK)))
  have D2 := double_rel (spinOn_isAng a 3) (spinOn_isAng a 4) (l := opU a) (cc (by decide))
    (Comm.sub_left' (cc (by decide)) (cc (by decide))) (Comm.sub_left' (cc (by decide)) (cc (by decide)))
    (hCas 3) (hCas 4) hCL hEp (hM.trans (dot_comm (Comm.symm' cUL)))
  refine ⟨E, ρ M, ρ N, ρ Ep, ρ (opQ a), hiso, htot, hcomp, ?_, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_,
    (congrArg (· * E) hCK.symm).trans dK, (congrArg (· * E) hCL.symm).trans dL, pQ, ?_, ?_, ?_, ρherm (opQ_isHermitian a), ?_⟩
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
  · have := congrArg ρ hQ16
    simpa only [ρsub, ρadd, ρsmul, ρone, ρmul _ _ pE, ρmul _ _ pL, ρmul _ _ pK, ρmul _ _ (psub pL (pone _)),
      ρmul _ _ (psub (pmul pL pE) (pmul pE pL)), rK, rL] using this
  · have := congrArg ρ D1
    simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pE, ρmul _ _ pK, ρmul _ _ (psub (pmul pK pE) (pmul pE pK)), rK] using this
  · have := congrArg ρ D2
    simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pE, ρmul _ _ pL, ρmul _ _ (psub (pmul pL pE) (pmul pE pL)), rL] using this
  · -- the common spin zero
    intro h0
    have hL : ∀ k, opL a k * E = -(opK a k * E) := by
      intro k
      have h7 := hs k
      have h8 : spinOn a 0 k = 0 := by
        ext x y; simp [spinOn, spinMat_zero_eq h0 k]
      rw [h8, Matrix.zero_mul, Matrix.add_mul] at h7
      exact eq_neg_of_add_eq_zero_right (neg_eq_zero.1 h7.symm)
    obtain ⟨M4, hM4⟩ : ∃ M4, M4 = dot (spinOn a 3) (opU a) := ⟨_, rfl⟩
    obtain ⟨G4, hG4⟩ : ∃ G4, G4 = dot (spinOn a 3) (opK a) := ⟨_, rfl⟩
    have c3K : Comm (opK a) (spinOn a 3) := cK1 (by decide) (by decide)
    have c4K : Comm (opK a) (spinOn a 4) := cK1 (by decide) (by decide)
    have c3U : Comm (opU a) (spinOn a 3) := Comm.sub_left' (cc (by decide)) (cc (by decide))
    have he : ∀ k, spinOn a 4 k * E = -((opK a k + spinOn a 3 k) * E) := by
      intro k
      have h7 : spinOn a 4 k = opL a k - spinOn a 3 k := by simp only [opL]; abel
      rw [h7, Matrix.sub_mul, hL, Matrix.add_mul]; abel
    have dG4 : G4 * E = E * ((1 / 2 : ℂ) • ((cas (a 4) - cas (a 3)) • 1 - siteK a)) := by
      have e2 : ∀ k, (opK a k + spinOn a 3 k) * (opK a k + spinOn a 3 k) * E = spinOn a 4 k * spinOn a 4 k * E := by
        intro k
        have e3 : (opK a k + spinOn a 3 k) * E = -(spinOn a 4 k * E) := by rw [he, neg_neg]
        have e4 : (opK a k + spinOn a 3 k) * spinOn a 4 k = spinOn a 4 k * (opK a k + spinOn a 3 k) := by
          rw [add_mul, mul_add, c4K, cc (I := 3) (K := 4) (by decide)]
        rw [Matrix.mul_assoc, e3, Matrix.mul_neg, ← Matrix.mul_assoc, e4, Matrix.mul_assoc, e3,
          Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
      have e1 : dot (opK a + spinOn a 3) (opK a + spinOn a 3) * E = cas (a 4) • E := by
        have e5 : dot (spinOn a 4) (spinOn a 4) * E = cas (a 4) • E := by
          rw [hCas, Matrix.smul_mul, Matrix.one_mul]
        rw [← e5, dot_eq, dot_eq]
        simp only [Matrix.add_mul, Pi.add_apply] at e2 ⊢
        rw [e2, e2, e2]
      rw [dot_add_self c3K, hCas, ← hCK, dot_comm c3K, ← hG4, Matrix.add_mul, Matrix.add_mul, dK, Matrix.smul_mul,
        Matrix.smul_mul, Matrix.one_mul] at e1
      have e2 : G4 * E = (1 / 2 : ℂ) • ((E * siteK a + cas (a 3) • E + (2 : ℂ) • (G4 * E)) - cas (a 3) • E - E * siteK a) := by
        module
      rw [e2, e1, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
      module
    have rG4 := ρdiag _ _ dG4
    have pG4 : G4 * E = E * ρ G4 := by rw [rG4, dG4]
    have pM4 : M4 * E = E * ρ M4 := hpres M4 fun k => by rw [hM4]; exact dot_comm_of_isVec (isVec_tot a 3) vU k
    obtain ⟨-, R2, R3⟩ := pair_relations (spinOn_isAng a 1) (spinOn_isAng a 2) (spinOn_isAng a 3) (cc (by decide))
      (cc (by decide)) (cc (by decide)) (hCas 1) (hCas 2) hCK hM4 hG4 rfl
    rw [hCas 3] at R3
    refine ⟨ρ M4, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
    · refine ρherm ?_
      rw [hM4]
      exact dot_isHermitian a (Comm.symm' c3U) (hK 3) fun k => (hK 1 k).sub (hK 2 k)
    · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · have := congrArg ρ R2
      simpa only [ρsub, ρadd, ρsmul, ρmul _ _ pM4, ρmul _ _ pK, ρmul _ _ (psub (pmul pK pM4) (pmul pM4 pK)),
        rK, rG4] using this
    · have := congrArg ρ R3
      simpa only [ρsub, ρadd, ρsmul, ρneg, ρone, ρmul _ _ pM4, ρmul _ _ pK, ρmul _ _ pG4,
        ρmul _ _ (psub (pmul pK pM4) (pmul pM4 pK)), rK, rG4] using this
    · have e1 : Ep * E = ((2 : ℂ) • M4 + (cas (a 1) - cas (a 2)) • 1) * E := by
        have e2 : Ep = (2 : ℂ) • M4 - dot (opU a) (opL a) := by
          rw [hEp, hM4, dot_comm (Comm.symm' c3U)]
          simp only [dot_eq, opV, opL, mul_sub, mul_add]; module
        have e3 : dot (opU a) (opL a) * E = -(dot (opU a) (opK a) * E) := by
          simp only [dot_eq, Matrix.add_mul, Matrix.mul_assoc, hL, Matrix.mul_neg]; abel
        have e4 : dot (opU a) (opK a) = (cas (a 1) - cas (a 2)) • 1 := by
          rw [sub_smul, ← hCas 1, ← hCas 2]
          have h12 := cc (I := 1) (K := 2) (by decide)
          simp only [dot_eq, opU, opK, mul_add, sub_mul, h12 _ _]; abel
        rw [e2, Matrix.sub_mul, e3, e4, Matrix.add_mul]; abel
      have e2 : ρ Ep = ρ ((2 : ℂ) • M4 + (cas (a 1) - cas (a 2)) • 1) := by
        simp only [ρ]; rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc]
      rw [e2, ρadd, ρsmul, ρsmul, ρone]

end ConservedQuantity
