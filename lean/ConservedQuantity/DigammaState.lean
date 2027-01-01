/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.4, the exact part: for four equal outer spins a simple eigenvector of `T` is an eigenvector of the
digamma sum, it is symmetric under the exchange of the two pairs, and the eigenvalue is given by one pair of neighbours only (`half_sum`). There is no wave packet.
-/
import ConservedQuantity.Main
import VolumeGap.SpinRelabel

namespace ConservedQuantity

open Matrix Finset VolumeGap

section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A unitary matrix that intertwines two Hermitian matrices intertwines their functions. -/
theorem matFun_conj {A B P : Matrix ι ι ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) (h : P * A = B * P) (f : ℝ → ℂ) : P * matFun hA f = matFun hB f * P := by
  have h1 : B * (P * eigV hA) = P * eigV hA * diagonal fun i => (hA.eigenvalues i : ℂ) := by
    have e : A * eigV hA = eigV hA * diagonal fun i => (hA.eigenvalues i : ℂ) := by
      have := eig_self hA
      unfold eig at this
      rw [← this, ← Matrix.mul_assoc, ← Matrix.mul_assoc, eigV_mul_star, Matrix.one_mul]
    rw [← Matrix.mul_assoc, ← h, Matrix.mul_assoc, e, Matrix.mul_assoc]
  have h2 := matFun_mul_of_columns hB h1 f
  rw [matFun_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, Matrix.mul_assoc, eigV_mul_star, Matrix.mul_one]

end

variable {a : Fin 5 → ℕ}

/-- A permutation of the edges, as a unitary matrix. -/
theorem exists_edges {a' : Fin 5 → ℕ} (ρ : Equiv.Perm (Fin 5)) (h : a ∘ ρ = a') : ∃ P : Matrix (SpinIndex a') (SpinIndex a) ℂ, Pᴴ * P = 1 ∧
    ∀ I k, P * spinOn a (ρ I) k = spinOn a' I k * P := by
  subst h
  set τ := relabelEquiv5 a ρ
  refine ⟨(1 : Matrix (SpinIndex a) (SpinIndex a) ℂ).submatrix τ id, ?_, fun I k => ?_⟩
  · rw [conjTranspose_submatrix, conjTranspose_one, submatrix_mul_equiv, Matrix.one_mul, submatrix_id_id]
  · rw [spinOn_relabel, submatrix_mul_equiv, Matrix.mul_one]
    ext p q
    simp only [Matrix.mul_apply, submatrix_apply, Matrix.one_apply, id, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    rfl

/-- The exchange of the pairs `23` and `45`. -/
def pairSwap : Equiv.Perm (Fin 5) := Equiv.swap 1 3 * Equiv.swap 2 4

/-- **The exchange of the two pairs of a vertex with four equal outer spins.** -/
theorem exists_pairSwap (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) : ∃ P : Op a, Pᴴ * P = 1 ∧ (∀ k, P * (∑ I, spinOn a I k) = (∑ I, spinOn a I k) * P) ∧ P * opT a = opT a * P ∧
    ∀ f : ℝ → ℂ, P * pairFun a 3 4 f = pairFun a 1 2 f * P ∧ P * pairFun a 4 1 f = pairFun a 2 3 f * P ∧ P * pairFun a 1 2 f = pairFun a 3 4 f * P := by
  have ha : a ∘ pairSwap = a := by
    funext i; fin_cases i <;> simp [pairSwap, Equiv.swap_apply_def, h2, h3, h4]
  obtain ⟨P, h1, h⟩ := exists_edges pairSwap ha
  have g0 : ∀ k, P * spinOn a 0 k = spinOn a 0 k * P := h 0
  have g1 : ∀ k, P * spinOn a 3 k = spinOn a 1 k * P := h 1
  have g2 : ∀ k, P * spinOn a 4 k = spinOn a 2 k * P := h 2
  have g3 : ∀ k, P * spinOn a 1 k = spinOn a 3 k * P := h 3
  have g4 : ∀ k, P * spinOn a 2 k = spinOn a 4 k * P := h 4
  have mul2 : ∀ {A B A' B' : Op a}, P * A = A' * P → P * B = B' * P → P * (A * B) = A' * B' * P := fun e1 e2 => by
    rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, Matrix.mul_assoc]
  have cas : ∀ {I K I' K' : Fin 5}, (∀ k, P * spinOn a I k = spinOn a I' k * P) → (∀ k, P * spinOn a K k = spinOn a K' k * P) → P * pairCas a I K = pairCas a I' K' * P := fun e1 e2 => by
    unfold pairCas
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun k _ => mul2 (by rw [Matrix.mul_add, Matrix.add_mul, e1, e2]) (by rw [Matrix.mul_add, Matrix.add_mul, e1, e2])
  have trip : ∀ {K L K' L' : Fin 5}, (∀ k, P * spinOn a K k = spinOn a K' k * P) → (∀ k, P * spinOn a L k = spinOn a L' k * P) → P * tripleProduct a 0 K L = tripleProduct a 0 K' L' * P := fun e1 e2 => by
    unfold tripleProduct
    rw [Matrix.mul_sum, Matrix.sum_mul]
    exact sum_congr rfl fun k _ => mul2 (g0 k) (by rw [Matrix.mul_sub, Matrix.sub_mul, mul2 (e1 _) (e2 _), mul2 (e1 _) (e2 _)])
  refine ⟨P, h1, fun k => ?_, ?_, fun f => ⟨matFun_conj _ _ (cas g1 g2) _, matFun_conj _ _ (cas g2 g3) _, matFun_conj _ _ (cas g3 g4) _⟩⟩
  · simp only [Fin.sum_univ_five, Matrix.mul_add, Matrix.add_mul, g0, g1, g2, g3, g4]
    abel
  · unfold opT
    rw [Matrix.mul_add, Matrix.add_mul, trip g3 g4, trip g1 g2, add_comm]

/-- `ψ(1 + l₂₃) + ψ(1 + l₃₄)`, one half of the digamma sum. -/
noncomputable def halfSum (a : Fin 5 → ℕ) : Op a := pairFun a 1 2 (fun l => psi (1 + l)) + pairFun a 2 3 fun l => psi (1 + l)

lemma digammaSum_isHermitian (a : Fin 5 → ℕ) : (digammaSum a)ᴴ = digammaSum a := by
  unfold digammaSum
  simp only [conjTranspose_add, pairFun_conjTranspose, Complex.star_def, Complex.conj_ofReal]

lemma halfSum_isHermitian (a : Fin 5 → ℕ) : (halfSum a)ᴴ = halfSum a := by
  unfold halfSum
  simp only [conjTranspose_add, pairFun_conjTranspose, Complex.star_def, Complex.conj_ofReal]

lemma inner_adjoint {A : Op a} (f ψ : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ f (toEuclideanLin A ψ) = inner ℂ (toEuclideanLin Aᴴ f) ψ := by
  rw [toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

/-- **One half is enough.** Let the four outer spins be equal and let `ψ` be a simple eigenvector of `T` on the invariant space. Then `ψ` is an eigenvector of the digamma sum with a real
value `e`, and there are a unitary `V` that keeps the invariant space and a number `c` of modulus one with `V ψ = c ψ` and
`e ⟨f, ψ⟩ = ⟨K f, ψ⟩ + c ⟨K V f, ψ⟩` for all `f`, where `K = ψ(1 + l₂₃) + ψ(1 + l₃₄)`. -/
theorem half_sum (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) (h0 : ψ ≠ 0) {t : ℂ}
    (ht : toEuclideanLin (opT a) ψ = t • ψ) (hs : ∀ φ ∈ invariantSpace a, toEuclideanLin (opT a) φ = t • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ (e : ℝ) (V : Op a) (c : ℂ), toEuclideanLin (digammaSum a) ψ = (e : ℂ) • ψ ∧ Vᴴ * V = 1 ∧ ‖c‖ = 1 ∧ toEuclideanLin V ψ = c • ψ ∧
      (∀ φ ∈ invariantSpace a, toEuclideanLin V φ ∈ invariantSpace a) ∧
      ∀ f, (e : ℂ) * inner ℂ f ψ = inner ℂ (toEuclideanLin (halfSum a) f) ψ + c * inner ℂ (toEuclideanLin (halfSum a) (toEuclideanLin V f)) ψ := by
  obtain ⟨V, hV, htot, hT, hf⟩ := exists_pairSwap h2 h3 h4
  have mul : ∀ (A B : Op a) (φ : EuclideanSpace ℂ (SpinIndex a)), toEuclideanLin (A * B) φ = toEuclideanLin A (toEuclideanLin B φ) := fun A B φ => by
    rw [toLpLin_mul_same]; rfl
  obtain ⟨hm, hcT, -⟩ := digammaSum_comm_opT_opQ a h2 h3 h4 hψ
  obtain ⟨e, he⟩ := hs _ hm (by rw [← hcT, ht, map_smul])
  have hVm : ∀ φ ∈ invariantSpace a, toEuclideanLin V φ ∈ invariantSpace a := fun φ hφ => by
    rw [mem_invariantSpace] at hφ ⊢
    intro k
    have := hφ k
    rw [← mul, ← htot k, mul, this, map_zero]
  obtain ⟨c, hc⟩ := hs _ (hVm ψ hψ) (by rw [← mul, ← hT, mul, ht, map_smul])
  have hiso : ∀ f g, inner ℂ (toEuclideanLin V f) (toEuclideanLin V g) = inner ℂ f g := fun f g => by
    rw [inner_adjoint, ← mul, hV, toLpLin_one]; rfl
  have hn : (inner ℂ ψ ψ : ℂ) ≠ 0 := inner_self_ne_zero.2 h0
  have hc1 : ‖c‖ = 1 := by
    have h1 := hiso ψ ψ
    rw [hc, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul'] at h1
    have h2 : ((‖c‖ : ℂ)) ^ 2 = 1 := mul_right_cancel₀ hn (by rw [h1, one_mul])
    have h3 : ‖c‖ ^ 2 = 1 := by exact_mod_cast h2
    nlinarith [norm_nonneg c]
  have her : (starRingEnd ℂ) e = e := by
    have h1 := inner_adjoint (A := digammaSum a) ψ ψ
    rw [digammaSum_isHermitian, he, inner_smul_left, inner_smul_right] at h1
    exact (mul_right_cancel₀ hn h1).symm
  obtain ⟨e', he'⟩ := Complex.conj_eq_iff_real.1 her
  refine ⟨e', V, c, by rw [he, he'], hV, hc1, hc, hVm, fun f => ?_⟩
  have hsplit : V * digammaSum a = V * halfSum a + halfSum a * V := by
    unfold digammaSum halfSum
    simp only [Matrix.mul_add, Matrix.add_mul]
    rw [(hf _).1, (hf _).2.1]
    abel
  have h1 : inner ℂ (toEuclideanLin V f) (toEuclideanLin (V * digammaSum a) ψ) = (e' : ℂ) * c * inner ℂ (toEuclideanLin V f) ψ := by
    rw [mul, he, map_smul, hc, smul_smul, inner_smul_right, he']
  have h2 : inner ℂ (toEuclideanLin V f) ψ * c = inner ℂ f ψ := by
    rw [← hiso f ψ, hc, inner_smul_right, mul_comm]
  have h3 : inner ℂ (toEuclideanLin V f) (toEuclideanLin (V * digammaSum a) ψ) =
      inner ℂ (toEuclideanLin (halfSum a) f) ψ + c * inner ℂ (toEuclideanLin (halfSum a) (toEuclideanLin V f)) ψ := by
    rw [hsplit, map_add, LinearMap.add_apply, inner_add_right, mul, hiso, inner_adjoint, halfSum_isHermitian, mul, hc, map_smul, inner_smul_right, inner_adjoint, halfSum_isHermitian]
  rw [← h3, h1, ← h2]
  ring

end ConservedQuantity
