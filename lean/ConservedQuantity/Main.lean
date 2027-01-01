/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved/conserved.tex`): the finite statements,
Theorems 1.1 and 1.2, Propositions 2.1 and 4.1.
-/
import ConservedQuantity.LinksBasis

namespace ConservedQuantity

open Matrix Finset VolumeGap

/-! ### FROZEN statements -/

/-- **Theorem 1.1**, the commutation: `[t(u), t(v)] = 0`, on the whole tensor product. -/
theorem transfer_commute (a : Fin 5 → ℕ) (u v : ℂ) : Commute (transfer a u) (transfer a v) := by
  exact transfer_comm a u v

/-- The operators `t(u)`, `T` and `Q` preserve the invariant space. -/
theorem operators_invariant (a : Fin 5 → ℕ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    (∀ u, toEuclideanLin (transfer a u) ψ ∈ invariantSpace a) ∧
      toEuclideanLin (opT a) ψ ∈ invariantSpace a ∧ toEuclideanLin (opQ a) ψ ∈ invariantSpace a := by
  exact ⟨fun u => (isScalar_transfer u).mem hψ, isScalar_opT.mem hψ, isScalar_opQ.mem hψ⟩

/-- **Theorem 1.1**, formula (5): `t(u) = u⁴ - ½ (C_J - ∑ C_{j_i}) u² - u T + Q` on the invariant space. -/
theorem transfer_eq (a : Fin 5 → ℕ) (u : ℂ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (transfer a u) ψ =
      (u ^ 4 - 1 / 2 * ((casR (a 0) - (casR (a 1) + casR (a 2) + casR (a 3) + casR (a 4)) : ℝ) : ℂ) * u ^ 2) • ψ -
        u • toEuclideanLin (opT a) ψ + toEuclideanLin (opQ a) ψ := by
  exact transfer_vec u hψ

/-- **Theorem 1.1**, `[Q, T] = 0` on the invariant space. -/
theorem opQ_opT_comm (a : Fin 5 → ℕ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (opQ a) (toEuclideanLin (opT a) ψ) = toEuclideanLin (opT a) (toEuclideanLin (opQ a) ψ) := by
  have h0 : opQ a = transfer a 0 := by rw [transfer_expand]; simp
  exact (comm_of_transfer isScalar_opQ (fun u => by rw [h0, transfer_comm]) hψ).1

/-- **Theorem 1.2**: for four equal outer spins the digamma sum commutes with `t(u)`. -/
theorem digammaSum_commute (a : Fin 5 → ℕ) (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) (u : ℂ) :
    Commute (digammaSum a) (transfer a u) := by
  exact digammaSum_comm a h2 h3 h4 u

/-- **Theorem 1.2**, `and so with T and Q`, on the invariant space, which the digamma sum preserves. -/
theorem digammaSum_comm_opT_opQ (a : Fin 5 → ℕ) (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (digammaSum a) ψ ∈ invariantSpace a ∧
      toEuclideanLin (digammaSum a) (toEuclideanLin (opT a) ψ) =
        toEuclideanLin (opT a) (toEuclideanLin (digammaSum a) ψ) ∧
      toEuclideanLin (digammaSum a) (toEuclideanLin (opQ a) ψ) =
        toEuclideanLin (opQ a) (toEuclideanLin (digammaSum a) ψ) := by
  have hS : IsScalar a (digammaSum a) :=
    (((isScalar_pairFun 1 2 _).add (isScalar_pairFun 2 3 _)).add (isScalar_pairFun 3 4 _)).add (isScalar_pairFun 4 1 _)
  exact ⟨hS.mem hψ, comm_of_transfer hS (digammaSum_comm a h2 h3 h4) hψ⟩

/-- The spin operator of a pair: `l (l + 1) = (J_I + J_K)²` and `l ≥ 0`, so `pairFun` is what the text means by a
function of `l`. The eigenvalues of `l` are the numbers `|j_I - j_K|, …, j_I + j_K` in steps of one. -/
theorem pairSpin_spec {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K) :
    pairFun a I K (fun l => l * (l + 1)) = pairCas a I K ∧
      ∀ i, ∃ x : ℕ, |(a I : ℤ) - a K| ≤ x ∧ x ≤ a I + a K ∧ (x + a I + a K) % 2 = 0 ∧
        spinOf ((pairCas_isHermitian a I K).eigenvalues i) = (x : ℝ) / 2 := by
  refine ⟨pairFun_cas a hIK, fun i => ?_⟩
  obtain ⟨x, h1, h2, h3, -, h4⟩ := spin_eigenvalue a hIK i
  exact ⟨x, h1, h2, h3, h4⟩

/-- **Proposition 2.1**: the operator (10) is unitary, and it exchanges the two factors with their arguments. The
products are those of matrices of size two with operator entries. -/
theorem exchange {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K) (s : ℝ) (u : ℂ) :
    (exchangeOp a I K s)ᴴ * exchangeOp a I K s = 1 ∧ exchangeOp a I K s * (exchangeOp a I K s)ᴴ = 1 ∧
      ∀ p q, exchangeOp a I K s * (lax a I (u + s / 2) * lax a K (u - s / 2)) p q * (exchangeOp a I K s)ᴴ =
        (lax a K (u - s / 2) * lax a I (u + s / 2)) p q := by
  exact ⟨(exchangeOp_unitary a hIK s).1, (exchangeOp_unitary a hIK s).2, exchangeOp_lax a hIK s u⟩

/-- **Proposition 4.1** (the links of `Q`): there is an orthonormal basis of the invariant space, numbered by the
sites `(2l, 2c)` of the grid, in which the pairs `(2, 3)` and `(4, 5)` have the spins `l` and `c`, the matrix of `Q` is
`linksQ`, and the matrix of `T` is `i` times a real skew matrix whose entries have the moduli of the links of the grid
(`gridMatrix 1 1` is `4 |T|` entry by entry). -/
theorem links_of_Q (a : Fin 5 → ℕ) :
    ∃ U : EuclideanSpace ℂ (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a),
      LinearMap.range U.toLinearMap = invariantSpace a ∧
      (∀ p, toEuclideanLin (pairCas a 1 2) (U (EuclideanSpace.single p 1)) =
        ((p.1.1 / 2 * (p.1.1 / 2 + 1) : ℝ) : ℂ) • U (EuclideanSpace.single p 1)) ∧
      (∀ p, toEuclideanLin (pairCas a 3 4) (U (EuclideanSpace.single p 1)) =
        ((p.1.2 / 2 * (p.1.2 / 2 + 1) : ℝ) : ℂ) • U (EuclideanSpace.single p 1)) ∧
      (∀ v, toEuclideanLin (opQ a) (U v) =
        U (toEuclideanLin ((linksQ (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ))) v)) ∧
      ∃ K : Matrix (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) ℝ,
        Kᵀ = -K ∧ (∀ p q, 4 * |K p q| = gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) p q) ∧
        ∀ v, toEuclideanLin (opT a) (U v) = U (toEuclideanLin (K.map (fun x : ℝ => Complex.I * (x : ℂ))) v) := by
  obtain ⟨U, h1, h2, h3, h4, h5⟩ := exists_links a
  exact ⟨U, h1, h2, h3, h4, _, skewK_transpose, skewK_abs, h5⟩

end ConservedQuantity
