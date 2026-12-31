/-
"The Volume Gap at Five-Valent Vertices", Proposition 4.4 (the grid) and Proposition 4.5 (symmetry
at equal weights) for the operator itself: the matrix `gridMatrix` is the operator `i A_{α,β}` on the
invariant space, in an orthonormal basis.
-/
import VolumeGap.SpinPhases
import VolumeGap.SpinRelabel

namespace VolumeGap

open Matrix Finset Module.End

/-! ### From the matrices to the isometry -/

/-- The matrix whose columns are the recoupling basis with the right phases. -/
lemma exists_grid_basis (α β : ℝ) (a : Fin 5 → ℕ) :
    ∃ V : Matrix (SpinIndex a) (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) ℂ, Vᴴ * V = 1 ∧
      (∀ k, tot a k * V = 0) ∧ (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → ∃ w, φ = V *ᵥ w) ∧
      (Complex.I • normalForm α β a) * V =
        V * (gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ)) := by
  obtain ⟨E, m, n, ε, h1, h2, h3, h4, hm, hn, s1, s2⟩ := exists_small a
  obtain ⟨φ, hφ, hG⟩ := exists_phases hm hn s1 s2 α β
  have hu : (diagonal φ)ᴴ * diagonal φ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hφ)
  have hu' : diagonal φ * (diagonal φ)ᴴ = 1 := mul_eq_one_comm.1 hu
  have hT : (gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ)) =
      (diagonal φ)ᴴ * smallOp α β m n * diagonal φ := by
    ext p q
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    exact (hG p q).symm
  refine ⟨E * diagonal φ, ?_, fun k => ?_, fun ψ hψ => ⟨(diagonal φ)ᴴ *ᵥ (Eᴴ *ᵥ ψ), ?_⟩, ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, h1, Matrix.one_mul, hu]
  · rw [← Matrix.mul_assoc, h2, Matrix.zero_mul]
  · rw [mulVec_mulVec, Matrix.mul_assoc, hu', Matrix.mul_one]
    exact h3 ψ hψ
  · have h5 : (Complex.I • normalForm α β a) * E = E * smallOp α β m n := h4 α β
    rw [hT, ← Matrix.mul_assoc, h5, Matrix.mul_assoc E (diagonal φ), ← Matrix.mul_assoc (diagonal φ),
      ← Matrix.mul_assoc (diagonal φ), hu', Matrix.one_mul, Matrix.mul_assoc]

/-! ### FROZEN statements -/

/-- **Proposition 4.4 (the grid).** There is an orthonormal basis of the invariant space, numbered by
the sites of the grid, in which `i A_{α,β}` is the real symmetric nonnegative matrix `gridMatrix`:
an isometry `U` onto the invariant space with `(i A) U = U (gridMatrix)`. The signs of `α`, `β` and
the overall sign of the paper are absorbed in the phases of the basis. -/
theorem operator_eq_grid (α β : ℝ) (a : Fin 5 → ℕ) :
    ∃ U : EuclideanSpace ℂ (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) →ₗᵢ[ℂ]
        EuclideanSpace ℂ (SpinIndex a),
      LinearMap.range U.toLinearMap = invariantSpace a ∧
        ∀ v, toEuclideanLin (Complex.I • normalForm α β a) (U v) =
          U (toEuclideanLin ((gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4)).map
            (fun x : ℝ => (x : ℂ))) v) := by
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_grid_basis α β a
  have hin : ∀ x y, inner ℂ (toEuclideanLin V x) (toEuclideanLin V y) = inner ℂ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (V *ᵥ WithLp.ofLp y) ⬝ᵥ star (V *ᵥ WithLp.ofLp x) = _
    rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec,
      dotProduct_comm]
  refine ⟨(toEuclideanLin V).isometryOfInner hin, ?_, fun v => ?_⟩
  · ext ψ
    rw [mem_invariantSpace]
    constructor
    · rintro ⟨w, rfl⟩ k
      have : tot a k *ᵥ (V *ᵥ WithLp.ofLp w) = 0 := by rw [mulVec_mulVec, h2, zero_mulVec]
      exact congrArg (WithLp.toLp 2) this
    · intro h
      obtain ⟨w, hw⟩ := h3 (WithLp.ofLp ψ) fun k => congrArg WithLp.ofLp (h k)
      exact ⟨WithLp.toLp 2 w, (congrArg (WithLp.toLp 2) hw).symm⟩
  · have := congrArg (fun M => M *ᵥ WithLp.ofLp v) h4
    simp only [← mulVec_mulVec] at this
    exact congrArg (WithLp.toLp 2) this

/-- The eigenvalues of `i A_{α,β}` on the invariant space are those of the grid matrix. -/
theorem isInvEigenvalue_iff_grid (α β : ℝ) (a : Fin 5 → ℕ) (μ : ℂ) :
    IsInvEigenvalue a (Complex.I • normalForm α β a) μ ↔
      ∃ r : ℝ, μ = r ∧ HasEigenvalue (toLin' (gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4))) r := by
  obtain ⟨V, h1, h2, h3, h4⟩ := exists_grid_basis α β a
  rw [isInvEigenvalue_iff]
  set G := gridMatrix α β (a 0) (a 1) (a 2) (a 3) (a 4) with hGdef
  have hinj : ∀ w, V *ᵥ w = 0 → w = 0 := fun w hw => by
    rw [← one_mulVec w, ← h1, ← mulVec_mulVec, hw, mulVec_zero]
  constructor
  · rintro ⟨ψ, hψ, h0, he⟩
    obtain ⟨w, rfl⟩ := h3 ψ hψ
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mulVec_zero])
    have hw : G.map (fun x : ℝ => (x : ℂ)) *ᵥ w = μ • w := by
      rw [← sub_eq_zero]
      refine hinj _ ?_
      rw [mulVec_sub, mulVec_smul, ← he, mulVec_mulVec, mulVec_mulVec, h4, sub_self]
    have hherm : (G.map (fun x : ℝ => (x : ℂ))).IsHermitian :=
      gridMatrix_isHermitian.map _ fun x => (Complex.conj_ofReal x).symm
    -- the eigenvalue is real
    have hμ : star μ = μ := by
      have hne : star w ⬝ᵥ w ≠ 0 := by
        open scoped ComplexOrder in exact fun h => hw0 (dotProduct_star_self_eq_zero.1 h)
      have e1 : star w ⬝ᵥ (G.map (fun x : ℝ => (x : ℂ)) *ᵥ w) = μ * (star w ⬝ᵥ w) := by
        rw [hw, dotProduct_smul, smul_eq_mul]
      have e2 : star w ⬝ᵥ (G.map (fun x : ℝ => (x : ℂ)) *ᵥ w) = star μ * (star w ⬝ᵥ w) := by
        rw [dotProduct_mulVec, ← hherm.eq, ← star_mulVec, hw, star_smul, smul_dotProduct, smul_eq_mul]
      exact mul_right_cancel₀ hne (e2.symm.trans e1)
    obtain ⟨r, rfl⟩ : ∃ r : ℝ, μ = r := ⟨μ.re, (Complex.conj_eq_iff_re.1 hμ).symm⟩
    refine ⟨r, rfl, hasEigenvalue_iff_mulVec.2 ?_⟩
    have hre : G *ᵥ (fun p => (w p).re) = r • fun p => (w p).re := by
      ext p
      have := congrArg Complex.re (congrFun hw p)
      simpa [mulVec, dotProduct, Complex.re_sum] using this
    have him : G *ᵥ (fun p => (w p).im) = r • fun p => (w p).im := by
      ext p
      have := congrArg Complex.im (congrFun hw p)
      simpa [mulVec, dotProduct, Complex.im_sum] using this
    by_cases h : (fun p => (w p).re) = 0
    · refine ⟨_, fun h' => hw0 (funext fun p => ?_), him⟩
      exact Complex.ext (congrFun h p) (congrFun h' p)
    · exact ⟨_, h, hre⟩
  · rintro ⟨r, rfl, hr⟩
    obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hr
    have hw : G.map (fun x : ℝ => (x : ℂ)) *ᵥ (fun p => (x p : ℂ)) = (r : ℂ) • fun p => (x p : ℂ) := by
      ext p
      have := congrArg (fun z : ℝ => (z : ℂ)) (congrFun hx p)
      simpa [mulVec, dotProduct] using this
    refine ⟨V *ᵥ (fun p => (x p : ℂ)), fun k => by rw [mulVec_mulVec, h2, zero_mulVec], fun h => ?_, ?_⟩
    · refine hx0 (funext fun p => ?_)
      have := congrFun (hinj _ h) p
      exact Complex.ofReal_eq_zero.1 this
    · rw [mulVec_mulVec, h4, ← mulVec_mulVec, hw, mulVec_smul]

/-- Exchanging the two spins of the first pair does not change the grid matrix. -/
lemma gridMatrix_swap_iff (t : ℝ) (S b₀ b₁ b₂ b₃ : ℕ) (μ : ℝ) :
    HasEigenvalue (toLin' (gridMatrix t t S b₁ b₀ b₂ b₃)) μ ↔
      HasEigenvalue (toLin' (gridMatrix t t S b₀ b₁ b₂ b₃)) μ := by
  have h1 : gridSite S b₁ b₀ b₂ b₃ = gridSite S b₀ b₁ b₂ b₃ := by
    ext p; rw [mem_gridSite, mem_gridSite]; constructor <;> intro h <;> omega
  have h2 : gridX S b₁ b₀ = gridX S b₀ b₁ := by
    ext p
    unfold gridX pairLinkSq
    rw [add_comm (b₁ : ℝ), show (((b₁ : ℝ) - b₀) / 2) ^ 2 = (((b₀ : ℝ) - b₁) / 2) ^ 2 by ring]
  rw [hasEigenvalue_gridMatrix_iff, hasEigenvalue_gridMatrix_iff, h1]
  unfold gridOp
  rw [h2]

/-- The cyclic permutation of the outer spins does not change the spectrum. -/
lemma gridMatrix_rotate_iff (t : ℝ) (S b₀ b₁ b₂ b₃ : ℕ) (μ : ℝ) :
    HasEigenvalue (toLin' (gridMatrix t t S b₁ b₂ b₃ b₀)) μ ↔
      HasEigenvalue (toLin' (gridMatrix t t S b₀ b₁ b₂ b₃)) μ := by
  have h := isInvEigenvalue_rotate ![S, b₀, b₁, b₂, b₃] t (μ : ℂ)
  have hr : ∀ (a : Fin 5 → ℕ), IsInvEigenvalue a (Complex.I • normalForm t t a) (μ : ℂ) ↔
      HasEigenvalue (toLin' (gridMatrix t t (a 0) (a 1) (a 2) (a 3) (a 4))) μ := by
    intro a
    rw [isInvEigenvalue_iff_grid]
    constructor
    · rintro ⟨r, h1, h2⟩
      rwa [Complex.ofReal_injective h1]
    · exact fun h => ⟨μ, rfl, h⟩
  rw [hr, hr] at h
  exact h

/-- **Proposition 4.5 (symmetry at equal weights).** For equal weights the spectrum of the grid
matrix does not depend on the order of the four outer spins. -/
theorem gridMatrix_perm (t : ℝ) (S : ℕ) (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4)) (μ : ℝ) :
    HasEigenvalue (toLin' (gridMatrix t t S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) μ ↔
      HasEigenvalue (toLin' (gridMatrix t t S (a 0) (a 1) (a 2) (a 3))) μ := by
  have key : ∀ π : Equiv.Perm (Fin 4), ∀ a : Fin 4 → ℕ,
      HasEigenvalue (toLin' (gridMatrix t t S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) μ ↔
        HasEigenvalue (toLin' (gridMatrix t t S (a 0) (a 1) (a 2) (a 3))) μ := by
    intro π
    have hπ : π ∈ Subgroup.closure ({finRotate 4, Equiv.swap 0 (finRotate 4 0)} :
        Set (Equiv.Perm (Fin 4))) := by
      rw [Equiv.Perm.closure_cycle_adjacent_swap isCycle_finRotate support_finRotate 0]
      trivial
    induction hπ using Subgroup.closure_induction with
    | mem σ hσ =>
      intro a
      rcases hσ with rfl | hσ
      · exact gridMatrix_rotate_iff t S (a 0) (a 1) (a 2) (a 3) μ
      · rw [Set.mem_singleton_iff] at hσ
        subst hσ
        exact gridMatrix_swap_iff t S (a 0) (a 1) (a 2) (a 3) μ
    | one => intro a; rfl
    | mul σ τ _ _ h1 h2 => intro a; exact (h2 (a ∘ σ)).trans (h1 a)
    | inv σ _ h =>
      intro a
      have := h (a ∘ (σ⁻¹ : Equiv.Perm (Fin 4)))
      have e : ∀ i, (a ∘ (σ⁻¹ : Equiv.Perm (Fin 4))) (σ i) = a i := fun i =>
        congrArg a (σ.symm_apply_apply i)
      rw [e, e, e, e] at this
      exact this.symm
  exact key π a

end VolumeGap
