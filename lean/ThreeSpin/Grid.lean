/-
"The Three-Spin Limit of the Five-Valent Volume Operator", Lemma 2.1: the grid of `2U_z`.
-/
import ThreeSpin.Defs
import ThreeSpin.GridSym
import ThreeSpin.GridBasis

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap

/-! ### FROZEN statements -/

/-- **Lemma 2.1.** For `B - C` integral the weight space `M` of the spins `B, C, A` has an orthonormal
basis, numbered by the sites, in which `2U_z` has the matrix `rayMatrix`. -/
theorem ray_basis (b c a : ℕ) (M : ℤ) (hbc : (b + c) % 2 = 0) :
    ∃ v : raySite b c a M → EuclideanSpace ℂ (SpinIndex ![b, c, a]), Orthonormal ℂ v ∧
      Submodule.span ℂ (Set.range v) = weightSpace ![b, c, a] M ∧
      ∀ p, (2 : ℂ) • toEuclideanLin (uz ![b, c, a]) (v p) =
        ∑ q, ((rayMatrix b c a M q p : ℝ) : ℂ) • v q := by
  obtain ⟨E, h1, h2, h3, h4⟩ := exists_ray_matrix' b c a M hbc
  have hin : ∀ p q, inner ℂ (WithLp.toLp 2 (E.col p)) (WithLp.toLp 2 (E.col q)) =
      (Eᴴ * E) p q := fun p q => by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl
  refine ⟨fun p => WithLp.toLp 2 (E.col p), ?_, ?_, fun p => ?_⟩
  · rw [orthonormal_iff_ite]
    intro p q
    rw [hin, h1, Matrix.one_apply]
  · have hmem : ∀ ψ : EuclideanSpace ℂ (SpinIndex ![b, c, a]), ψ ∈ weightSpace ![b, c, a] M ↔
        totZ ![b, c, a] *ᵥ WithLp.ofLp ψ = ((M : ℂ) / 2) • WithLp.ofLp ψ := by
      intro ψ
      rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
      exact ⟨fun h => congrArg WithLp.ofLp h, fun h => congrArg (WithLp.toLp 2) h⟩
    refine le_antisymm (Submodule.span_le.2 ?_) fun ψ hψ => ?_
    · rintro _ ⟨p, rfl⟩
      refine (hmem _).2 ?_
      ext x
      exact congrFun (congrFun h2 x) p
    · obtain ⟨w, hw⟩ := h3 _ ((hmem ψ).1 hψ)
      have : ψ = ∑ p, w p • WithLp.toLp 2 (E.col p) := by
        apply WithLp.ofLp_injective 2
        rw [hw, WithLp.ofLp_sum]
        ext x
        rw [Finset.sum_apply]
        exact sum_congr rfl fun p _ => mul_comm _ _
      rw [this]
      exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, rfl⟩)
  · apply WithLp.ofLp_injective 2
    rw [WithLp.ofLp_sum]
    ext x
    have h := congrFun (congrFun h4 x) p
    rw [Matrix.smul_mul] at h
    refine h.trans ?_
    rw [Finset.sum_apply]
    exact sum_congr rfl fun q _ => mul_comm _ _

/-- **Lemma 2.1**, for the eigenvalues. -/
theorem isUzEigenvalue_iff {b c a : ℕ} {M : ℤ} (hbc : (b + c) % 2 = 0) {μ : ℝ} :
    IsUzEigenvalue ![b, c, a] M μ ↔ HasEigenvalue (toLin' (rayMatrix b c a M)) (2 * μ) := by
  obtain ⟨E, h1, h2, h3, h4⟩ := exists_ray_matrix' b c a M hbc
  rw [isUzEigenvalue_iff_mulVec, hasEigenvalue_iff_mulVec]
  obtain ⟨R, hR⟩ : ∃ R, R = rayMatrix b c a M := ⟨_, rfl⟩
  rw [← hR] at h4 ⊢
  have hinj : ∀ w, E *ᵥ w = 0 → w = 0 := fun w hw => by
    rw [← one_mulVec w, ← h1, ← mulVec_mulVec, hw, mulVec_zero]
  constructor
  · rintro ⟨ψ, hψ, h0, he⟩
    obtain ⟨w, rfl⟩ := h3 ψ hψ
    have hw0 : w ≠ 0 := fun h => h0 (by rw [h, mulVec_zero])
    have hw : R.map (fun x : ℝ => (x : ℂ)) *ᵥ w = ((2 * μ : ℝ) : ℂ) • w := by
      rw [← sub_eq_zero]
      refine hinj _ ?_
      rw [mulVec_sub, mulVec_mulVec, ← h4, ← mulVec_mulVec, smul_mulVec, he, mulVec_smul, smul_smul]
      push_cast
      exact sub_self _
    have hre : R *ᵥ (fun p => (w p).re) = (2 * μ) • fun p => (w p).re := by
      ext p
      have := congrArg Complex.re (congrFun hw p)
      rw [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul] at this
      simpa [mulVec, dotProduct, Complex.re_sum] using this
    have him : R *ᵥ (fun p => (w p).im) = (2 * μ) • fun p => (w p).im := by
      ext p
      have := congrArg Complex.im (congrFun hw p)
      rw [Pi.smul_apply, smul_eq_mul, Complex.im_ofReal_mul] at this
      simpa [mulVec, dotProduct, Complex.im_sum] using this
    by_cases h : (fun p => (w p).re) = 0
    · refine ⟨_, fun h' => hw0 (funext fun p => ?_), him⟩
      exact Complex.ext (congrFun h p) (congrFun h' p)
    · exact ⟨_, h, hre⟩
  · rintro ⟨x, hx0, hx⟩
    have hw : R.map (fun x : ℝ => (x : ℂ)) *ᵥ (fun p => (x p : ℂ)) =
        ((2 * μ : ℝ) : ℂ) • fun p => (x p : ℂ) := by
      ext p
      have := congrArg (fun z : ℝ => (z : ℂ)) (congrFun hx p)
      simpa [mulVec, dotProduct] using this
    refine ⟨E *ᵥ (fun p => (x p : ℂ)), ?_, fun h => ?_, ?_⟩
    · rw [mulVec_mulVec, h2, smul_mulVec]
    · refine hx0 (funext fun p => ?_)
      exact Complex.ofReal_eq_zero.1 (congrFun (hinj _ h) p)
    · have h5 : (2 : ℂ) • (uz ![b, c, a] *ᵥ (E *ᵥ fun p => (x p : ℂ))) =
          (2 : ℂ) • ((μ : ℂ) • (E *ᵥ fun p => (x p : ℂ))) := by
        rw [← smul_mulVec, mulVec_mulVec, h4, ← mulVec_mulVec, hw, mulVec_smul, smul_smul]
        push_cast; rfl
      exact smul_right_injective _ (two_ne_zero (α := ℂ)) h5

/-- **Lemma 2.1**, last sentence: the spectrum does not depend on the order of the three spins. -/
theorem isUzEigenvalue_perm (a : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) {M : ℤ} {μ : ℝ} :
    IsUzEigenvalue (a ∘ σ) M μ ↔ IsUzEigenvalue a M μ := by
  exact isUz_perm σ a

/-- The spectrum is symmetric, and `M` and `-M` have the same spectrum. -/
theorem isUzEigenvalue_neg (a : Fin 3 → ℕ) {M : ℤ} {μ : ℝ} :
    (IsUzEigenvalue a M (-μ) ↔ IsUzEigenvalue a M μ) ∧
      (IsUzEigenvalue a (-M) μ ↔ IsUzEigenvalue a M μ) := by
  exact ⟨isUz_neg, isUz_weight_neg⟩

end ThreeSpin
