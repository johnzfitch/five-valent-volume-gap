/-
"The Three Pairings on One State" (`pairings.tex`), the wave: the isometry from the functions on the grid onto the invariant space, with the functions of the pair 23 and the
eigenvectors of `T` (`grid_iso`).
-/
import ConservedQuantity.ReadGrid
import ThreePairings.WordOp

namespace ThreePairings.Wave

open Matrix VolumeGap ConservedQuantity ThreePairings.Word

/-- The sites of the grid of a vertex. -/
abbrev Gs (a : Fin 5 → ℕ) : Finset (ℤ × ℤ) := gridSite (a 0) (a 1) (a 2) (a 3) (a 4)

/-- A function on the grid without the phases `chi`. -/
noncomputable def ung (a : Fin 5 → ℕ) (u : Gs a → ℂ) : EuclideanSpace ℂ (Gs a) := WithLp.toLp 2 fun s => star (ConservedQuantity.chi (a 0) s) * u s

/-- What the isometry does. -/
structure IsIso (a : Fin 5 → ℕ) (U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] Sp a) : Prop where
  range : LinearMap.range U.toLinearMap = invariantSpace a
  pair : ∀ (f : ℝ → ℂ) v, toEuclideanLin (pairFun a 1 2 f) (U v) = U (WithLp.toLp 2 fun p => f ((p.1.1 : ℝ) / 2) * v p)
  eigen : ∀ (t : ℂ) (u : Gs a → ℂ), (∀ s, ∑ s', (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * u s' = t * u s) ↔
    (8 : ℂ) • toEuclideanLin (opT a) (U (ung a u)) = t • U (ung a u)

theorem grid_iso (a : Fin 5 → ℕ) : ∃ U, IsIso a U := by
  classical
  obtain ⟨U, hr, h1, -, -, hT⟩ := exists_links a
  refine ⟨U, hr, fun f v => ?_, fun t u => ?_⟩
  · have hs : ∀ p : Gs a, toEuclideanLin (pairFun a 1 2 f) (U (EuclideanSpace.single p 1)) = f ((p.1.1 : ℝ) / 2) • U (EuclideanSpace.single p 1) := fun p => by
      have h0 : (0 : ℝ) ≤ (p.1.1 : ℝ) / 2 := by
        have h2 := mem_gridSite.1 p.2
        have h3 : (0 : ℤ) ≤ p.1.1 := by omega
        have : (0 : ℝ) ≤ p.1.1 := by exact_mod_cast h3
        linarith
      exact congrArg (WithLp.toLp 2) (pairFun_mulVec_of_spin a 1 2 h0 (congrArg WithLp.ofLp (h1 p)) f)
    have hv : ∀ w : EuclideanSpace ℂ (Gs a), w = ∑ p, w p • EuclideanSpace.single p (1 : ℂ) := fun w => by
      ext s
      simp [Pi.single_apply]
    conv_lhs => rw [hv v]
    conv_rhs => rw [hv (WithLp.toLp 2 fun p => f ((p.1.1 : ℝ) / 2) * v p)]
    simp only [map_sum, map_smul, hs]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_smul, mul_comm]
  · have e0 : ∀ s : Gs a, ∑ s', (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * u s' =
        chi (a 0) s * (8 * ∑ s', (Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ)) * ung a u s') := fun s => by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      have e := chi_skew (S := a 0) (a₂ := a 1) (a₃ := a 2) (a₄ := a 3) (a₅ := a 4) s s'
      have e2 : gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' = 2 * gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) s s' := by rw [ThreeSpin.gridMatrix_two]; rfl
      have c1 := chi_unit (S := a 0) s.1
      have c2 := chi_unit (S := a 0) s'.1
      have e3 : ung a u s' = star (ConservedQuantity.chi (a 0) s') * u s' := rfl
      rw [e2, e3]
      push_cast
      linear_combination (2 * chi (a 0) s * star (ConservedQuantity.chi (a 0) s') * u s') * e - (2 * (gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * chi (a 0) s' * star (ConservedQuantity.chi (a 0) s') * u s') * c1 -
        (2 * (gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * u s') * c2
    have e4 : ((8 : ℂ) • toEuclideanLin (opT a) (U (ung a u)) = t • U (ung a u)) ↔
        ∀ s : Gs a, 8 * ∑ s', (Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ)) * ung a u s' = t * ung a u s := by
      have e5 : (8 : ℂ) • toEuclideanLin (opT a) (U (ung a u)) =
          U ((8 : ℂ) • toEuclideanLin ((skewK (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => Complex.I * (x : ℂ))) (ung a u)) := by
        rw [hT]; exact (U.map_smul _ _).symm
      have e6 : t • U (ung a u) = U (t • ung a u) := (U.map_smul _ _).symm
      rw [e5, e6]
      constructor
      · intro h s; exact congrFun (congrArg WithLp.ofLp (U.injective h)) s
      · intro h; refine congrArg U ?_; ext s; exact h s
    rw [e4]
    refine forall_congr' fun s => ?_
    have c1 := chi_unit (S := a 0) s.1
    have e3 : ung a u s = star (ConservedQuantity.chi (a 0) s) * u s := rfl
    rw [e0, e3]
    generalize 8 * ∑ s', (Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ)) * ung a u s' = z
    constructor <;> intro h
    · linear_combination star (ConservedQuantity.chi (a 0) s) * h - z * c1
    · rw [h]; linear_combination (t * u s) * c1

lemma ung_norm (a : Fin 5 → ℕ) (u : Gs a → ℂ) : ‖ung a u‖ ^ 2 = ∑ s, ‖u s‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : ‖star (ConservedQuantity.chi (a 0) s)‖ = 1 := by rw [norm_star]; unfold ConservedQuantity.chi; rw [norm_pow, Complex.norm_I, one_pow]
  change ‖star (ConservedQuantity.chi (a 0) s) * u s‖ ^ 2 = _
  rw [norm_mul, h, one_mul]

/-- Every vector of the invariant space comes from a function on the grid. -/
lemma IsIso.exists_fun {a : Fin 5 → ℕ} {U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] Sp a} (h : IsIso a U) {ψ : Sp a} (hψ : ψ ∈ invariantSpace a) : ∃ u, U (ung a u) = ψ := by
  rw [← h.range] at hψ
  obtain ⟨w, hw⟩ := hψ
  refine ⟨fun s => chi (a 0) s * w s, ?_⟩
  rw [← hw]
  change U _ = U w
  congr 1
  ext s
  change star (ConservedQuantity.chi (a 0) s) * (chi (a 0) s * w s) = w s
  rw [← mul_assoc, chi_unit, one_mul]

lemma IsIso.mem {a : Fin 5 → ℕ} {U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] Sp a} (h : IsIso a U) (v) : U v ∈ invariantSpace a := by
  rw [← h.range]; exact ⟨v, rfl⟩

end ThreePairings.Wave
