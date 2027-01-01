/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the isometry from the functions on the grid onto the invariant space, with the pairs `(1, 2)`, `(0, 4)`
and `(2, 3)` and with the eigenvectors of `T` (`exists_iso`).
-/
import PairingMeasurements.StateReal
import ThreePairings.WaveIso

namespace PairingMeasurements.StateSite

open Matrix VolumeGap ConservedQuantity ThreePairings.Word ThreePairings.Wave

theorem exists_iso (a : Fin 5 → ℕ) (hS : 0 < a 0) :
    ∃ (U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] Sp a) (w : Matrix (Gs a) (Gs a) ℂ), IsIso a U ∧
      (∀ v, toEuclideanLin (pairCas a 0 4) (U v) = U (toEuclideanLin (of fun p r : Gs a => (xm a p.1 r.1 : ℂ)) v)) ∧
      (∀ v, toEuclideanLin (pairCas a 2 3) (U v) = U (toEuclideanLin w v)) ∧ ∀ p r : Gs a, r.1.1 = p.1.1 + 2 → w p r = (wm a p.1 r.1 : ℂ) := by
  classical
  obtain ⟨V, w, h1, h2, h3', hK, hL, hT', hX, hW, hw⟩ := exists_real a hS
  have h3 : ∀ φ, (∀ k, tot a k *ᵥ φ = 0) → ∃ w, φ = V *ᵥ w := fun φ h => ⟨_, h3' φ h⟩
  have hin : ∀ x y, inner ℂ (toEuclideanLin V x) (toEuclideanLin V y) = inner ℂ x y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
    change (V *ᵥ WithLp.ofLp y) ⬝ᵥ star (V *ᵥ WithLp.ofLp x) = _
    rw [star_mulVec, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec, h1, one_mulVec,
      dotProduct_comm]
  have hop : ∀ {B : Op a} {M : Matrix (Site a) (Site a) ℂ}, B * V = V * M → ∀ v,
      toEuclideanLin B (toEuclideanLin V v) = toEuclideanLin V (toEuclideanLin M v) := by
    intro B M h v
    have := congrArg (fun M => M *ᵥ WithLp.ofLp v) h
    simp only [← mulVec_mulVec] at this
    exact congrArg (WithLp.toLp 2) this
  have hd : ∀ (d : Site a → ℂ) p, toEuclideanLin (diagonal d) (EuclideanSpace.single p 1) =
      d p • EuclideanSpace.single p (1 : ℂ) := by
    intro d p
    ext r
    change (diagonal d *ᵥ Pi.single p 1) r = d p * (Pi.single p 1 : Site a → ℂ) r
    rw [mulVec_diagonal]
    by_cases h : r = p
    · subst h; rfl
    · rw [Pi.single_eq_of_ne h]; simp
  have hc : ∀ x : ℤ, casZ x = ((x / 2 * (x / 2 + 1) : ℝ) : ℂ) := fun x => by unfold casZ; push_cast; ring
  obtain ⟨U, hU⟩ : ∃ U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] Sp a, U = (toEuclideanLin V).isometryOfInner hin := ⟨_, rfl⟩
  have hU' : ∀ v, U v = toEuclideanLin V v := fun v => by rw [hU]; rfl
  replace hop : ∀ {B : Op a} {M : Matrix (Site a) (Site a) ℂ}, B * V = V * M → ∀ v, toEuclideanLin B (U v) = U (toEuclideanLin M v) := fun h v => by
    rw [hU', hU']; exact hop h v
  have hr : LinearMap.range U.toLinearMap = invariantSpace a := by
    rw [hU]
    ext ψ
    rw [mem_invariantSpace]
    constructor
    · rintro ⟨w, rfl⟩ k
      have : tot a k *ᵥ (V *ᵥ WithLp.ofLp w) = 0 := by rw [mulVec_mulVec, h2, zero_mulVec]
      exact congrArg (WithLp.toLp 2) this
    · intro h
      obtain ⟨w, hw⟩ := h3 (WithLp.ofLp ψ) fun k => congrArg WithLp.ofLp (h k)
      exact ⟨WithLp.toLp 2 w, (congrArg (WithLp.toLp 2) hw).symm⟩
  have h1 : ∀ p : Gs a, toEuclideanLin (pairCas a 1 2) (U (EuclideanSpace.single p 1)) = ((p.1.1 / 2 * (p.1.1 / 2 + 1) : ℝ) : ℂ) • U (EuclideanSpace.single p 1) := fun p => by
    refine (hop hK _).trans ?_
    rw [siteK, hd, map_smul, hc]
  have hT := fun v => hop hT' v
  refine ⟨U, w, ⟨hr, fun f v => ?_, fun t u => ?_⟩, hop hX, hop hW, hw⟩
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

end PairingMeasurements.StateSite
