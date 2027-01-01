/-
Proposition 4.1 of "The Other Conserved Quantity": the isometry onto the invariant space (`exists_links_basis`).
-/
import ConservedQuantity.LinksGauge
import ConservedQuantity.SmallQ
import ConservedQuantity.Finite

namespace ConservedQuantity

open Matrix Finset VolumeGap Racah

theorem exists_links_basis (a : Fin 5 → ℕ) :
    ∃ V : Matrix (SpinIndex a) (Site a) ℂ, Vᴴ * V = 1 ∧ (∀ k, tot a k * V = 0) ∧
      (∀ φ, (∀ k, tot a k *ᵥ φ = 0) → ∃ w, φ = V *ᵥ w) ∧
      pairCas a 1 2 * V = V * siteK a ∧ pairCas a 3 4 * V = V * siteL a ∧
      opQ a * V = V * (linksQ (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ)) ∧
      opT a * V = V * (skewK (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => Complex.I * (x : ℂ)) := by
  obtain ⟨E, m, n, ε, q, h1, h2, h3, h4, hm, hn, s1, s2, hK, hL, hQ, hq, D1, D2, hherm, h0⟩ := exists_small_Q a
  obtain ⟨θ, hθ, g1, g2⟩ := exists_phases_Q hq hm hn s1 s2 D1 D2 hherm h0
  have hu : (diagonal θ)ᴴ * diagonal θ = 1 := by
    rw [diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
    exact congrArg diagonal (funext hθ)
  have hu' : diagonal θ * (diagonal θ)ᴴ = 1 := mul_eq_one_comm.1 hu
  have hmove : ∀ {B : Op a} {M N : Matrix (Site a) (Site a) ℂ}, B * E = E * M → (diagonal θ)ᴴ * M * diagonal θ = N →
      B * (E * diagonal θ) = E * diagonal θ * N := by
    intro B M N h5 h6
    rw [← h6, ← Matrix.mul_assoc, h5, Matrix.mul_assoc E (diagonal θ), ← Matrix.mul_assoc (diagonal θ),
      ← Matrix.mul_assoc (diagonal θ), hu', Matrix.one_mul, Matrix.mul_assoc]
  have hdiag : ∀ d : Site a → ℂ, (diagonal θ)ᴴ * diagonal d * diagonal θ = diagonal d := by
    intro d
    rw [Matrix.mul_assoc, (commute_diagonal d θ).eq, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have h4' : opT a * E = E * ((1 / 4 : ℂ) • smallOp 1 1 m n) := by
    have h5 : (Complex.I • normalForm 1 1 a) * E = E * smallOp 1 1 m n := h4 1 1
    have h6 : Complex.I • normalForm 1 1 a = (4 : ℂ) • opT a := by
      rw [normalForm_eq]; simp only [Complex.ofReal_one, one_smul]; rfl
    rw [Matrix.mul_smul, ← h5, h6, Matrix.smul_mul, smul_smul]
    norm_num
  refine ⟨E * diagonal θ, ?_, fun k => ?_, fun ψ hψ => ⟨(diagonal θ)ᴴ *ᵥ (Eᴴ *ᵥ ψ), ?_⟩, hmove hK (hdiag _),
    hmove hL (hdiag _), hmove hQ ?_, hmove h4' ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, h1, Matrix.one_mul, hu]
  · rw [← Matrix.mul_assoc, h2, Matrix.zero_mul]
  · rw [mulVec_mulVec, Matrix.mul_assoc, hu', Matrix.mul_one]
    exact h3 ψ hψ
  · ext p r
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul]
    exact g1 p r
  · ext p r
    rw [diagonal_conjTranspose, mul_diagonal, diagonal_mul, Matrix.smul_apply, smul_eq_mul]
    have h5 := g2 p r
    change star (θ p) * (1 / 4 * smallOp 1 1 m n p r) * θ r = Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) p r : ℂ)
    linear_combination 1 / 4 * h5

theorem exists_links (a : Fin 5 → ℕ) :
    ∃ U : EuclideanSpace ℂ (gridSite (a 0) (a 1) (a 2) (a 3) (a 4)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a),
      LinearMap.range U.toLinearMap = invariantSpace a ∧
      (∀ p, toEuclideanLin (pairCas a 1 2) (U (EuclideanSpace.single p 1)) =
        ((p.1.1 / 2 * (p.1.1 / 2 + 1) : ℝ) : ℂ) • U (EuclideanSpace.single p 1)) ∧
      (∀ p, toEuclideanLin (pairCas a 3 4) (U (EuclideanSpace.single p 1)) =
        ((p.1.2 / 2 * (p.1.2 / 2 + 1) : ℝ) : ℂ) • U (EuclideanSpace.single p 1)) ∧
      (∀ v, toEuclideanLin (opQ a) (U v) =
        U (toEuclideanLin ((linksQ (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ))) v)) ∧
      ∀ v, toEuclideanLin (opT a) (U v) =
        U (toEuclideanLin ((skewK (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => Complex.I * (x : ℂ))) v) := by
  obtain ⟨V, h1, h2, h3, hK, hL, hQ, hT⟩ := exists_links_basis a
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
  refine ⟨(toEuclideanLin V).isometryOfInner hin, ?_, fun p => ?_, fun p => ?_, hop hQ, hop hT⟩
  · ext ψ
    rw [mem_invariantSpace]
    constructor
    · rintro ⟨w, rfl⟩ k
      have : tot a k *ᵥ (V *ᵥ WithLp.ofLp w) = 0 := by rw [mulVec_mulVec, h2, zero_mulVec]
      exact congrArg (WithLp.toLp 2) this
    · intro h
      obtain ⟨w, hw⟩ := h3 (WithLp.ofLp ψ) fun k => congrArg WithLp.ofLp (h k)
      exact ⟨WithLp.toLp 2 w, (congrArg (WithLp.toLp 2) hw).symm⟩
  · refine (hop hK _).trans ?_
    rw [siteK, hd, map_smul, hc]; rfl
  · refine (hop hL _).trans ?_
    rw [siteL, hd, map_smul, hc]; rfl

end ConservedQuantity
