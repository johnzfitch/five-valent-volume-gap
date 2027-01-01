/-
"The Other Conserved Quantity" (`conserved.tex`), the proof of Theorem 1.3: from joint eigenvectors in the invariant space to functions on the grid (`grid_map`).
-/
import ConservedQuantity.OrderScale
import ThreeSpin.Rank

namespace ConservedQuantity

open Matrix Finset VolumeGap

variable {a : Fin 5 → ℕ}

/-- The function on the grid of a vector of the invariant space: the scalar products, the eigenvectors of `8T` (after the phases `chi`) and of `𝒬`. -/
theorem grid_map (a : Fin 5 → ℕ) : ∃ G : EuclideanSpace ℂ (SpinIndex a) → ℤ × ℤ → ℂ, ∀ ψ ∈ invariantSpace a,
    (∀ φ ∈ invariantSpace a, ∑ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), (starRingEnd ℂ) (G ψ s) * G φ s = inner ℂ ψ φ) ∧
    (∀ t : ℂ, (8 : ℂ) • toEuclideanLin (opT a) ψ = t • ψ → ∀ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4),
      ∑ s' : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * (chi (a 0) s' * G ψ s') = t * (chi (a 0) s * G ψ s)) ∧
    ∀ x : ℂ, toEuclideanLin (calQ a) ψ = x • ψ → ∀ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), Middle.act (a 0) (a 1) (a 2) (a 3) (a 4) (G ψ) s = x * G ψ s := by
  classical
  obtain ⟨U, hr, -, -, hQ, hT⟩ := exists_links a
  have hex : ∀ ψ : EuclideanSpace ℂ (SpinIndex a), ∃ w, ψ ∈ invariantSpace a → U w = ψ := fun ψ => by
    by_cases h : ψ ∈ invariantSpace a
    · rw [← hr] at h; obtain ⟨w, hw⟩ := h; exact ⟨w, fun _ => hw⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose g hg using hex
  let G : EuclideanSpace ℂ (SpinIndex a) → ℤ × ℤ → ℂ := fun ψ r => if h : r ∈ gridSite (a 0) (a 1) (a 2) (a 3) (a 4) then g ψ ⟨r, h⟩ else 0
  have hG : ∀ ψ (s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4)), G ψ s = g ψ s := fun ψ s => dite_eq_left s.2
  refine ⟨G, fun ψ hψ => ⟨fun φ hφ => ?_, fun t ht s => ?_, fun x hx s => ?_⟩⟩
  · have e : inner ℂ ψ φ = inner ℂ (g ψ) (g φ) := by rw [← U.inner_map_map, hg ψ hψ, hg φ hφ]
    rw [e, PiLp.inner_apply]
    refine sum_congr rfl fun s _ => ?_
    rw [hG, hG, RCLike.inner_apply, mul_comm]
  · have ht' : U ((8 : ℂ) • toEuclideanLin ((skewK (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => Complex.I * (x : ℂ))) (g ψ)) = U (t • g ψ) := by
      rw [map_smul, map_smul, ← hT, hg ψ hψ]; exact ht
    have h1 := congrFun (congrArg WithLp.ofLp (U.injective ht')) s
    have h2 : (8 : ℂ) * ∑ s' : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), (Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ)) * g ψ s' = t * g ψ s := h1
    have h3 : ∀ s' : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * (chi (a 0) s' * G ψ s') =
        chi (a 0) s * (8 * ((Complex.I * (skewK (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ)) * g ψ s')) := fun s' => by
      have e := chi_skew (S := a 0) (a₂ := a 1) (a₃ := a 2) (a₄ := a 3) (a₅ := a 4) s s'
      have e2 : gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' = 2 * gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) s s' := by rw [ThreeSpin.gridMatrix_two]; rfl
      rw [e2, hG]
      push_cast
      linear_combination (2 * chi (a 0) s * g ψ s') * e - (2 * (gridMatrix 1 1 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * chi (a 0) s' * g ψ s') * chi_unit (S := a 0) s.1
    rw [sum_congr rfl fun s' _ => h3 s', ← mul_sum, ← mul_sum, h2, hG]; ring
  · have h0 : toEuclideanLin (calQ a) ψ = ((8 / scaleA a ^ 2 : ℝ) : ℂ) • toEuclideanLin (opQ a) ψ + ((shiftQ a : ℝ) : ℂ) • ψ := by
      rw [calQ_eq, map_add, map_smul, map_smul, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply]
    have hx' : U (((8 / scaleA a ^ 2 : ℝ) : ℂ) • toEuclideanLin ((linksQ (a 0) (a 1) (a 2) (a 3) (a 4)).map (fun x : ℝ => (x : ℂ))) (g ψ) + ((shiftQ a : ℝ) : ℂ) • g ψ) = U (x • g ψ) := by
      rw [map_add, map_smul, map_smul, map_smul, ← hQ, hg ψ hψ, ← h0]; exact hx
    have h1 := congrFun (congrArg WithLp.ofLp (U.injective hx')) s
    have h2 : ((8 / scaleA a ^ 2 : ℝ) : ℂ) * ∑ s' : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), (linksQ (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * g ψ s' + ((shiftQ a : ℝ) : ℂ) * g ψ s = x * g ψ s := h1
    unfold Middle.act
    simp only [hG]
    rw [← h2, show Middle.scA (a 1) (a 2) (a 3) (a 4) = scaleA a from rfl]
    unfold shiftQ
    push_cast; ring

/-- If a level of `8T` is simple on the grid, it is simple on the invariant space. -/
theorem inv_simple {t : ℂ} (h : ∀ u u' : gridSite (a 0) (a 1) (a 2) (a 3) (a 4) → ℂ, (∀ s, ∑ s', (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * u s' = t * u s) →
      (∀ s, ∑ s', (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * u' s' = t * u' s) → ∑ s, ‖u s‖ ^ 2 = 1 → ∑ s, ‖u' s‖ ^ 2 = 1 → ∑ s, (starRingEnd ℂ) (u s) * u' s ≠ 0)
    {ψ φ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) (hφ : φ ∈ invariantSpace a) (h1 : ‖ψ‖ = 1) (h2 : (8 : ℂ) • toEuclideanLin (opT a) ψ = t • ψ)
    (h3 : (8 : ℂ) • toEuclideanLin (opT a) φ = t • φ) : φ = (inner ℂ ψ φ) • ψ := by
  obtain ⟨G, hG⟩ := grid_map a
  by_contra hne
  set χ := φ - (inner ℂ ψ φ) • ψ with hχ
  have hχ0 : χ ≠ 0 := sub_ne_zero.2 hne
  have hχi : χ ∈ invariantSpace a := Submodule.sub_mem _ hφ (Submodule.smul_mem _ _ hψ)
  have hχn : ‖χ‖ ≠ 0 := norm_ne_zero_iff.2 hχ0
  have hχt : (8 : ℂ) • toEuclideanLin (opT a) χ = t • χ := by
    rw [hχ, map_sub, map_smul, smul_sub, smul_comm (8 : ℂ), h2, h3, smul_sub, smul_comm t]
  have horth : inner ℂ ψ χ = 0 := by rw [hχ, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, h1]; simp
  have hun : ∀ θ ∈ invariantSpace a, ∑ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), ‖chi (a 0) s * G θ s‖ ^ 2 = ‖θ‖ ^ 2 := fun θ hθ => by
    have e := (hG θ hθ).1 θ hθ
    rw [inner_self_eq_norm_sq_to_K] at e
    have e2 : ∀ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), ((‖chi (a 0) s * G θ s‖ ^ 2 : ℝ) : ℂ) = (starRingEnd ℂ) (G θ s) * G θ s := fun s => by
      have e3 : (starRingEnd ℂ) (chi (a 0) s) * chi (a 0) s = 1 := chi_unit _
      push_cast
      rw [← Complex.conj_mul', map_mul]
      linear_combination ((starRingEnd ℂ) (G θ s) * G θ s) * e3
    have e4 : ((∑ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), ‖chi (a 0) s * G θ s‖ ^ 2 : ℝ) : ℂ) = ((‖θ‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, sum_congr rfl fun s _ => e2 s, e]; push_cast; rfl
    exact_mod_cast e4
  refine h (fun s => chi (a 0) s * G ψ s) (fun s => ((‖χ‖⁻¹ : ℝ) : ℂ) * (chi (a 0) s * G χ s)) ((hG ψ hψ).2.1 t h2) (fun s => ?_) (by rw [hun ψ hψ, h1, one_pow]) ?_ ?_
  · have := (hG χ hχi).2.1 t hχt s
    rw [mul_left_comm, ← this, mul_sum]
    exact sum_congr rfl fun s' _ => by ring
  · simp only [norm_mul, mul_pow, Complex.norm_real] at hun ⊢
    rw [← mul_sum, hun χ hχi, norm_inv, norm_norm, ← mul_pow, inv_mul_cancel₀ hχn, one_pow]
  · have e := (hG ψ hψ).1 χ hχi
    rw [horth] at e
    have e2 : ∀ s : gridSite (a 0) (a 1) (a 2) (a 3) (a 4), (starRingEnd ℂ) (chi (a 0) s * G ψ s) * (((‖χ‖⁻¹ : ℝ) : ℂ) * (chi (a 0) s * G χ s)) = ((‖χ‖⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (G ψ s) * G χ s) := fun s => by
      have e3 : (starRingEnd ℂ) (chi (a 0) s) * chi (a 0) s = 1 := chi_unit _
      rw [map_mul]
      linear_combination (((‖χ‖⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (G ψ s) * G χ s)) * e3
    rw [sum_congr rfl fun s _ => e2 s, ← mul_sum, e, mul_zero]

end ConservedQuantity
