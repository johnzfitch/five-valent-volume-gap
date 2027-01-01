/-
"The Other Conserved Quantity" (`conserved.tex`), Corollary 6.1, the limits `U(l)²`, part 4: a state at the level `± i` is a unit vector on the grid at the level `i`, and
the probability of `l₂₃ = l` is the mass of a column.
-/
import ConservedQuantity.ShareWave
import ConservedQuantity.MeanDefs
import ThreePairings.WaveIso

namespace ConservedQuantity.Share

open Matrix VolumeGap PairingMeasurements ThreePairings ThreePairings.Word ThreePairings.Wave TwoReflections Finset

lemma bigL_eq (b : ℕ) : bigL 0 b = Real.log (b + 1) := by
  have h := second_eq b
  unfold bigL bigM
  simp only [Pi.zero_apply, add_zero]
  rw [h]

lemma norm_ung (a : Fin 5 → ℕ) (u : Gs a → ℂ) (s : Gs a) : ‖ung a u s‖ = ‖u s‖ := by
  have h := chi_unit (S := a 0) s.1
  have h1 : ‖ConservedQuantity.chi (a 0) s‖ = 1 := by
    have h2 := congrArg norm h
    rw [norm_mul, norm_star, norm_one] at h2
    nlinarith [norm_nonneg (ConservedQuantity.chi (a 0) s)]
  change ‖star (ConservedQuantity.chi (a 0) s) * u s‖ = _
  rw [norm_mul, norm_star, h1, one_mul]

/-- A state is a function on the grid with the same level and with the shares as column masses. -/
lemma eigen_grid {a : Fin 5 → ℕ} {t : ℝ} {ψ : EuclideanSpace ℂ (SpinIndex a)} (h : IsUnitEigen a t ψ) : ∃ u : Gs a → ℂ,
    (∀ s, ∑ s', (gridMatrix 2 2 (a 0) (a 1) (a 2) (a 3) (a 4) s s' : ℂ) * u s' = (t : ℂ) * u s) ∧ ∑ s, ‖u s‖ ^ 2 = 1 ∧
      ∀ f : ℝ → ℂ, ‖toEuclideanLin (pairFun a 1 2 f) ψ‖ ^ 2 = ∑ s : Gs a, ‖f ((s.1.1 : ℝ) / 2)‖ ^ 2 * ‖u s‖ ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨U, hU⟩ := grid_iso a
  rw [← hU.range] at h1
  obtain ⟨v, rfl⟩ := h1
  have hv : ung a (fun s => ConservedQuantity.chi (a 0) s * v s) = v := by
    ext s
    change star (ConservedQuantity.chi (a 0) s) * (ConservedQuantity.chi (a 0) s * v s) = v s
    rw [← mul_assoc, chi_unit, one_mul]
  have hvn : ∀ s : Gs a, ‖ConservedQuantity.chi (a 0) s * v s‖ = ‖v s‖ := fun s => by
    have h5 := norm_ung a (fun s : Gs a => ConservedQuantity.chi (a 0) s * v s) s
    rw [hv] at h5
    exact h5.symm
  refine ⟨fun s => ConservedQuantity.chi (a 0) s * v s, (hU.eigen _ _).2 (by rw [hv]; exact h3), ?_, fun f => ?_⟩
  · have h4 : ‖v‖ ^ 2 = 1 := by rw [← U.norm_map v]; change ‖U.toLinearMap v‖ ^ 2 = 1; rw [h2, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h4
    rw [← h4]
    exact sum_congr rfl fun s _ => by rw [hvn]
  · have h5 := hU.pair f v
    change ‖toEuclideanLin (pairFun a 1 2 f) (U v)‖ ^ 2 = _
    rw [h5, U.norm_map, EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun s _ => ?_
    change ‖f _ * v s‖ ^ 2 = _
    rw [norm_mul, mul_pow, hvn]

/-- **The shares on the grid.** -/
theorem state_grid {S b i : ℕ} (hS : 0 < S) {ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))} (h : IsState S 0 b i ψ) : ∃ u : gridSite S b b b b → ℂ,
    (∀ s, ∑ s', (gridMatrix 2 2 S b b b b s s' : ℂ) * u s' = (HalfStrip.level (gridMatrix 2 2 S b b b b) i : ℂ) * u s) ∧ ∑ s, ‖u s‖ ^ 2 = 1 ∧
      ∀ l, pairShare S b l ψ = 2 * Real.log (b + 1) * ∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖u s‖ ^ 2 else 0 := by
  have key : ∀ u : gridSite S b b b b → ℂ, (∀ f : ℝ → ℂ, ‖toEuclideanLin (pairFun (spins S 0 b) 1 2 f) ψ‖ ^ 2 = ∑ s : gridSite S b b b b, ‖f ((s.1.1 : ℝ) / 2)‖ ^ 2 * ‖u s‖ ^ 2) →
      ∀ l, pairShare S b l ψ = 2 * Real.log (b + 1) * ∑ s : gridSite S b b b b, if s.1.1 = 2 * l then ‖u s‖ ^ 2 else 0 := fun u hu l => by
    unfold pairShare act
    rw [bigL_eq, hu]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    have e : ((s.1.1 : ℝ) / 2 = l) ↔ s.1.1 = 2 * l := by
      rw [div_eq_iff two_ne_zero]
      constructor
      · intro h; have h' : (s.1.1 : ℝ) = ((2 * l : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast h'
      · intro h; rw [h]; push_cast; ring
    by_cases h1 : s.1.1 = 2 * l
    · rw [ite_eq_left (e.2 h1), ite_eq_left h1]; simp
    · rw [ite_eq_right (fun h => h1 (e.1 h)), ite_eq_right h1]; simp
  rcases h with h | h
  · obtain ⟨u, h1, h2, h3⟩ := eigen_grid h
    exact ⟨u, h1, h2, key u h3⟩
  · obtain ⟨u, h1, h2, h3⟩ := eigen_grid h
    have hn : ∀ s : gridSite S b b b b, ‖(-1 : ℂ) ^ Mode.dia S s * u s‖ = ‖u s‖ := fun s => by simp
    refine ⟨fun s => (-1) ^ Mode.dia S s * u s, Count.flip_eigen hS (u := u) fun s => ?_, ?_, key _ fun f => ?_⟩
    · refine (h1 s).trans ?_
      push_cast; rfl
    · simp only [hn]; exact h2
    · simp only [hn]; exact h3 f

end ConservedQuantity.Share
