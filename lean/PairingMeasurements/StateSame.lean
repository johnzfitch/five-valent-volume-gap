/-
"What the Three Pairings Measure" (`digammas.tex`), the proposition on the same projections: in every sector the eigenvectors of two of the operators `D_i` at the level with the same index agree in
the limit, up to a phase (`same_levels`).
-/
import PairingMeasurements.StateBox
import PairingMeasurements.StateMove

namespace PairingMeasurements.StateSite

open Matrix Finset Module VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.Spec
open PairingMeasurements.StateTurn PairingMeasurements.JointP

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- Two unit vectors near one direction are near each other. -/
lemma ang_two {ε : ℝ} (hε : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {A φ ψ : V}, 0 < ‖A‖ → ‖φ‖ = 1 → ‖ψ‖ = 1 → 1 - δ ≤ ang A φ → 1 - δ ≤ ang A ψ → 1 - ε < ‖inner ℂ φ ψ‖ ^ 2 := by
  obtain ⟨e, he⟩ : ∃ e, e = min ε 1 := ⟨_, rfl⟩
  have e0 : 0 < e := by rw [he]; positivity
  have e1 : e ≤ 1 := by rw [he]; exact min_le_right _ _
  have e2 : e ≤ ε := by rw [he]; exact min_le_left _ _
  refine ⟨(e / 8) ^ 2 / 2, by positivity, fun {V _ _ A φ ψ} hA hφ hψ h1 h2 => ?_⟩
  have hd : (e / 8) ^ 2 / 2 ≤ e / 128 := by nlinarith
  have h3 := ang_sq hφ hA (by linarith) h1
  have h4 := ang_proj ψ hφ hA (by rw [hψ]; exact one_pos) h3
  rw [show 2 * ((e / 8) ^ 2 / 2) = (e / 8) ^ 2 by ring, Real.sqrt_sq (by positivity)] at h4
  have h5 := (abs_le.1 h4).1
  have h6 : ang φ ψ = ‖inner ℂ φ ψ‖ := by unfold ang; rw [hφ, hψ, mul_one, div_one]
  rw [h6] at h5
  generalize ‖inner ℂ φ ψ‖ = x at *
  nlinarith

/-- The two projections at the level `s`. -/
def Same (S : ℕ) (d : Fin 4 → ℕ) (H : ℤ) (s : ℕ) (k k' : Fin 3) : Prop := ∀ ε : ℝ, 0 < ε →
    ∀ᶠ b in atTop, ∀ φ ∈ sectorSpace (spins S d b) H, ∀ φ' ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → ‖φ'‖ = 1 →
      act (opD (spins S d b) (bigL d b) k) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
      act (opD (spins S d b) (bigL d b) k') φ' = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k')) (sectorSpace (spins S d b) H) s : ℂ) • φ' →
        1 - ε < ‖inner ℂ φ φ'‖ ^ 2

/-- The level of `D₀` is simple. -/
theorem same_zero (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (s : ℕ) : Same S d H s 0 0 := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := ang_two hε
  filter_upwards [first_vectors hd hH s hδ] with b ⟨⟨m⟩, hb⟩ φ hφ φ' hφ' n1 n2 e1 e2
  obtain ⟨h0, h1⟩ := hb m
  exact h h0 n1 n2 (h1 φ hφ n1 e1) (h1 φ' hφ' n2 e2)

/-- The pairings with the common pair `(1, 2)`. -/
theorem same_one (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (s : ℕ) : Same S d H s 0 1 := fun ε hε => by
  obtain ⟨δ, hδ, h⟩ := ang_two hε
  have hLL : ∀ b, bigL (d ∘ Equiv.swap 0 1) b = bigL d b := fun b => congrArg Real.log (bigM_comp d _ b)
  filter_upwards [first_vectors hd hH s hδ, first_vectors (even_comp (Equiv.swap 0 1) hd) hH s hδ] with b ⟨⟨m⟩, hb⟩ ⟨⟨m'⟩, hb'⟩ φ hφ φ' hφ' n1 n2 e1 e2
  obtain ⟨h0, h1⟩ := hb m
  obtain ⟨h0', h1'⟩ := hb' m'
  refine h h0 n1 n2 (h1 φ hφ n1 e1) ?_
  obtain ⟨U, hU, hUD, hlink⟩ : ∃ U, Carry (spins S d b) (spins S (d ∘ Equiv.swap 0 1) b) 1 2 1 U ∧
      (∀ (L : ℝ) v, toEuclideanLin (opD (spins S (d ∘ Equiv.swap 0 1) b) L 0) (U v) = U (toEuclideanLin (opD (spins S d b) L 1) v)) ∧ ∀ (l c : ℝ) (v w : EuclideanSpace ℂ (SpinIndex (spins S d b))), 0 ≤ l → w ∈ invariantSpace (spins S d b) →
      pairCas (spins S d b) 1 2 *ᵥ v.ofLp = ((l * (l + 1) : ℝ) : ℂ) • v.ofLp → pairCas (spins S d b) 1 2 *ᵥ w.ofLp = (((l + 1) * (l + 1 + 1) : ℝ) : ℂ) • w.ofLp → pairCas (spins S d b) 0 4 *ᵥ w.ofLp = (c : ℂ) • w.ofLp →
        star v.ofLp ⬝ᵥ w.ofLp = 0 → star (U v).ofLp ⬝ᵥ (pairCas (spins S (d ∘ Equiv.swap 0 1) b) 2 3 *ᵥ (U w).ofLp) = star v.ofLp ⬝ᵥ (pairCas (spins S d b) 2 3 *ᵥ w.ofLp) := by
    rw [spins_comp]; exact exists_swp_D _
  have hUm : U φ' ∈ sectorSpace (spins S (d ∘ Equiv.swap 0 1) b) H := by
    obtain ⟨k1, k2⟩ := mem_sector.1 hφ'
    exact mem_sector.2 ⟨hU.inv _ k1, (hU.sec _ φ').trans (congrArg U k2)⟩
  have hlow := ex_lowest (S := S) (d := d) (d' := d ∘ Equiv.swap 0 1) (k := 1) (b := b) (by rw [spins_comp]; exact exists_ex_one _) (by
    have h2 := exists_ex_one (spins S (d ∘ Equiv.swap 0 1) b)
    rwa [← spins_back (Equiv.swap 0 1) (by decide)] at h2) (bigL d b) H s
  have h2 := h1' (U φ') hUm ((hU.norm φ').trans n2) (by
    rw [hLL, ← hlow]
    refine (hUD _ φ').trans ?_
    exact (congrArg U e2).trans (map_smul _ _ _))
  obtain ⟨s1, s2, -, -⟩ : (dat _ _ _ _ m'.F).n = (dat _ _ _ _ m.F).n ∧ (dat _ _ _ _ m'.F).al = (dat _ _ _ _ m.F).al ∧ (dat _ _ _ _ m'.F).C - (dat _ _ _ _ m'.F).A = (dat _ _ _ _ m.F).C - (dat _ _ _ _ m.F).A ∧
      (dat _ _ _ _ m'.F).be = -(dat _ _ _ _ m.F).be := dat_swap m.F m'.F
  have hF := m.he
  have hF' : Frame (spins S (d ∘ Equiv.swap 0 1) b) (yy d b H) (pairCas _ 1 2) (pairCas _ 2 3) (dat _ _ _ _ m'.F) m'.e := m'.he
  -- the exchange carries one sine into the other one
  have key : ∃ u : ℂ, ‖u‖ = 1 ∧ U (sinePhys m s) = u • sinePhys m' s := by
    unfold sinePhys
    rw [hLL]
    generalize dat _ _ _ _ m.F = D at *
    generalize dat _ _ _ _ m'.F = D' at *
    obtain ⟨u, hu, hue⟩ := carry_basis (by decide) hU hF hF' s1 s2 (fun j hj => hlink (D.ell j) (rcas (yy d b H)) _ _ (D.ell_nonneg j) (by rw [mem_invariantSpace]; exact fun k => congrArg (WithLp.toLp 2) (hF.inv _ hj k))
      (hF.diag j (by omega)) (by have := hF.diag (j + 1) hj; rw [D.ell_succ] at this; exact this) (hF.sec _ hj) ((hF.orth j (by omega) (j + 1) hj).trans (ite_eq_right (by omega))))
    refine ⟨u, hu, ?_⟩
    have v1 : ∀ {a : Fin 5 → ℕ} (D : Dat) (e : ℕ → SpinIndex a → ℂ) (f : ℕ → ℂ), SectorRow.vec D e f = ∑ i ∈ range D.n, f i • WithLp.toLp 2 (e i) := fun D e f => by
      refine (WithLp.ofLp_injective 2) ?_
      unfold SectorRow.vec
      rw [WithLp.ofLp_sum]; rfl
    rw [v1, v1, map_sum, smul_sum, s1]
    refine sum_congr rfl fun i hi => ?_
    rw [map_smul, hue i (mem_range.1 hi), smul_comm]
  obtain ⟨u, hu, hue⟩ := key
  have hin : ∀ v w, (inner ℂ (U v) (U w) : ℂ) = inner ℂ v w := fun v w => (⟨U, hU.norm⟩ : EuclideanSpace ℂ (SpinIndex (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S (d ∘ Equiv.swap 0 1) b))).inner_map_map v w
  have h3 : ang (sinePhys m s) φ' = ang (sinePhys m' s) (U φ') := by
    unfold ang
    rw [← hin, ← hU.norm (sinePhys m s), ← hU.norm φ', hue, inner_smul_left, norm_mul, norm_smul, RCLike.norm_conj, hu, one_mul, one_mul]
  rw [h3]; exact h2

/-- The pairings with the common pair `(2, 3)`. -/
theorem same_two (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (s : ℕ) : Same S d H s 0 2 := fun ε hε => by
  have hLL : ∀ b, bigL (d ∘ Equiv.swap 0 2) b = bigL d b := fun b => congrArg Real.log (bigM_comp d _ b)
  filter_upwards [same_one (even_comp (Equiv.swap 0 2) hd) hH s ε hε] with b hb φ hφ φ' hφ' n1 n2 e1 e2
  obtain ⟨U, hU⟩ : ∃ U, Rev (spins S d b) (spins S (d ∘ Equiv.swap 0 2) b) U := by rw [spins_comp]; exact exists_rev_D _
  obtain ⟨U', hU'⟩ : ∃ U, Rev (spins S (d ∘ Equiv.swap 0 2) b) (spins S d b) U := by
    have h2 := exists_rev_D (spins S (d ∘ Equiv.swap 0 2) b)
    rwa [← spins_back (Equiv.swap 0 2) (by decide)] at h2
  have hin : ∀ v w, (inner ℂ (U v) (U w) : ℂ) = inner ℂ v w := fun v w => (⟨U, hU.norm⟩ : EuclideanSpace ℂ (SpinIndex (spins S d b)) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S (d ∘ Equiv.swap 0 2) b))).inner_map_map v w
  rw [hLL] at hb
  have h := hb (U φ) (hU.mem H φ hφ) (U φ') (hU.mem H φ' hφ') ((hU.norm φ).trans n1) ((hU.norm φ').trans n2)
    (by rw [low_move hU.norm (hU.mem H) (hU.zero (bigL d b)) hU'.norm (hU'.mem H) s]; exact (hU.zero _ φ).trans ((congrArg U e1).trans (map_smul _ _ _)))
    (by rw [low_move hU.norm (hU.mem H) (hU.two (bigL d b)) hU'.norm (hU'.mem H) s]; exact (hU.two _ φ').trans ((congrArg U e2).trans (map_smul _ _ _)))
  rwa [hin] at h

/-- **The same projections**: in every sector the eigenvectors of two of the operators `D_i` at the level with the same index agree in the limit, up to a phase. For `k = k'` it says that the level
is simple for large spins. -/
theorem same_levels (_hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k k' : Fin 3) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ φ ∈ sectorSpace (spins S d b) H, ∀ φ' ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → ‖φ'‖ = 1 →
      act (opD (spins S d b) (bigL d b) k) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
      act (opD (spins S d b) (bigL d b) k') φ' = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k')) (sectorSpace (spins S d b) H) s : ℂ) • φ' →
        1 - ε < ‖inner ℂ φ φ'‖ ^ 2 := by
  have h0 : ∀ k : Fin 3, Same S d H s 0 k := fun k => by
    match k with
    | 0 => exact same_zero hd hH s
    | 1 => exact same_one hd hH s
    | 2 => exact same_two hd hH s
  obtain ⟨δ, hδ, h⟩ := ang_two hε
  filter_upwards [h0 k δ hδ, h0 k' δ hδ, sector_dim hd hH (s + 1)] with b h1 h2 hdim φ hφ φ' hφ' n1 n2 e1 e2
  obtain ⟨f, f1, f2⟩ := low_basis (A := toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (W := sectorSpace (spins S d b) H) (Matrix.isSymmetric_toEuclideanLin_iff.2 (Ordered.opD_herm _ _ 0)) fun v hv => D_mem (bigL d b) 0 hv
  obtain ⟨g1, g2⟩ := f2 ⟨s, hdim⟩
  have g3 := f1.1 ⟨s, hdim⟩
  generalize f ⟨s, hdim⟩ = χ at *
  have key : ∀ v : EuclideanSpace ℂ (SpinIndex (spins S d b)), ‖v‖ = 1 → 1 - δ < ‖inner ℂ χ v‖ ^ 2 → 1 - δ ≤ ang χ v := fun v hv h => by
    have h3 : ang χ v = ‖inner ℂ χ v‖ := by unfold ang; rw [g3, hv, mul_one, div_one]
    obtain ⟨h4, h5⟩ := ang_bounds χ v
    rw [h3] at h4 h5 ⊢
    nlinarith
  exact h (by rw [g3]; exact one_pos) n1 n2 (key φ n1 (h1 χ g1 φ hφ g3 n1 g2 e1)) (key φ' n2 (h2 χ g1 φ' hφ' g3 n2 g2 e2))

end PairingMeasurements.StateSite
