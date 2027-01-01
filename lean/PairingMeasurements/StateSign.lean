/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the basis of a sector is real up to one phase in the basis of the grid (`real_basis`).
-/
import PairingMeasurements.StateComp

namespace PairingMeasurements.StateSite

open Matrix Finset VolumeGap ConservedQuantity ThreePairings.Wave PairingMeasurements.State Form SectorRow Radial

variable {a : Fin 5 → ℕ} {y : ℕ} {D : Dat} {e : ℕ → SpinIndex a → ℂ}

/-- A vector of the basis of a sector. -/
noncomputable def eb (e : ℕ → SpinIndex a → ℂ) (i : ℕ) : EuclideanSpace ℂ (SpinIndex a) := WithLp.toLp 2 (e i)

lemma co_inner (v : EuclideanSpace ℂ (SpinIndex a)) (i : ℕ) : co e v i = inner ℂ (eb e i) v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

/-- The complex conjugate of a function on the grid. -/
noncomputable def cj (v : EuclideanSpace ℂ (Gs a)) : EuclideanSpace ℂ (Gs a) := WithLp.toLp 2 fun p => star (v p)

lemma inner_grid (v w : EuclideanSpace ℂ (Gs a)) : inner ℂ v w = ∑ p, star (v p) * w p := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]; rfl

lemma inner_cj (v w : EuclideanSpace ℂ (Gs a)) : inner ℂ (cj v) (cj w) = star (inner ℂ v w) := by
  rw [inner_grid, inner_grid, star_sum]
  exact sum_congr rfl fun p _ => by rw [star_mul']; rfl

lemma eb_mem {Y : Op a} (h : Frame a y (pairCas a 1 2) Y D e) {i : ℕ} (hi : i < D.n) : eb e i ∈ secSp a y := by
  rw [mem_secSp]; exact ⟨h.inv i hi, h.sec i hi⟩

lemma secSp_inv {v : EuclideanSpace ℂ (SpinIndex a)} {z : ℝ} (hv : v ∈ secSp a z) : v ∈ invariantSpace a := (Submodule.mem_inf.1 hv).1

section Real

variable {U : EuclideanSpace ℂ (Gs a) →ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex a)} {w : Matrix (Gs a) (Gs a) ℂ}

/-- An eigenvector of the pair `(1, 2)` lives on one row. -/
lemma row_support (hU : IsIso a U) {v : EuclideanSpace ℂ (Gs a)} {l : ℝ} (hl : 0 ≤ l) (hv : toEuclideanLin (pairCas a 1 2) (U v) = ((l * (l + 1) : ℝ) : ℂ) • U v) {p : Gs a} (hp : v p ≠ 0) :
    (p.1.1 : ℝ) = 2 * l := by
  have h1 := hU.pair (fun l => l * (l + 1)) v
  rw [pairFun_cas a (by decide : (1 : Fin 5) ≠ 2), hv, ← map_smul] at h1
  have h2 := congrFun (congrArg WithLp.ofLp (U.injective h1)) p
  change ((l * (l + 1) : ℝ) : ℂ) * v p = ((((p.1.1 : ℝ) / 2 : ℝ) : ℂ) * (((p.1.1 : ℝ) / 2 : ℝ) + 1)) * v p at h2
  have h3 : l * (l + 1) = (p.1.1 : ℝ) / 2 * ((p.1.1 : ℝ) / 2 + 1) := Complex.ofReal_injective ((mul_right_cancel₀ hp h2).trans (by push_cast; ring))
  have h4 : (0 : ℝ) ≤ p.1.1 := by have := mem_gridSite.1 p.2; exact_mod_cast (show (0 : ℤ) ≤ p.1.1 by omega)
  have h5 : (l - (p.1.1 : ℝ) / 2) * (l + (p.1.1 : ℝ) / 2 + 1) = 0 := by linear_combination h3
  rcases mul_eq_zero.1 h5 with h6 | h6 <;> linarith

/-- The other way round. -/
lemma row_eigen (hU : IsIso a U) {v : EuclideanSpace ℂ (Gs a)} {l : ℝ} (hv : ∀ p : Gs a, v p ≠ 0 → (p.1.1 : ℝ) = 2 * l) :
    toEuclideanLin (pairCas a 1 2) (U v) = ((l * (l + 1) : ℝ) : ℂ) • U v := by
  have h1 := hU.pair (fun l => l * (l + 1)) v
  rw [pairFun_cas a (by decide : (1 : Fin 5) ≠ 2)] at h1
  rw [h1, ← map_smul]
  congr 1
  ext p
  change ((((p.1.1 : ℝ) / 2 : ℝ) : ℂ) * (((p.1.1 : ℝ) / 2 : ℝ) + 1)) * v p = ((l * (l + 1) : ℝ) : ℂ) * v p
  by_cases h : v p = 0
  · rw [h, mul_zero, mul_zero]
  · rw [hv p h]; push_cast; ring

/-- **The basis of a sector is real up to one phase.** The vector `v i` is the function on the grid of the basis vector `i`. -/
theorem real_basis (hU : IsIso a U) (hX : ∀ v, toEuclideanLin (pairCas a 0 4) (U v) = U (toEuclideanLin (of fun p r : Gs a => (xm a p.1 r.1 : ℂ)) v))
    (hW : ∀ v, toEuclideanLin (pairCas a 2 3) (U v) = U (toEuclideanLin w v)) (hw : ∀ p r : Gs a, r.1.1 = p.1.1 + 2 → w p r = (wm a p.1 r.1 : ℂ))
    (h : Frame a y (pairCas a 1 2) (pairCas a 2 3) D e) : ∃ (v : ℕ → EuclideanSpace ℂ (Gs a)) (ω : ℂ), (∀ i < D.n, U (v i) = eb e i) ∧ (∀ i < D.n, ∀ p : Gs a, v i p ≠ 0 → (p.1.1 : ℝ) = 2 * D.ell i) ∧
      ∀ i < D.n, cj (v i) = ω • v i := by
  have h0 : ∀ i, ∃ v, i < D.n → U v = eb e i := fun i => by
    by_cases hi : i < D.n
    · have h1 := secSp_inv (eb_mem h hi)
      rw [← hU.range] at h1
      obtain ⟨v, hv⟩ := h1
      exact ⟨v, fun _ => hv⟩
    · exact ⟨0, fun h' => absurd h' hi⟩
  choose v hv using h0
  have hsup : ∀ i < D.n, ∀ p : Gs a, v i p ≠ 0 → (p.1.1 : ℝ) = 2 * D.ell i := fun i hi p hp =>
    row_support hU (D.ell_nonneg i) (by rw [hv i hi]; exact congrArg (WithLp.toLp 2) (h.diag i hi)) hp
  have hell : ∀ i j, D.ell j = D.ell i → j = i := fun i j hij => by
    unfold Dat.ell at hij; exact_mod_cast (add_left_cancel hij)
  have hvn : ∀ i < D.n, inner ℂ (v i) (v i) = (1 : ℂ) := fun i hi => by
    rw [← U.inner_map_map, hv i hi, ← co_inner]
    exact (h.orth i hi i hi).trans (ite_eq_left rfl)
  -- the conjugate of a basis vector
  have hc : ∀ i < D.n, cj (v i) = inner ℂ (v i) (cj (v i)) • v i := fun i hi => by
    refine U.injective ?_
    have m1 : U (cj (v i)) ∈ secSp a y := by
      rw [mem_secSp]
      refine ⟨fun k => ?_, ?_⟩
      · have h1 := mem_invariantSpace.1 (hU.mem (cj (v i))) k
        exact congrArg WithLp.ofLp h1
      · have h1 : toEuclideanLin (pairCas a 0 4) (U (v i)) = ((rcas y : ℝ) : ℂ) • U (v i) := by rw [hv i hi]; exact congrArg (WithLp.toLp 2) (h.sec i hi)
        rw [hX, ← map_smul] at h1
        have h2 := U.injective h1
        have h3 : toEuclideanLin (pairCas a 0 4) (U (cj (v i))) = ((rcas y : ℝ) : ℂ) • U (cj (v i)) := by
          rw [hX, ← map_smul]
          congr 1
          ext p
          have h4 := congrArg star (congrFun (congrArg WithLp.ofLp h2) p)
          change star (∑ r : Gs a, (xm a p.1 r.1 : ℂ) * v i r) = star (((rcas y : ℝ) : ℂ) * v i p) at h4
          change ∑ r : Gs a, (xm a p.1 r.1 : ℂ) * star (v i r) = ((rcas y : ℝ) : ℂ) * star (v i p)
          rw [star_sum, star_mul', Complex.star_def, Complex.conj_ofReal] at h4
          rw [Complex.star_def, ← h4]
          exact sum_congr rfl fun r _ => by rw [map_mul, Complex.conj_ofReal]; rfl
        exact congrArg WithLp.ofLp h3
    have h5 := vec_co h m1
    rw [← h5, map_smul, hv i hi]
    refine WithLp.ofLp_injective 2 ?_
    change ∑ j ∈ range D.n, co e (U (cj (v i))) j • e j = inner ℂ (v i) (cj (v i)) • e i
    rw [sum_eq_single_of_mem i (mem_range.2 hi) fun j hj hne => ?_]
    · rw [co_inner, ← hv i hi, U.inner_map_map]
    · have hj' := mem_range.1 hj
      rw [co_inner, ← hv j hj', U.inner_map_map, inner_grid, sum_eq_zero, zero_smul]
      intro p _
      by_contra h6
      have h7 : v j p ≠ 0 := fun h8 => h6 (by rw [h8, star_zero, zero_mul])
      have h8 : v i p ≠ 0 := fun h8 => h6 (by change star (v j p) * star (v i p) = 0; rw [h8, star_zero, mul_zero])
      exact hne (hell _ _ (by have := hsup j hj' p h7; have := hsup i hi p h8; linarith))
  -- the phase does not change
  have hstep : ∀ i, i + 1 < D.n → inner ℂ (v i) (cj (v i)) = (inner ℂ (v (i + 1)) (cj (v (i + 1))) : ℂ) := fun i hi => by
    have hi' : i < D.n := by omega
    have ht : (inner ℂ (v i) (toEuclideanLin w (v (i + 1))) : ℂ) = (tri D i (i + 1) : ℂ) := by
      rw [← U.inner_map_map, ← hW, hv i hi', hv _ hi, ← co_inner]
      change star (e i) ⬝ᵥ (pairCas a 2 3 *ᵥ e (i + 1)) = _
      rw [h.trid i hi' (e (i + 1)), sum_eq_single_of_mem (i + 1) (mem_range.2 hi) fun j hj hne => ?_]
      · rw [h.orth _ hi _ hi, ite_eq_left rfl, mul_one]
      · rw [h.orth j (mem_range.1 hj) _ hi, ite_eq_right hne, mul_zero]
    have ht0 : (tri D i (i + 1) : ℂ) ≠ 0 := by
      have : tri D i (i + 1) < 0 := by
        unfold tri
        rw [ite_eq_right (by omega), ite_eq_left rfl, neg_lt_zero, Real.sqrt_pos]
        exact mul_pos (D.cb_pos hi) (D.ca_pos hi)
      exact_mod_cast this.ne
    have hs : (inner ℂ (cj (v i)) (toEuclideanLin w (cj (v (i + 1)))) : ℂ) = star (inner ℂ (v i) (toEuclideanLin w (v (i + 1)))) := by
      rw [inner_grid, inner_grid, star_sum]
      refine sum_congr rfl fun p _ => ?_
      change star (star (v i p)) * (∑ r, w p r * star (v (i + 1) r)) = star (star (v i p) * ∑ r, w p r * v (i + 1) r)
      rw [star_mul', star_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      by_cases h1 : v i p = 0
      · rw [h1]; simp
      · by_cases h2 : v (i + 1) r = 0
        · rw [h2]; simp
        · have h3 : r.1.1 = p.1.1 + 2 := by
            have h4 := hsup i hi' p h1
            have h5 := hsup _ hi r h2
            have h6 : D.ell (i + 1) = D.ell i + 1 := by unfold Dat.ell; push_cast; ring
            have : (r.1.1 : ℝ) = p.1.1 + 2 := by rw [h4, h5, h6]; ring
            exact_mod_cast this
          rw [hw p r h3, star_mul']; simp only [Complex.star_def, Complex.conj_ofReal]
    rw [ht, Complex.star_def, Complex.conj_ofReal] at hs
    rw [hc i hi', hc _ hi, map_smul, inner_smul_left, inner_smul_right, ht] at hs
    have h1 : (starRingEnd ℂ) (inner ℂ (v i) (cj (v i))) * inner ℂ (v (i + 1)) (cj (v (i + 1))) = 1 := by
      refine mul_right_cancel₀ ht0 ?_
      rw [one_mul, mul_assoc]; exact hs
    have h2 : (starRingEnd ℂ) (inner ℂ (v i) (cj (v i))) * inner ℂ (v i) (cj (v i)) = (1 : ℂ) := by
      have h3 := inner_cj (v i) (v i)
      rw [hvn i hi', star_one] at h3
      conv_lhs at h3 => rw [hc i hi']
      rw [inner_smul_left, inner_smul_right, hvn i hi', mul_one] at h3
      exact h3
    have h4 : (starRingEnd ℂ) (inner ℂ (v i) (cj (v i))) ≠ (0 : ℂ) := left_ne_zero_of_mul (by rw [h2]; exact one_ne_zero)
    exact mul_left_cancel₀ h4 (h2.trans h1.symm)
  refine ⟨v, inner ℂ (v 0) (cj (v 0)), fun i hi => hv i hi, hsup, fun i hi => ?_⟩
  have h1 : ∀ i, i < D.n → (inner ℂ (v 0) (cj (v 0)) : ℂ) = inner ℂ (v i) (cj (v i)) := fun i => by
    induction i with
    | zero => exact fun _ => rfl
    | succ i ih => exact fun hi => (ih (by omega)).trans (hstep i hi)
  rw [h1 i hi]; exact hc i hi

end Real

end PairingMeasurements.StateSite
