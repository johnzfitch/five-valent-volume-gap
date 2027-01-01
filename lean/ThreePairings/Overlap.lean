/-
"The Three Pairings on One State" (`uniform_gap/growth/patterns/three-pairings/pairings.tex`), Lemma 3.1: two
overlapping pairs of three spins.
-/
import ConservedQuantity.Defs
import ThreePairings.OverlapMain

namespace ThreePairings

open Matrix Finset VolumeGap ConservedQuantity

/-! ### FROZEN definitions -/

open Classical in
/-- The projection onto the states in which the pair `(I, K)` has a spin `x / 2` with `x ∈ A`. -/
noncomputable def pairProj {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) (A : Finset ℕ) : Op a :=
  pairFun a I K fun l => if l ∈ (fun x : ℕ => (x : ℝ) / 2) '' (A : Set ℕ) then 1 else 0

/-- The rank of this projection on the pair alone: the sum of the dimensions `2l + 1 = x + 1` over the spins
`l = x / 2` that occur in the product of the spins `s / 2` and `t / 2`. -/
def pairRank (s t : ℕ) (A : Finset ℕ) : ℕ :=
  ∑ x ∈ A with (s ≤ x + t ∧ t ≤ x + s ∧ x ≤ s + t ∧ (x + s + t) % 2 = 0), (x + 1)

/-- `pairProj` is the projection of the pair, placed on the edges `I, K`. -/
lemma pairProj_eq_place {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K) (A : Finset ℕ) :
    ∃ p, pairProj a I K A = place a hIK p ∧ pᴴ = p ∧ p * p = p ∧
      (∀ i i', ∑ b, p (i, b) (i', b) = if i = i' then ((pairRank (a I) (a K) A : ℂ) / (a I + 1)) else 0) ∧
      (∀ i i', ∑ b, p (b, i) (b, i') = if i = i' then ((pairRank (a I) (a K) A : ℂ) / (a K + 1)) else 0) := by
  obtain ⟨E, p, h1, h2, h3, h4, h5, h6, h7⟩ := exists_pairP (a I) (a K) A
  refine ⟨p, ?_, h4, h5, h6, h7⟩
  rw [pairProj, pairFun_eq_place a hIK _ h1 h2, h3]
  congr 1
  refine sum_congr rfl fun r _ => ?_
  congr 1
  have : (((a I + a K - 2 * (r : ℕ) : ℕ) : ℝ) / 2 ∈ (fun x : ℕ => (x : ℝ) / 2) '' (A : Set ℕ)) ↔
      a I + a K - 2 * (r : ℕ) ∈ A := by
    refine ⟨?_, fun h => ⟨_, h, rfl⟩⟩
    rintro ⟨x, hx, h⟩
    have : x = a I + a K - 2 * (r : ℕ) := by
      have h' : (x : ℝ) = ((a I + a K - 2 * (r : ℕ) : ℕ) : ℝ) := by
        dsimp only at h
        linarith
      exact_mod_cast h'
    exact this ▸ hx
  by_cases h : a I + a K - 2 * (r : ℕ) ∈ A
  · rw [ite_eq_left (this.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (this.1 h')), ite_eq_right h]

/-! ### FROZEN statement -/

/-- **Lemma 3.1** (two overlapping pairs): `‖Q P‖ ≤ √(p q / (d₂ d₄))` for the projections `P` and `Q` onto sums of
pair-spin spaces of the pairs `(I, K)` and `(K, L)`, with any other edges as spectators. -/
theorem overlap_le {n : ℕ} (a : Fin n → ℕ) {I K L : Fin n} (hIK : I ≠ K) (hKL : K ≠ L) (hIL : I ≠ L) (A B : Finset ℕ) :
    ‖toEuclideanCLM (n := SpinIndex a) (𝕜 := ℂ) (pairProj a K L B * pairProj a I K A)‖ ≤
      √((pairRank (a I) (a K) A : ℝ) * pairRank (a K) (a L) B / ((a I + 1) * (a L + 1))) := by
  obtain ⟨p, hp, hp1, hp2, hp3, -⟩ := pairProj_eq_place a hIK A
  obtain ⟨q, hq, hq1, hq2, -, hq4⟩ := pairProj_eq_place a hKL B
  have h := norm_place_mul_le a hIK hKL hIL (P := p) (Q := q)
    (cP := (pairRank (a I) (a K) A : ℝ) / (a I + 1)) (cQ := (pairRank (a K) (a L) B : ℝ) / (a L + 1))
    (by positivity) (by positivity) (by rw [hp1, hp2]; simpa using hp3) (by rw [hq1, hq2]; simpa using hq4)
  rw [← hp, ← hq, div_mul_div_comm] at h
  exact h

end ThreePairings
