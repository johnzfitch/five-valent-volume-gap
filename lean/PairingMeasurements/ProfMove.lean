/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3, the exact part: the rotation and the reflection of the outer edges of a vertex with four equal outer spins.
The reflection exchanges the pairs `23`, `34` and the pairs `45`, `52`, keeps the edge `5`, and changes the sign of `T`.
-/
import ConservedQuantity.DigammaState
import ConservedQuantity.Order
import ConservedQuantity.MeanSum
import PairingMeasurements.Defs

namespace PairingMeasurements.Prof

open Matrix Finset VolumeGap ConservedQuantity ThreePairings

variable {a : Fin 5 → ℕ}

/-- The operator `P` moves the edge `ρ I` to the edge `I`. -/
structure Moving (a : Fin 5 → ℕ) (ρ : Equiv.Perm (Fin 5)) (P : Op a) : Prop where
  unit : Pᴴ * P = 1
  move : ∀ I k, P * spinOn a (ρ I) k = spinOn a I k * P

theorem exists_moving (ρ : Equiv.Perm (Fin 5)) (h : a ∘ ρ = a) : ∃ P : Op a, Moving a ρ P := by
  obtain ⟨P, h1, h2⟩ := exists_edges ρ h
  exact ⟨P, h1, h2⟩

variable {ρ : Equiv.Perm (Fin 5)} {P : Op a}

lemma mul_two {A B A' B' P : Op a} (e1 : P * A = A' * P) (e2 : P * B = B' * P) : P * (A * B) = A' * B' * P := by
  rw [← Matrix.mul_assoc, e1, Matrix.mul_assoc, e2, Matrix.mul_assoc]

lemma Moving.cas (h : Moving a ρ P) (I K : Fin 5) : P * pairCas a (ρ I) (ρ K) = pairCas a I K * P := by
  unfold pairCas
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun k _ => mul_two (by rw [Matrix.mul_add, Matrix.add_mul, h.move, h.move]) (by rw [Matrix.mul_add, Matrix.add_mul, h.move, h.move])

lemma Moving.fn (h : Moving a ρ P) (I K : Fin 5) (f : ℝ → ℂ) : P * pairFun a (ρ I) (ρ K) f = pairFun a I K f * P := by
  exact matFun_conj _ _ (h.cas I K) _

lemma Moving.triple (h : Moving a ρ P) (I K L : Fin 5) : P * tripleProduct a (ρ I) (ρ K) (ρ L) = tripleProduct a I K L * P := by
  unfold tripleProduct
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun k _ => mul_two (h.move I k) ?_
  rw [Matrix.mul_sub, Matrix.sub_mul, mul_two (h.move K _) (h.move L _), mul_two (h.move K _) (h.move L _)]

lemma Moving.tot (h : Moving a ρ P) (k : Fin 3) : P * tot a k = VolumeGap.tot a k * P := by
  unfold VolumeGap.tot
  rw [Matrix.mul_sum, Matrix.sum_mul, ← Equiv.sum_comp ρ]
  exact sum_congr rfl fun I _ => h.move I k

lemma Moving.norm (h : Moving a ρ P) (v : EuclideanSpace ℂ (SpinIndex a)) : ‖act P v‖ = ‖v‖ := by
  have h1 : inner ℂ (act P v) (act P v) = inner ℂ v v := by
    have e : act Pᴴ (act P v) = v := by rw [← MeanC.act_comp, h.unit]; simp [act]
    exact (inner_adjoint (A := P) (act P v) v).trans (congrArg (fun w => inner ℂ w v) e)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
  have h2 : ‖act P v‖ ^ 2 = ‖v‖ ^ 2 := by exact_mod_cast h1
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h2

lemma Moving.inv (h : Moving a ρ P) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : act P v ∈ invariantSpace a := by
  rw [mem_invariantSpace] at hv ⊢
  intro k
  change act (VolumeGap.tot a k) (act P v) = 0
  rw [← MeanC.act_comp, ← h.tot, MeanC.act_comp]
  have : act (VolumeGap.tot a k) v = 0 := hv k
  rw [this]; exact map_zero _

/-- The self commutators. -/
lemma self_cross (I : Fin 5) (h : (0 : Fin 5) ≠ I) : tripleProduct a 0 I I + tripleProduct a 0 I 0 = 0 := by
  have c : ∀ k, spinOn a I (k + 1) * spinOn a I (k + 2) - spinOn a I (k + 2) * spinOn a I (k + 1) = Complex.I • spinOn a I k := fun k => by
    have := spinOn_comm a I (k + 1)
    rw [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl, show k + 1 + 2 = k by fin_cases k <;> rfl] at this
    exact this
  have c0 : ∀ k, spinOn a 0 (k + 1) * spinOn a 0 (k + 2) - spinOn a 0 (k + 2) * spinOn a 0 (k + 1) = Complex.I • spinOn a 0 k := fun k => by
    have := spinOn_comm a 0 (k + 1)
    rw [show k + 1 + 1 = k + 2 by fin_cases k <;> rfl, show k + 1 + 2 = k by fin_cases k <;> rfl] at this
    exact this
  have hc : ∀ k l, spinOn a 0 k * spinOn a I l = spinOn a I l * spinOn a 0 k := fun k l => spinOn_commute a h k l
  unfold tripleProduct
  simp only [c]
  have e : ∑ k : Fin 3, spinOn a 0 k * (spinOn a I (k + 1) * spinOn a 0 (k + 2) - spinOn a I (k + 2) * spinOn a 0 (k + 1)) =
      -∑ k : Fin 3, spinOn a I k * (spinOn a 0 (k + 1) * spinOn a 0 (k + 2) - spinOn a 0 (k + 2) * spinOn a 0 (k + 1)) := by
    simp only [mul_sub, ← Matrix.mul_assoc, hc]
    simp only [Fin.sum_univ_three, Fin.isValue, show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    abel
  rw [e]
  simp only [c0, Matrix.mul_smul, hc]
  simp

lemma cross_add (I K L L' : Fin 5) : tripleProduct a I K L + tripleProduct a I K L' =
    ∑ k : Fin 3, spinOn a I k * (spinOn a K (k + 1) * (spinOn a L (k + 2) + spinOn a L' (k + 2)) - spinOn a K (k + 2) * (spinOn a L (k + 1) + spinOn a L' (k + 1))) := by
  unfold tripleProduct
  rw [← sum_add_distrib]
  exact sum_congr rfl fun k _ => by noncomm_ring

/-- The triple products with one edge fixed add up to zero on the invariant space. -/
lemma cross_total (I : Fin 5) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : act (∑ L, tripleProduct a 0 I L) v = 0 := by
  have e : ∑ L, tripleProduct a 0 I L = ∑ k : Fin 3, spinOn a 0 k * (spinOn a I (k + 1) * tot a (k + 2) - spinOn a I (k + 2) * tot a (k + 1)) := by
    unfold tripleProduct tot
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← Matrix.mul_sum, sum_sub_distrib, Matrix.mul_sum, Matrix.mul_sum]
  have hz : ∀ k, act (tot a k) v = 0 := fun k => mem_invariantSpace.1 hv k
  rw [e]
  unfold act at hz ⊢
  rw [map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  change act _ v = 0
  rw [MeanC.act_comp]
  unfold act
  rw [map_sub, LinearMap.sub_apply]
  change act _ (act (spinOn a I (k + 1) * tot a (k + 2)) v - act (spinOn a I (k + 2) * tot a (k + 1)) v) = 0
  rw [MeanC.act_comp, MeanC.act_comp]
  unfold act
  rw [hz, hz]; simp

/-- `T` for the other cyclic pairs: `J₁·(J₃ × J₄ + J₅ × J₂) = T` on the invariant space. -/
theorem opT_turn {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : act (tripleProduct a 0 3 2 + tripleProduct a 0 1 4) v = -act (opT a) v := by
  have h1 := cross_total 1 hv
  have h3 := cross_total 3 hv
  have e : ∑ L, tripleProduct a 0 1 L + ∑ L, tripleProduct a 0 3 L = (tripleProduct a 0 3 2 + tripleProduct a 0 1 4) + opT a := by
    have s1 := self_cross (a := a) 1 (by decide)
    have s3 := self_cross (a := a) 3 (by decide)
    have s13 := tripleProduct_swap (a := a) (I := 0) (K := 3) (L := 1) (by decide)
    rw [Fin.sum_univ_five, Fin.sum_univ_five, s13]
    unfold opT
    have : ∀ x y z u v w r t m : Op a, (x + y + z + u + v) + (w + (-u) + r + t + m) = (r + v) + (z + m) + (y + x) + (t + w) := fun x y z u v w r t m => by abel
    rw [this, s1, s3, add_zero, add_zero]
  have h : act ((tripleProduct a 0 3 2 + tripleProduct a 0 1 4) + opT a) v = 0 := by
    rw [← e]; unfold act at h1 h3 ⊢; rw [map_add, LinearMap.add_apply, h1, h3, add_zero]
  unfold act at h ⊢
  rw [map_add, LinearMap.add_apply] at h
  exact eq_neg_of_add_eq_zero_left h

end PairingMeasurements.Prof
