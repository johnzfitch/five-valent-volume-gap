/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the operator `Q` on the invariant space in terms of the two Casimir operators `V = (J₂ + J₃)²` and
`W = (J₃ + J₄)²` (`quad_state`). The common spin enters only by terms of lower order.
-/
import PairingMeasurements.StateBand
import ConservedQuantity.Main

namespace PairingMeasurements.StateQuad

open Matrix Finset VolumeGap ConservedQuantity Racah

/-- The identity for operators on a module. -/
theorem quad_abstract {E : Type*} [AddCommGroup E] [Module ℂ E] {x y z s₁ s₂ s₃ s₄ t₁ t₂ t₃ : E →ₗ[ℂ] E} {ψ : E} {c₀ c₁ c₂ c₃ c₄ q : ℂ}
    (a3 : t₃ ψ = -(s₃ ψ + z ψ + y ψ + c₃ • ψ)) (a2 : t₂ ψ = -(s₂ ψ + x ψ + y ψ + c₂ • ψ)) (a1 : t₁ ψ = -(s₁ ψ + x ψ + z ψ + c₁ • ψ))
    (h1 : t₁ (y ψ) = y (t₁ ψ)) (h2 : z (x ψ) + z (y ψ) = x (z ψ) + y (z ψ)) (h3 : z (s₂ ψ) = s₂ (z ψ)) (h4 : x (s₃ ψ) = s₃ (x ψ)) (h5 : y (s₁ ψ) = s₁ (y ψ))
    (hN : x ψ + y ψ + z ψ = ((c₀ + c₄ - c₁ - c₂ - c₃) / 2) • ψ + s₄ ψ) (h0 : s₁ ψ + s₂ ψ + s₃ ψ + s₄ ψ = -(c₀ • ψ)) (hQ : x (t₃ ψ) - z (t₂ ψ) + t₁ (y ψ) = q • ψ)
    {V W : E →ₗ[ℂ] E} (hV : ∀ φ, V φ = (c₁ + c₂) • φ + (2 : ℂ) • x φ) (hW : ∀ φ, W φ = (c₂ + c₃) • φ + (2 : ℂ) • y φ) :
    V (W ψ) + W (V ψ) = (2 * (c₁ * c₃ + c₂ * c₄ - c₀ * c₂) - 4 * q) • ψ + (2 * (c₃ - c₂)) • s₁ ψ + (2 * (c₀ + c₄ - c₂)) • s₂ ψ + (2 * (c₁ - c₂)) • s₃ ψ + (4 : ℂ) • s₂ (s₄ ψ) -
      (2 : ℂ) • (s₂ (V ψ) + s₃ (V ψ)) - (2 : ℂ) • (s₁ (W ψ) + s₂ (W ψ)) := by
  have E1 := congrArg x a3
  have E2 := congrArg z a2
  have E4 := congrArg y a1
  have E5 := congrArg s₂ hN
  simp only [map_add, map_neg, map_smul] at E1 E2 E4 E5
  simp only [hV, hW, map_add, map_smul]
  linear_combination (norm := module) (-4 : ℂ) • hQ + (4 : ℂ) • E1 - (4 : ℂ) • E2 + (4 : ℂ) • h1 + (4 : ℂ) • E4 + (4 : ℂ) • h2 - (4 : ℂ) • h4 - (4 : ℂ) • h5 + (4 : ℂ) • h3 + (4 : ℂ) • E5 +
    (4 * c₂) • hN + (4 * c₂) • h0

variable {a : Fin 5 → ℕ}

lemma spinDot_dot (I K : Fin 5) : spinDot a I K = dot (spinOn a I) (spinOn a K) := rfl

lemma act_smul (c : ℂ) (A : Op a) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (c • A) v = c • toEuclideanLin A v := by rw [map_smul]; rfl

lemma act_sub (A B : Op a) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (A - B) v = toEuclideanLin A v - toEuclideanLin B v := by rw [map_sub]; rfl

lemma act_sum {ι : Type*} (s : Finset ι) (A : ι → Op a) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (∑ i ∈ s, A i) v = ∑ i ∈ s, toEuclideanLin (A i) v := by
  rw [map_sum, LinearMap.sum_apply]

lemma act_dot (X Y : Fin 3 → Op a) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (dot X Y) v = ∑ k, toEuclideanLin (X k) (toEuclideanLin (Y k) v) := by
  unfold dot; rw [act_sum]; exact sum_congr rfl fun k _ => Form.act_mul _ _ _

/-- The last spin on the invariant space. -/
lemma last_spin {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) (k : Fin 3) :
    toEuclideanLin (spinOn a 4 k) ψ = -(toEuclideanLin (spinOn a 0 k) ψ + toEuclideanLin (spinOn a 1 k) ψ + toEuclideanLin (spinOn a 2 k) ψ + toEuclideanLin (spinOn a 3 k) ψ) := by
  have h := mem_invariantSpace.1 hψ k
  rw [act_sum, Fin.sum_univ_five] at h
  rw [eq_neg_iff_add_eq_zero, ← h]; abel

/-- A scalar product with the last spin on the invariant space. -/
lemma dot_last (X : Fin 3 → Op a) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (dot X (spinOn a 4)) ψ = -(toEuclideanLin (dot X (spinOn a 0)) ψ + toEuclideanLin (dot X (spinOn a 1)) ψ + toEuclideanLin (dot X (spinOn a 2)) ψ + toEuclideanLin (dot X (spinOn a 3)) ψ) := by
  simp only [act_dot, last_spin hψ, map_neg, map_add, sum_neg_distrib, sum_add_distrib]

lemma dot_self (I : Fin 5) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin (dot (spinOn a I) (spinOn a I)) v = cas (a I) • v := by
  rw [spin_casimir_dot, act_smul, Form.act_one]

/-- Commuting operators, applied to a vector. -/
lemma act_comm {A B : Op a} (h : A * B = B * A) (v : EuclideanSpace ℂ (SpinIndex a)) : toEuclideanLin A (toEuclideanLin B v) = toEuclideanLin B (toEuclideanLin A v) := by
  rw [← Form.act_mul, h, Form.act_mul]

lemma dot_dot_comm {X Y Z T : Fin 3 → Op a} (h1 : Comm X Z) (h2 : Comm X T) (h3 : Comm Y Z) (h4 : Comm Y T) : dot X Y * dot Z T = dot Z T * dot X Y := by
  unfold dot
  rw [sum_mul_sum, sum_mul_sum, sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  rw [mul_assoc, ← mul_assoc (Y l), h3, mul_assoc (Z k), h4, ← mul_assoc, ← mul_assoc, h1, mul_assoc (Z k), h2, ← mul_assoc, mul_assoc (Z k * T k)]

/-- `J₂·J₄` commutes with `J₂·J₃ + J₃·J₄`. -/
lemma cross_pairs : dot (spinOn a 1) (spinOn a 3) * (dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 2) (spinOn a 3)) =
    (dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 2) (spinOn a 3)) * dot (spinOn a 1) (spinOn a 3) := by
  have h1 : dot (spinOn a 1) (spinOn a 2) + dot (spinOn a 2) (spinOn a 3) = dot (spinOn a 2) (spinOn a 1 + spinOn a 3) := by
    rw [dot_comm (spinComm a (by decide : (1 : Fin 5) ≠ 2))]
    unfold dot; rw [← sum_add_distrib]; exact sum_congr rfl fun k _ => (mul_add _ _ _).symm
  have h2 : ∀ k, pairCas a 1 3 * (spinOn a 2 k * (spinOn a 1 + spinOn a 3) k) = spinOn a 2 k * (spinOn a 1 + spinOn a 3) k * pairCas a 1 3 := fun k => by
    have h3 := pairCas_comm_add a (by decide : (1 : Fin 5) ≠ 3) k
    have h4 : pairCas a 1 3 * spinOn a 2 k = spinOn a 2 k * pairCas a 1 3 := by
      have e : ∀ l, (spinOn a 1 l + spinOn a 3 l) * spinOn a 2 k = spinOn a 2 k * (spinOn a 1 l + spinOn a 3 l) := fun l => by
        rw [add_mul, mul_add, spinOn_commute a (by decide), spinOn_commute a (by decide : (3 : Fin 5) ≠ 2)]
      unfold pairCas
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun l _ => by rw [mul_assoc, e, ← mul_assoc, e, mul_assoc]
    rw [← mul_assoc, h4, mul_assoc, h3, ← mul_assoc]
  have h5 : pairCas a 1 3 * dot (spinOn a 2) (spinOn a 1 + spinOn a 3) = dot (spinOn a 2) (spinOn a 1 + spinOn a 3) * pairCas a 1 3 := by
    unfold dot; rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ => h2 k
  have h6 : (2 : ℂ) • dot (spinOn a 1) (spinOn a 3) = pairCas a 1 3 - (cas (a 1) + cas (a 3)) • (1 : Op a) := by rw [pairCas_eq a (by decide)]; abel
  have h7 : dot (spinOn a 1) (spinOn a 3) = (1 / 2 : ℂ) • (pairCas a 1 3 - (cas (a 1) + cas (a 3)) • (1 : Op a)) := by rw [← h6, smul_smul]; norm_num
  rw [h1, h7, smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub, h5, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

/-- **`Q` on the invariant space.** -/
theorem quad_state {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) {q : ℂ} (hQ : toEuclideanLin (opQ a) ψ = q • ψ) :
    toEuclideanLin (pairCas a 1 2) (toEuclideanLin (pairCas a 2 3) ψ) + toEuclideanLin (pairCas a 2 3) (toEuclideanLin (pairCas a 1 2) ψ) =
      (2 * (cas (a 1) * cas (a 3) + cas (a 2) * cas (a 4) - cas (a 0) * cas (a 2)) - 4 * q) • ψ + (2 * (cas (a 3) - cas (a 2))) • toEuclideanLin (dot (spinOn a 0) (spinOn a 1)) ψ +
        (2 * (cas (a 0) + cas (a 4) - cas (a 2))) • toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) ψ + (2 * (cas (a 1) - cas (a 2))) • toEuclideanLin (dot (spinOn a 0) (spinOn a 3)) ψ +
          (4 : ℂ) • toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (dot (spinOn a 0) (spinOn a 4)) ψ) -
        (2 : ℂ) • (toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (pairCas a 1 2) ψ) + toEuclideanLin (dot (spinOn a 0) (spinOn a 3)) (toEuclideanLin (pairCas a 1 2) ψ)) -
          (2 : ℂ) • (toEuclideanLin (dot (spinOn a 0) (spinOn a 1)) (toEuclideanLin (pairCas a 2 3) ψ) + toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (pairCas a 2 3) ψ)) := by
  have sc : ∀ {I K : Fin 5}, I ≠ K → Comm (spinOn a I) (spinOn a K) := fun h => spinComm a h
  have dc : ∀ {I K : Fin 5}, I ≠ K → dot (spinOn a I) (spinOn a K) = dot (spinOn a K) (spinOn a I) := fun h => dot_comm (sc h)
  have hc : ∀ (I K : Fin 5) (φ : EuclideanSpace ℂ (SpinIndex a)), I ≠ K → toEuclideanLin (pairCas a I K) φ = (cas (a I) + cas (a K)) • φ + (2 : ℂ) • toEuclideanLin (dot (spinOn a I) (spinOn a K)) φ := fun I K φ h => by
    rw [pairCas_eq a h, Form.act_add, act_smul, act_smul, Form.act_one]
  have h0 := dot_last (spinOn a 0) hψ
  rw [dot_self] at h0
  refine quad_abstract (x := toEuclideanLin (dot (spinOn a 1) (spinOn a 2))) (y := toEuclideanLin (dot (spinOn a 2) (spinOn a 3))) (z := toEuclideanLin (dot (spinOn a 1) (spinOn a 3)))
    (t₁ := toEuclideanLin (dot (spinOn a 1) (spinOn a 4))) (t₂ := toEuclideanLin (dot (spinOn a 2) (spinOn a 4))) (t₃ := toEuclideanLin (dot (spinOn a 3) (spinOn a 4)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun φ => hc 1 2 φ (by decide)) (fun φ => hc 2 3 φ (by decide))
  · rw [dot_last _ hψ, dot_self, dc (by decide : (3 : Fin 5) ≠ 0), dc (by decide : (3 : Fin 5) ≠ 1), dc (by decide : (3 : Fin 5) ≠ 2)]
  · rw [dot_last _ hψ, dot_self, dc (by decide : (2 : Fin 5) ≠ 0), dc (by decide : (2 : Fin 5) ≠ 1)]; abel
  · rw [dot_last _ hψ, dot_self, dc (by decide : (1 : Fin 5) ≠ 0)]; abel
  · exact act_comm (dot_dot_comm (sc (by decide)) (sc (by decide)) (sc (by decide)) (sc (by decide))) ψ
  · have h := congrArg (fun A => toEuclideanLin A ψ) (cross_pairs (a := a))
    simp only [Form.act_mul, map_add, LinearMap.add_apply] at h
    exact h
  · exact act_comm (dot_dot_comm (sc (by decide)) (sc (by decide)) (sc (by decide)) (sc (by decide))) ψ
  · exact act_comm (dot_dot_comm (sc (by decide)) (sc (by decide)) (sc (by decide)) (sc (by decide))) ψ
  · exact act_comm (dot_dot_comm (sc (by decide)) (sc (by decide)) (sc (by decide)) (sc (by decide))) ψ
  · have k1 := dot_last (spinOn a 1) hψ
    have k2 := dot_last (spinOn a 2) hψ
    have k3 := dot_last (spinOn a 3) hψ
    have k4 := dot_last (spinOn a 4) hψ
    rw [dot_self, dc (by decide : (1 : Fin 5) ≠ 0)] at k1
    rw [dot_self, dc (by decide : (2 : Fin 5) ≠ 0), dc (by decide : (2 : Fin 5) ≠ 1)] at k2
    rw [dot_self, dc (by decide : (3 : Fin 5) ≠ 0), dc (by decide : (3 : Fin 5) ≠ 1), dc (by decide : (3 : Fin 5) ≠ 2)] at k3
    rw [dot_self, dc (by decide : (4 : Fin 5) ≠ 0), dc (by decide : (4 : Fin 5) ≠ 1), dc (by decide : (4 : Fin 5) ≠ 2), dc (by decide : (4 : Fin 5) ≠ 3)] at k4
    linear_combination (norm := module) (1 / 2 : ℂ) • k1 + (1 / 2 : ℂ) • k2 + (1 / 2 : ℂ) • k3 - (1 / 2 : ℂ) • k4 - (1 / 2 : ℂ) • h0
  · linear_combination (norm := module) h0
  · rw [← hQ]
    unfold opQ
    rw [Form.act_add, act_sub, Form.act_mul, Form.act_mul, Form.act_mul]; rfl

end PairingMeasurements.StateQuad
