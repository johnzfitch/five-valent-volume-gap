/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy estimate for the eigenvectors of `Q` on the invariant space (`energy_poly`). With `V = (J₂ + J₃)²` and
`W = (J₃ + J₄)²` it bounds `⟨V ψ, W V ψ⟩` by the masses `⟨ψ, V ψ⟩` and `‖V ψ‖²`.
-/
import PairingMeasurements.StateCacc

namespace PairingMeasurements.StateQuad

open Matrix Finset VolumeGap ConservedQuantity Racah

variable {a : Fin 5 → ℕ} {s m : ℝ}

/-- `J₂ + J₃`. -/
noncomputable def Ka (a : Fin 5 → ℕ) : Fin 3 → Op a := spinOn a 1 + spinOn a 2

/-- `J₃ + J₄`. -/
noncomputable def La (a : Fin 5 → ℕ) : Fin 3 → Op a := spinOn a 2 + spinOn a 3

/-- An operator with the components of the common spin, moved to the other side. -/
lemma common_move {X : Op a} {k : Fin 3} (h : spinOn a 0 k * X = X * spinOn a 0 k) (hX : Xᴴ = X) (hs : (a 0 : ℝ) / 2 + 1 ≤ s) (U φ : EuclideanSpace ℂ (SpinIndex a)) :
    ‖(inner ℂ (toEuclideanLin (spinOn a 0 k) U) (toEuclideanLin X φ) : ℂ)‖ ≤ s * ‖toEuclideanLin X U‖ * ‖φ‖ := by
  rw [Form.inner_act, hX, ← Form.act_mul, ← h, Form.act_mul]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (((bd_spin 0 k).mono hs) _) (norm_nonneg _))

/-- The term with the total spin of the second pair. -/
lemma r_term (hs : (a 0 : ℝ) / 2 + 1 ≤ s) (U : EuclideanSpace ℂ (SpinIndex a)) :
    2 * ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) U + toEuclideanLin (dot (spinOn a 0) (spinOn a 3)) U) : ℂ)‖ ≤ 1 / 4 * ∑ k, ‖toEuclideanLin (La a k) U‖ ^ 2 + 12 * s ^ 2 * ‖U‖ ^ 2 := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have e : toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) U + toEuclideanLin (dot (spinOn a 0) (spinOn a 3)) U = ∑ k, toEuclideanLin (spinOn a 0 k) (toEuclideanLin (La a k) U) := by
    rw [act_dot, act_dot, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    unfold La; rw [Pi.add_apply, Form.act_add, map_add]
  rw [e, inner_sum]
  have h : ∀ k, 2 * ‖(inner ℂ U (toEuclideanLin (spinOn a 0 k) (toEuclideanLin (La a k) U)) : ℂ)‖ ≤ 1 / 4 * ‖toEuclideanLin (La a k) U‖ ^ 2 + 4 * s ^ 2 * ‖U‖ ^ 2 := fun k => by
    have h1 := (norm_inner_le_norm (𝕜 := ℂ) U (toEuclideanLin (spinOn a 0 k) (toEuclideanLin (La a k) U))).trans (mul_le_mul_of_nonneg_left (((bd_spin 0 k).mono hs) (toEuclideanLin (La a k) U)) (norm_nonneg U))
    nlinarith [sq_nonneg (‖toEuclideanLin (La a k) U‖ / 2 - 2 * s * ‖U‖)]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) zero_le_two).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun k _ => h k).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring

/-- One component of the term with the total spin of the first pair. -/
lemma p_one (hs : (a 0 : ℝ) / 2 + 1 ≤ s) (h2 : (a 2 : ℝ) / 2 + 1 ≤ m) (h3 : (a 3 : ℝ) / 2 + 1 ≤ m) (k b : Fin 3) (U ψ : EuclideanSpace ℂ (SpinIndex a)) :
    2 * ‖(inner ℂ (toEuclideanLin (spinOn a 0 k) U) (toEuclideanLin (Ka a k) (toEuclideanLin (La a b) (toEuclideanLin (La a b) ψ))) : ℂ)‖ ≤
      1 / 12 * ‖toEuclideanLin (La a b) U‖ ^ 2 + 96 * s ^ 2 * m ^ 2 * (‖toEuclideanLin (Ka a k) ψ‖ ^ 2 + ‖ψ‖ ^ 2) + s ^ 2 * ‖U‖ ^ 2 + m ^ 2 * ‖ψ‖ ^ 2 := by
  have hs0 : 0 ≤ s := le_trans (by positivity) hs
  have hm0 : 0 ≤ m := le_trans (by positivity) h2
  obtain ⟨c, hc⟩ : ∃ c, c = spinOn a 2 k * spinOn a 2 b - spinOn a 2 b * spinOn a 2 k := ⟨_, rfl⟩
  have n1 := spinOn_commute a (by decide : (1 : Fin 5) ≠ 2) k b
  have n2 := spinOn_commute a (by decide : (1 : Fin 5) ≠ 3) k b
  have n3 := spinOn_commute a (by decide : (2 : Fin 5) ≠ 3) k b
  have n4 := spinOn_commute a (by decide : (2 : Fin 5) ≠ 3) b b
  have e1 : Ka a k * La a b = La a b * Ka a k + c := by
    unfold Ka La
    rw [hc, Pi.add_apply, Pi.add_apply]
    linear_combination (norm := noncomm_ring) n1 + n2 + n3
  have e2 : c * La a b = La a b * c + (c * spinOn a 2 b - spinOn a 2 b * c) := by
    have e3 : c * spinOn a 3 b = spinOn a 3 b * c := by
      rw [hc, sub_mul, mul_sub, mul_assoc, mul_assoc, n4, n3, ← mul_assoc, ← mul_assoc, n4, n3, mul_assoc, mul_assoc]
    unfold La
    rw [Pi.add_apply, mul_add, add_mul, e3]; abel
  have hcb : Bd c m := by rw [hc]; exact (bd_comm 2 k b).mono h2
  have hcc : Bd (c * spinOn a 2 b - spinOn a 2 b * c) m := by
    rcases comm_spin (a := a) 2 k b with h | ⟨j, z, hz, h⟩
    · rw [hc, h, zero_mul, mul_zero, sub_zero]; exact Bd.zero hm0
    · rw [hc, h, smul_mul_assoc, mul_smul_comm, ← smul_sub]; exact ((bd_comm 2 j b).smul z).mono (by rw [hz, one_mul]; exact h2)
  have hL : Bd (La a b) (2 * m) := ((bd_spin 2 b).add (bd_spin 3 b)).mono (by linarith)
  have e4 : toEuclideanLin (Ka a k) (toEuclideanLin (La a b) (toEuclideanLin (La a b) ψ)) =
      toEuclideanLin (La a b) (toEuclideanLin (La a b) (toEuclideanLin (Ka a k) ψ) + (2 : ℂ) • toEuclideanLin c ψ) + toEuclideanLin (c * spinOn a 2 b - spinOn a 2 b * c) ψ := by
    have e5 : Ka a k * (La a b * La a b) = La a b * (La a b * Ka a k + (2 : ℂ) • c) + (c * spinOn a 2 b - spinOn a 2 b * c) := by
      rw [← mul_assoc, e1, add_mul, e2, mul_assoc, e1, mul_add, mul_add, two_smul, mul_add]; abel
    rw [← Form.act_mul (La a b), ← Form.act_mul (Ka a k), e5, Form.act_add, Form.act_mul, Form.act_add, act_smul, Form.act_mul]
  have b1 : ‖toEuclideanLin (La a b) (toEuclideanLin (Ka a k) ψ) + (2 : ℂ) • toEuclideanLin c ψ‖ ≤ 2 * m * (‖toEuclideanLin (Ka a k) ψ‖ + ‖ψ‖) := by
    refine (norm_add_le _ _).trans ((add_le_add (hL _) ((norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (hcb ψ) (norm_nonneg _)))).trans (le_of_eq ?_))
    rw [Complex.norm_ofNat]; ring
  have b2 := common_move (X := La a b) (k := k) (by unfold La; rw [Pi.add_apply, mul_add, add_mul, spinOn_commute a (by decide : (0 : Fin 5) ≠ 2), spinOn_commute a (by decide : (0 : Fin 5) ≠ 3)])
    (pair_herm 2 3 b) hs U (toEuclideanLin (La a b) (toEuclideanLin (Ka a k) ψ) + (2 : ℂ) • toEuclideanLin c ψ)
  have b3 := (norm_inner_le_norm (𝕜 := ℂ) (toEuclideanLin (spinOn a 0 k) U) (toEuclideanLin (c * spinOn a 2 b - spinOn a 2 b * c) ψ)).trans
    (mul_le_mul (((bd_spin 0 k).mono hs) U) (hcc ψ) (norm_nonneg _) (by positivity))
  rw [e4, inner_add_right]
  have b4 := norm_add_le (inner ℂ (toEuclideanLin (spinOn a 0 k) U) (toEuclideanLin (La a b) (toEuclideanLin (La a b) (toEuclideanLin (Ka a k) ψ) + (2 : ℂ) • toEuclideanLin c ψ)) : ℂ)
    (inner ℂ (toEuclideanLin (spinOn a 0 k) U) (toEuclideanLin (c * spinOn a 2 b - spinOn a 2 b * c) ψ))
  have b5 := b2.trans (mul_le_mul_of_nonneg_left b1 (mul_nonneg hs0 (norm_nonneg _)))
  generalize ‖toEuclideanLin (La a b) U‖ = x at *
  generalize ‖toEuclideanLin (Ka a k) ψ‖ = y at *
  generalize ‖ψ‖ = n at *
  generalize ‖U‖ = u at *
  have q1 := sq_nonneg (x / 12 - 2 * s * m * (y + n))
  have q2 := mul_nonneg (mul_nonneg (sq_nonneg s) (sq_nonneg m)) (sq_nonneg (y - n))
  have q3 := sq_nonneg (s * u - m * n)
  linarith

/-- The term with the total spin of the first pair. -/
lemma p_term (hs : (a 0 : ℝ) / 2 + 1 ≤ s) (h2 : (a 2 : ℝ) / 2 + 1 ≤ m) (h3 : (a 3 : ℝ) / 2 + 1 ≤ m) (U ψ : EuclideanSpace ℂ (SpinIndex a)) :
    2 * ‖(inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 1)) (toEuclideanLin (pairCas a 2 3) ψ) + toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (pairCas a 2 3) ψ)) : ℂ)‖ ≤
      1 / 4 * ∑ b, ‖toEuclideanLin (La a b) U‖ ^ 2 + 288 * s ^ 2 * m ^ 2 * (∑ k, ‖toEuclideanLin (Ka a k) ψ‖ ^ 2) + 864 * s ^ 2 * m ^ 2 * ‖ψ‖ ^ 2 + 9 * s ^ 2 * ‖U‖ ^ 2 + 9 * m ^ 2 * ‖ψ‖ ^ 2 := by
  have e : inner ℂ U (toEuclideanLin (dot (spinOn a 0) (spinOn a 1)) (toEuclideanLin (pairCas a 2 3) ψ) + toEuclideanLin (dot (spinOn a 0) (spinOn a 2)) (toEuclideanLin (pairCas a 2 3) ψ)) =
      ∑ k, ∑ b, inner ℂ (toEuclideanLin (spinOn a 0 k) U) (toEuclideanLin (Ka a k) (toEuclideanLin (La a b) (toEuclideanLin (La a b) ψ))) := by
    rw [act_dot, act_dot, ← sum_add_distrib, inner_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [← map_add, Form.inner_act, (spinOn_isHermitian a 0 k).eq, ← Form.act_add, show pairCas a 2 3 = dot (La a) (La a) from rfl, act_dot, map_sum, inner_sum]; rfl
  rw [e]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (sum_le_sum fun k _ => norm_sum_le _ _)) zero_le_two).trans ?_
  rw [mul_sum]
  simp only [mul_sum]
  refine (sum_le_sum fun k _ => sum_le_sum fun b _ => p_one hs h2 h3 k b U ψ).trans (le_of_eq ?_)
  simp only [Fin.sum_univ_three]; ring

end PairingMeasurements.StateQuad
