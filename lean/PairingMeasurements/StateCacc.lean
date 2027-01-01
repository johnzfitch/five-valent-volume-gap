/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: the energy estimate for the eigenvectors of `Q` on the invariant space (`energy_poly`). With `V = (J₂ + J₃)²` and
`W = (J₃ + J₄)²` it bounds `⟨V ψ, W V ψ⟩` by the masses `⟨ψ, V ψ⟩` and `‖V ψ‖²`.
-/
import PairingMeasurements.StateBd

namespace PairingMeasurements.StateQuad

open Matrix Finset VolumeGap ConservedQuantity Racah

variable {a : Fin 5 → ℕ}

/-- The selection rule for the two Casimir operators. -/
theorem double_comm : pairCas a 1 2 * (pairCas a 1 2 * pairCas a 2 3 - pairCas a 2 3 * pairCas a 1 2) - (pairCas a 1 2 * pairCas a 2 3 - pairCas a 2 3 * pairCas a 1 2) * pairCas a 1 2 =
    (4 * (cas (a 1) - cas (a 2))) • dot (spinOn a 3) (spinOn a 1 + spinOn a 2) -
      (2 : ℂ) • (pairCas a 1 2 * dot (spinOn a 3) (spinOn a 1 - spinOn a 2) + dot (spinOn a 3) (spinOn a 1 - spinOn a 2) * pairCas a 1 2) := by
  have h1 := comm_pair (spinAng a 1) (spinAng a 2) (spinComm a (by decide)) (spinComm a (by decide : (3 : Fin 5) ≠ 1)) (spinComm a (by decide : (3 : Fin 5) ≠ 2))
  have h2 := comm_double (spinAng a 1) (spinAng a 2) (spinComm a (by decide)) (spinComm a (by decide : (3 : Fin 5) ≠ 1)) (spinComm a (by decide : (3 : Fin 5) ≠ 2)) (spin_casimir_dot a 1) (spin_casimir_dot a 2)
  have h3 : dot (spinOn a 1) (spinOn a 2) * dot (spinOn a 3) (spinOn a 1 + spinOn a 2) = dot (spinOn a 3) (spinOn a 1 + spinOn a 2) * dot (spinOn a 1) (spinOn a 2) := by
    have h5 : ∀ k, pairCas a 1 2 * (spinOn a 3 k * (spinOn a 1 + spinOn a 2) k) = spinOn a 3 k * (spinOn a 1 + spinOn a 2) k * pairCas a 1 2 := fun k => by
      have h3 := pairCas_comm_add a (by decide : (1 : Fin 5) ≠ 2) k
      have h4 : pairCas a 1 2 * spinOn a 3 k = spinOn a 3 k * pairCas a 1 2 := by
        have e : ∀ l, (spinOn a 1 l + spinOn a 2 l) * spinOn a 3 k = spinOn a 3 k * (spinOn a 1 l + spinOn a 2 l) := fun l => by
          rw [add_mul, mul_add, spinOn_commute a (by decide), spinOn_commute a (by decide : (2 : Fin 5) ≠ 3)]
        unfold pairCas
        rw [sum_mul, mul_sum]
        exact sum_congr rfl fun l _ => by rw [mul_assoc, e, ← mul_assoc, e, mul_assoc]
      rw [← mul_assoc, h4, mul_assoc, h3, ← mul_assoc]
    have h6 : pairCas a 1 2 * dot (spinOn a 3) (spinOn a 1 + spinOn a 2) = dot (spinOn a 3) (spinOn a 1 + spinOn a 2) * pairCas a 1 2 := by
      unfold dot; rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ => h5 k
    rw [pairCas_eq a (by decide)] at h6
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one] at h6
    exact smul_right_injective _ (two_ne_zero (α := ℂ)) (add_left_cancel h6)
  have h4 : dot (spinOn a 2) (spinOn a 3) = (1 / 2 : ℂ) • (dot (spinOn a 3) (spinOn a 1 + spinOn a 2) - dot (spinOn a 3) (spinOn a 1 - spinOn a 2)) := by
    rw [dot_comm (spinComm a (by decide : (2 : Fin 5) ≠ 3))]
    simp only [dot_eq, Pi.add_apply, Pi.sub_apply, mul_add, mul_sub]; module
  rw [pairCas_eq a (by decide : (1 : Fin 5) ≠ 2), pairCas_eq a (by decide : (2 : Fin 5) ≠ 3), h4]
  generalize dot (spinOn a 1) (spinOn a 2) = x at *
  generalize dot (spinOn a 3) (spinOn a 1 + spinOn a 2) = p at *
  generalize dot (spinOn a 3) (spinOn a 1 - spinOn a 2) = u at *
  generalize dot (spinOn a 3) (cross (spinOn a 1) (spinOn a 2)) = t at *
  have e1 : ((cas (a 1) + cas (a 2)) • (1 : Op a) + (2 : ℂ) • x) * ((cas (a 2) + cas (a 3)) • (1 : Op a) + (2 : ℂ) • ((1 / 2 : ℂ) • (p - u))) -
      ((cas (a 2) + cas (a 3)) • (1 : Op a) + (2 : ℂ) • ((1 / 2 : ℂ) • (p - u))) * ((cas (a 1) + cas (a 2)) • (1 : Op a) + (2 : ℂ) • x) = (-4 * Complex.I) • t := by
    simp only [add_mul, mul_add, mul_sub, sub_mul, smul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    linear_combination (norm := module) (-2 : ℂ) • h1 + (2 : ℂ) • h3
  rw [e1]
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  linear_combination (norm := module) (-4 : ℂ) • h2

/-- The form of `V` with a vector is the sum over the three components. -/
lemma form_dot {K : Fin 3 → Op a} (hK : ∀ k, (K k)ᴴ = K k) (φ : EuclideanSpace ℂ (SpinIndex a)) :
    inner ℂ φ (toEuclideanLin (dot K K) φ) = ((∑ k, ‖toEuclideanLin (K k) φ‖ ^ 2 : ℝ) : ℂ) := by
  rw [act_dot, inner_sum]
  push_cast
  refine sum_congr rfl fun k _ => ?_
  rw [Form.inner_act, hK, inner_self_eq_norm_sq_to_K]; rfl

lemma pair_herm (I K : Fin 5) (k : Fin 3) : ((spinOn a I + spinOn a K) k)ᴴ = (spinOn a I + spinOn a K) k :=
  (spinOn_isHermitian a I k).add (spinOn_isHermitian a K k)

/-- The commutator of the two Casimir operators in the energy. -/
theorem comm_form (ψ : EuclideanSpace ℂ (SpinIndex a)) :
    (inner ℂ (toEuclideanLin (pairCas a 1 2) ψ) (toEuclideanLin (pairCas a 1 2) (toEuclideanLin (pairCas a 2 3) ψ)) : ℂ).re =
      (inner ℂ (toEuclideanLin (pairCas a 1 2) ψ) (toEuclideanLin (pairCas a 2 3) (toEuclideanLin (pairCas a 1 2) ψ)) : ℂ).re +
        ((2 * (cas (a 1) - cas (a 2))) * inner ℂ ψ (toEuclideanLin (dot (spinOn a 3) (spinOn a 1 + spinOn a 2)) ψ) -
          2 * inner ℂ (toEuclideanLin (pairCas a 1 2) ψ) (toEuclideanLin (dot (spinOn a 3) (spinOn a 1 - spinOn a 2)) ψ)).re := by
  have hV := (pairCas_isHermitian a 1 2).eq
  have hW := (pairCas_isHermitian a 2 3).eq
  have hu : (dot (spinOn a 3) (spinOn a 1 - spinOn a 2))ᴴ = dot (spinOn a 3) (spinOn a 1 - spinOn a 2) := by
    unfold dot
    rw [conjTranspose_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [conjTranspose_mul, Pi.sub_apply, conjTranspose_sub, (spinOn_isHermitian a 1 k).eq, (spinOn_isHermitian a 2 k).eq, (spinOn_isHermitian a 3 k).eq, sub_mul, mul_sub,
      spinOn_commute a (by decide : (1 : Fin 5) ≠ 3), spinOn_commute a (by decide : (2 : Fin 5) ≠ 3)]
  have h := congrArg (fun A => inner ℂ ψ (toEuclideanLin A ψ)) (double_comm (a := a))
  generalize pairCas a 1 2 = V at *
  generalize pairCas a 2 3 = W at *
  generalize dot (spinOn a 3) (spinOn a 1 - spinOn a 2) = u at *
  generalize dot (spinOn a 3) (spinOn a 1 + spinOn a 2) = p at *
  have mv : ∀ (A : Op a), Aᴴ = A → ∀ v w : EuclideanSpace ℂ (SpinIndex a), inner ℂ v (toEuclideanLin A w) = inner ℂ (toEuclideanLin A v) w := fun A hA v w => by rw [Form.inner_act, hA]
  simp only [map_sub, map_add, map_smul, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, Form.act_mul, inner_sub_right, inner_add_right, inner_smul_right] at h
  rw [mv V hV ψ (toEuclideanLin V (toEuclideanLin W ψ)), mv V hV ψ (toEuclideanLin W (toEuclideanLin V ψ)), mv W hW ψ (toEuclideanLin V (toEuclideanLin V ψ)), mv V hV ψ (toEuclideanLin u ψ),
    mv u hu ψ (toEuclideanLin V ψ)] at h
  have c1 : (inner ℂ (toEuclideanLin W ψ) (toEuclideanLin V (toEuclideanLin V ψ)) : ℂ).re = (inner ℂ (toEuclideanLin V ψ) (toEuclideanLin V (toEuclideanLin W ψ)) : ℂ).re := by
    rw [mv V hV (toEuclideanLin W ψ), ← inner_conj_symm, Complex.conj_re]
  have c2 : (inner ℂ (toEuclideanLin u ψ) (toEuclideanLin V ψ) : ℂ).re = (inner ℂ (toEuclideanLin V ψ) (toEuclideanLin u ψ) : ℂ).re := by rw [← inner_conj_symm, Complex.conj_re]
  have h2 := congrArg Complex.re h
  have h3 : (4 * (cas (a 1) - cas (a 2)) * inner ℂ ψ (toEuclideanLin p ψ) : ℂ) = 2 * ((2 * (cas (a 1) - cas (a 2))) * inner ℂ ψ (toEuclideanLin p ψ)) := by ring
  rw [h3] at h2
  generalize (2 * (cas (a 1) - cas (a 2))) * inner ℂ ψ (toEuclideanLin p ψ) = r at *
  simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at h2 ⊢
  linarith

end PairingMeasurements.StateQuad
