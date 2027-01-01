/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.1 for the other two pairings: the exchange of two neighbouring edges turns `D₁` and `D₂` into `D₀` of the new order
(`exists_ex_one`, `exists_ex_two`).
-/
import PairingMeasurements.StateTurnB
import PairingMeasurements.Defs

namespace PairingMeasurements.StateTurn

open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Word ThreePairings.Wave Racah PairingMeasurements.State

variable {a : Fin 5 → ℕ}

/-- The exchange operator at `s = 0` is the sign. -/
lemma ex_sign (a : Fin 5 → ℕ) {I K : Fin 5} (hIK : I ≠ K) : exchangeOp a I K 0 = signOp a I K := by
  rw [exchangeOp_eq]
  unfold signOp pairFun
  refine (matFun_congr _ fun i => ?_)
  obtain ⟨x, h1, h2, h3, -, h4⟩ := spin_eigenvalue a hIK i
  rw [h4]
  have hx : (0 : ℝ) ≤ (x : ℝ) / 2 := by positivity
  have g1 : Complex.Gamma (1 + ((x : ℝ) / 2 : ℝ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by rw [Complex.add_re, Complex.ofReal_re, Complex.one_re]; linarith)
  unfold exFun
  rw [Complex.ofReal_zero, mul_zero, sub_zero, add_zero, div_self g1, mul_one]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, (x : ℤ) - |(a I : ℤ) - a K| = 2 * n := by
    have h5 : ((x : ℤ) - |(a I : ℤ) - a K|) % 2 = 0 := by rcases abs_cases ((a I : ℤ) - a K) with h | h <;> omega
    exact ⟨((x : ℤ) - |(a I : ℤ) - a K|) / 2, by omega⟩
  have hn' : (x : ℝ) / 2 - |(a I : ℝ) - a K| / 2 = n := by
    have : (x : ℝ) - |(a I : ℝ) - a K| = 2 * n := by exact_mod_cast hn
    linarith
  have e : |(a I : ℝ) / 2 - (a K : ℝ) / 2| = |(a I : ℝ) - a K| / 2 := by rw [← sub_div, abs_div, abs_two]
  change _ = ((Real.cos (Real.pi * ((x : ℝ) / 2 - |(a I : ℝ) - a K| / 2)) : ℝ) : ℂ)
  rw [e, hn', mul_comm Real.pi, Real.cos_int_mul_pi]
  rw [show (Real.pi * Complex.I * ((n : ℝ) : ℂ)) = n * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul, Complex.exp_pi_mul_I]
  push_cast; rfl

lemma sign_sq (a : Fin 5 → ℕ) {I K : Fin 5} (hIK : I ≠ K) : signOp a I K * signOp a I K = 1 := by
  have h1 := (exchangeOp_unitary a hIK 0).1
  rw [ex_sign a hIK] at h1
  have h2 : (signOp a I K)ᴴ = signOp a I K := by
    unfold signOp; rw [pairFun_conjTranspose]; congr 1; funext l; exact Complex.conj_ofReal _
  rwa [h2] at h1

/-- What the change of the order does to the three operators. -/
structure Ex (a a' : Fin 5 → ℕ) (k : Fin 3) (U : EuclideanSpace ℂ (SpinIndex a) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex a')) : Prop where
  norm : ∀ v, ‖U v‖ = ‖v‖
  inv : ∀ v ∈ invariantSpace a, U v ∈ invariantSpace a'
  tee : ∀ v ∈ invariantSpace a, toEuclideanLin (opT a') (U v) = U (toEuclideanLin (opT a) v)
  ex : ∀ (f : ℝ → ℂ) v, toEuclideanLin (funX a' 0 f) (U v) = U (toEuclideanLin (funX a k f) v)
  wy : ∀ (L : ℝ) (f : ℝ → ℂ) v, toEuclideanLin (funY a' L 0 f) (U v) = U (toEuclideanLin (funY a L k f) v)
  sec : ∀ (H : ℤ) v, toEuclideanLin (sector a' H) (U v) = U (toEuclideanLin (sector a H) v)

/-- A function of a pair away from the common spin commutes with the sectors. -/
lemma far_comm {I K : Fin 5} (hIK : I ≠ K) (h1 : I ≠ 0) (h2 : I ≠ 4) (h3 : K ≠ 0) (h4 : K ≠ 4) (f g : ℝ → ℂ) : pairFun a I K f * pairFun a 0 4 g = pairFun a 0 4 g * pairFun a I K f := by
  have e : pairCas a I K * pairCas a 0 4 = pairCas a 0 4 * pairCas a I K := by
    rw [pairCas_eq a hIK, pairCas_eq a (by decide : (0 : Fin 5) ≠ 4)]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, StateQuad.dot_dot_comm (spinComm a h1) (spinComm a h2) (spinComm a h3) (spinComm a h4)]
    module
  exact (pairFun_commute a 0 4 (pairFun_commute a I K e _).symm g).symm

/-- The conjugation with the sign. -/
lemma sign_conj {I K : Fin 5} (hIK : I ≠ K) (B : Op a) : exchangeOp a I K 0 * (signOp a I K * B * signOp a I K) = B * exchangeOp a I K 0 := by
  rw [ex_sign a hIK, ← mul_assoc, ← mul_assoc, sign_sq a hIK, one_mul]

/-- The exchange operator commutes with the functions of its pair. -/
lemma ex_comm (a : Fin 5 → ℕ) (I K : Fin 5) (s : ℝ) (f : ℝ → ℂ) : exchangeOp a I K s * pairFun a I K f = pairFun a I K f * exchangeOp a I K s := by
  rw [exchangeOp_eq, pairFun_mul, pairFun_mul]; congr 1; funext l; ring

/-- The exchange of the edges 1 and 2 for the second pairing. -/
theorem exists_ex_one (a : Fin 5 → ℕ) : ∃ U, Ex a (a ∘ extPerm (Equiv.swap 0 1)) 1 U := by
  have hne : (1 : Fin 5) ≠ 2 := by decide
  have r1 : extPerm (Equiv.swap 0 1) 1 = 2 := rfl
  have r2 : extPerm (Equiv.swap 0 1) 2 = 1 := rfl
  have h1 := (exchangeOp_unitary a hne 0).1
  refine ⟨tw a _ (exchangeOp a 1 2 0), tw_norm h1, fun v hv => tw_inv (isScalar_pairFun _ _ _) hv, fun v hv => swap_opT hv, fun f v => ?_, fun L f v => ?_, fun H v => ?_⟩
  · have h3 := pairFun_relabel a (extPerm (Equiv.swap 0 1)) 1 2 fun l => f (Real.log (1 + l))
    rw [r1, r2, pairFun_symm a 2 1] at h3
    exact tw_act h3 (ex_comm a 1 2 0 _) v
  · exact tw_act (pairFun_relabel a (extPerm (Equiv.swap 0 1)) 2 3 fun l => f (Real.log (1 + l) - L)) (sign_conj hne _) v
  · exact tw_act (pairFun_relabel a (extPerm (Equiv.swap 0 1)) 0 4 _) (far_comm hne (by decide) (by decide) (by decide) (by decide) _ _) v

/-- The exchange of the edges 2 and 3 for the third pairing. -/
theorem exists_ex_two (a : Fin 5 → ℕ) : ∃ U, Ex a (a ∘ extPerm (Equiv.swap 1 2)) 2 U := by
  have hne : (2 : Fin 5) ≠ 3 := by decide
  have r1 : extPerm (Equiv.swap 1 2) 2 = 3 := rfl
  have r2 : extPerm (Equiv.swap 1 2) 3 = 2 := rfl
  have h1 := (exchangeOp_unitary a hne 0).1
  have h4 : ∀ u, exchangeOp a 2 3 0 * transfer a u = transferOf a (Equiv.swap 1 2) u * exchangeOp a 2 3 0 := fun u => by
    have key := exchange_four (a := a) hne (L := 4) (N := 1) (by decide) (by decide) (by decide) (by decide) u
    have e1 : transfer a u = (1 / 2 : ℂ) • (lax a 2 u * lax a 3 u * lax a 4 u * lax a 1 u).trace := by
      have := transferOf_rot (a := a) 1 u
      rw [one_mul] at this
      exact (show transfer a u = transferOf a 1 u from rfl).trans this.symm
    have e2 : transferOf a (Equiv.swap 1 2) u = (1 / 2 : ℂ) • (lax a 3 u * lax a 2 u * lax a 4 u * lax a 1 u).trace := (transferOf_rot (a := a) (Equiv.swap 1 2) u).symm
    rw [e1, e2, mul_smul_comm, smul_mul_assoc, key]
  refine ⟨tw a _ (exchangeOp a 2 3 0), tw_norm h1, fun v hv => tw_inv (isScalar_pairFun _ _ _) hv, fun v hv => tw_opT (isScalar_pairFun _ _ _) h4 hv, fun f v => ?_, fun L f v => ?_, fun H v => ?_⟩
  · exact tw_act (pairFun_relabel a (extPerm (Equiv.swap 1 2)) 1 2 fun l => f (Real.log (1 + l))) (sign_conj hne _) v
  · have h3 := pairFun_relabel a (extPerm (Equiv.swap 1 2)) 2 3 fun l => f (Real.log (1 + l) - L)
    rw [r1, r2, pairFun_symm a 3 2] at h3
    exact tw_act h3 (ex_comm a 2 3 0 _) v
  · exact tw_act (pairFun_relabel a (extPerm (Equiv.swap 1 2)) 0 4 _) (far_comm hne (by decide) (by decide) (by decide) (by decide) _ _) v

end PairingMeasurements.StateTurn
