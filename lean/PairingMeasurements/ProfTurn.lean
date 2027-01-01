/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3, the exact part: the reflection and the rotation act on the states of a level (`reflect`, `rotate`), and on a simple
state the operator `(J₁ + J₅)²` has the same mean as `J₁² / 2 + J₅²` (`cas_mean`).
-/
import PairingMeasurements.ProfMove
import ThreePairings.WordGeom

namespace PairingMeasurements.Prof

open Matrix Finset VolumeGap ConservedQuantity ThreePairings

variable {a : Fin 5 → ℕ} {ρ : Equiv.Perm (Fin 5)} {P : Op a}

/-- The reflection of the outer edges. -/
def refl : Equiv.Perm (Fin 5) := Equiv.swap 1 3

/-- The rotation of the outer edges. -/
def rot : Equiv.Perm (Fin 5) := Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

lemma spins_refl (S b : ℕ) : spins S 0 b ∘ refl = spins S 0 b := by funext i; fin_cases i <;> rfl

lemma spins_rot (S b : ℕ) : spins S 0 b ∘ rot = spins S 0 b := by funext i; fin_cases i <;> rfl

lemma refl_T (h : Moving a refl P) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : act (opT a) (act P v) = -act P (act (opT a) v) := by
  have h1 : P * tripleProduct a 0 1 2 = tripleProduct a 0 3 2 * P := h.triple 0 3 2
  have h2 : P * tripleProduct a 0 3 4 = tripleProduct a 0 1 4 * P := h.triple 0 1 4
  have h3 : P * opT a = (tripleProduct a 0 3 2 + tripleProduct a 0 1 4) * P := by unfold opT; rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
  rw [← MeanC.act_comp P, h3, MeanC.act_comp, opT_turn (h.inv hv), neg_neg]

lemma rot_T (h : Moving a rot P) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : act (opT a) (act P v) = act P (act (opT a) v) := by
  have h1 : P * tripleProduct a 0 2 3 = tripleProduct a 0 1 2 * P := h.triple 0 1 2
  have h2 : P * tripleProduct a 0 4 1 = tripleProduct a 0 3 4 * P := h.triple 0 3 4
  have h3 : opT a * P = P * -(tripleProduct a 0 3 2 + tripleProduct a 0 1 4) := by
    rw [tripleProduct_swap (a := a) (I := 0) (K := 3) (L := 2) (by decide), tripleProduct_swap (a := a) (I := 0) (K := 1) (L := 4) (by decide)]
    unfold opT; rw [neg_add, neg_neg, neg_neg, Matrix.mul_add, Matrix.add_mul, h1, h2]
  have h4 := opT_turn hv
  rw [← MeanC.act_comp, h3, MeanC.act_comp]
  congr 1
  unfold act at h4 ⊢
  rw [map_neg, LinearMap.neg_apply, h4, neg_neg]

lemma refl_eigen {t : ℝ} (h : Moving a refl P) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : IsUnitEigen a t v) : IsUnitEigen a (-t) (act P v) := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨h.inv h1, (h.norm v).trans h2, ?_⟩
  have h4 := refl_T h h1
  unfold act at h4 ⊢
  rw [h4, smul_neg, ← map_smul, h3, map_smul]
  push_cast
  rw [neg_smul]

lemma rot_eigen {t : ℝ} (h : Moving a rot P) {v : EuclideanSpace ℂ (SpinIndex a)} (hv : IsUnitEigen a t v) : IsUnitEigen a t (act P v) := by
  obtain ⟨h1, h2, h3⟩ := hv
  refine ⟨h.inv h1, (h.norm v).trans h2, ?_⟩
  have h4 := rot_T h h1
  unfold act at h4 ⊢
  rw [h4, ← map_smul, h3, map_smul]

/-- **The reflection on the states of a level.** -/
theorem reflect (S b : ℕ) : ∃ P : Op (spins S 0 b), Moving (spins S 0 b) refl P ∧ ∀ i ψ, IsState S 0 b i ψ → IsState S 0 b i (act P ψ) := by
  obtain ⟨P, h⟩ := exists_moving refl (spins_refl S b)
  exact ⟨P, h, fun i ψ hψ => hψ.elim (fun h1 => Or.inr (refl_eigen h h1)) fun h1 => Or.inl (by have := refl_eigen h h1; rwa [neg_neg] at this)⟩

lemma dot_sum {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ invariantSpace a) : act (∑ K, spinDot a 0 K) v = 0 := by
  have e : ∑ K, spinDot a 0 K = ∑ k : Fin 3, spinOn a 0 k * tot a k := by
    unfold spinDot tot
    rw [sum_comm]
    exact sum_congr rfl fun k _ => (Matrix.mul_sum _ _ _).symm
  rw [e]
  unfold act
  rw [map_sum, LinearMap.sum_apply]
  refine sum_eq_zero fun k _ => ?_
  change act (_ * _) v = 0
  rw [MeanC.act_comp, show act (tot a k) v = 0 from mem_invariantSpace.1 hv k]
  exact map_zero _

lemma Moving.dot (h : Moving a ρ P) (I K : Fin 5) : P * spinDot a (ρ I) (ρ K) = spinDot a I K * P := by
  unfold spinDot
  rw [Matrix.mul_sum, Matrix.sum_mul]
  exact sum_congr rfl fun k _ => mul_two (h.move I k) (h.move K k)

lemma Moving.inner (h : Moving a ρ P) (v w : EuclideanSpace ℂ (SpinIndex a)) : inner ℂ (act P v) (act P w) = inner ℂ v w := by
  have e : act Pᴴ (act P v) = v := by rw [← MeanC.act_comp, h.unit]; simp [act]
  exact (inner_adjoint (A := P) (act P v) w).trans (congrArg (fun u => Inner.inner ℂ u w) e)

lemma cas_dot (I K : Fin 5) (h : I ≠ K) : pairCas a I K = spinDot a I I + spinDot a K K + (2 : ℂ) • spinDot a I K := by
  unfold pairCas spinDot
  rw [smul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun k _ => ?_
  have := spinOn_commute a h k k
  rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, ← this, two_smul]
  abel

lemma dot_self (I : Fin 5) : spinDot a I I = (casR (a I) : ℂ) • 1 := by
  unfold spinDot
  rw [spinOn_casimir]
  congr 1
  unfold casR; push_cast; ring

/-- **The mean of the Casimir operator of the edges `1` and `5`.** -/
theorem cas_mean {S b : ℕ} {t : ℝ} {ψ : EuclideanSpace ℂ (SpinIndex (spins S 0 b))} (hψ : IsUnitEigen (spins S 0 b) t ψ)
    (hs : ∀ φ ∈ invariantSpace (spins S 0 b), (8 : ℂ) • toEuclideanLin (opT (spins S 0 b)) φ = (t : ℂ) • φ → ∃ c : ℂ, φ = c • ψ) :
    inner ℂ ψ (act (pairCas (spins S 0 b) 0 4) ψ) = ((casR S / 2 + casR b : ℝ) : ℂ) := by
  obtain ⟨P, h⟩ := exists_moving rot (spins_rot S b)
  have hP := rot_eigen h hψ
  obtain ⟨c, hc⟩ := hs _ hP.1 hP.2.2
  have hc1 : ‖c‖ = 1 := by
    have := hP.2.1
    rwa [hc, norm_smul, hψ.2.1, mul_one] at this
  have hcc : star c * c = 1 := by rw [Complex.star_def, Complex.conj_mul', hc1]; simp
  have h1 : inner ℂ ψ ψ = (1 : ℂ) := by rw [inner_self_eq_norm_sq_to_K, hψ.2.1]; simp
  obtain ⟨m, hm⟩ : ∃ m : Fin 5 → ℂ, ∀ K, m K = inner ℂ ψ (act (spinDot (spins S 0 b) 0 K) ψ) := ⟨_, fun _ => rfl⟩
  have key : ∀ K, m (rot K) = m K := fun K => by
    have e := h.dot 0 K
    rw [show rot 0 = 0 from by decide] at e
    rw [hm, hm, ← h.inner, ← MeanC.act_comp, e, MeanC.act_comp, hc]
    unfold act
    rw [map_smul, inner_smul_left, inner_smul_right, ← mul_assoc]
    change star c * c * _ = _
    rw [hcc, one_mul]
  have k1 : m 2 = m 1 := key 1
  have k2 : m 3 = m 2 := key 2
  have k3 : m 4 = m 3 := key 3
  have h0 : m 0 = casR S := by
    rw [hm, dot_self]
    unfold act
    rw [map_smul, LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply, inner_smul_right, h1, mul_one]; rfl
  have hsum : ∑ K, m K = 0 := by
    simp only [hm]
    rw [← inner_sum]
    have := dot_sum hψ.1
    unfold act at this ⊢
    rw [map_sum, LinearMap.sum_apply] at this
    rw [this, inner_zero_right]
  rw [Fin.sum_univ_five, h0, k3, k2, k1] at hsum
  have h4 : m 4 = -(casR S : ℂ) / 4 := by rw [k3, k2, k1]; linear_combination hsum / 4
  rw [cas_dot 0 4 (by decide), dot_self, dot_self]
  have h5 := hm 4
  unfold act at h5 ⊢
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, toLpLin_one, LinearMap.id_apply, inner_add_right, inner_smul_right, h1, mul_one]
  rw [← h5, h4]
  have e1 : casR (spins S 0 b 0) = casR S := rfl
  have e2 : casR (spins S 0 b 4) = casR b := rfl
  rw [e1, e2]; push_cast; ring

end PairingMeasurements.Prof
