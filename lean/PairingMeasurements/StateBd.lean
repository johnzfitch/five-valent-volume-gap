/-
"What the Three Pairings Measure" (`digammas.tex`), the proof of Theorem 1.1: bounds for the operators of the edges and for their commutators with the total spin of a pair
(`pair_form`).
-/
import PairingMeasurements.StateQuad

namespace PairingMeasurements.StateQuad

open Matrix Finset VolumeGap ConservedQuantity Racah

variable {a : Fin 5 → ℕ}

/-- `‖A φ‖ ≤ β ‖φ‖`. -/
def Bd (A : Op a) (β : ℝ) : Prop := ∀ φ : EuclideanSpace ℂ (SpinIndex a), ‖toEuclideanLin A φ‖ ≤ β * ‖φ‖

lemma Bd.mono {A : Op a} {β γ : ℝ} (h : Bd A β) (hγ : β ≤ γ) : Bd A γ := fun φ => (h φ).trans (mul_le_mul_of_nonneg_right hγ (norm_nonneg _))

lemma Bd.zero {β : ℝ} (hβ : 0 ≤ β) : Bd (0 : Op a) β := fun φ => by rw [map_zero, LinearMap.zero_apply, norm_zero]; positivity

lemma Bd.add {A B : Op a} {β γ : ℝ} (h : Bd A β) (h' : Bd B γ) : Bd (A + B) (β + γ) := fun φ => by
  rw [Form.act_add, add_mul]; exact (norm_add_le _ _).trans (add_le_add (h φ) (h' φ))

lemma Bd.sub {A B : Op a} {β γ : ℝ} (h : Bd A β) (h' : Bd B γ) : Bd (A - B) (β + γ) := fun φ => by
  rw [act_sub, add_mul]; exact (norm_sub_le _ _).trans (add_le_add (h φ) (h' φ))

lemma Bd.mul {A B : Op a} {β γ : ℝ} (h : Bd A β) (h' : Bd B γ) (hβ : 0 ≤ β) : Bd (A * B) (β * γ) := fun φ => by
  rw [Form.act_mul, mul_assoc]; exact (h _).trans (mul_le_mul_of_nonneg_left (h' φ) hβ)

lemma Bd.smul {A : Op a} {β : ℝ} (h : Bd A β) (c : ℂ) : Bd (c • A) (‖c‖ * β) := fun φ => by
  rw [act_smul, norm_smul, mul_assoc]; exact mul_le_mul_of_nonneg_left (h φ) (norm_nonneg _)

lemma Bd.dot {X Y : Fin 3 → Op a} {β γ : ℝ} (h : ∀ k, Bd (X k) β) (h' : ∀ k, Bd (Y k) γ) (hβ : 0 ≤ β) : Bd (dot X Y) (3 * (β * γ)) := fun φ => by
  rw [dot_eq]
  refine ((((h 0).mul (h' 0) hβ).add ((h 1).mul (h' 1) hβ)).add ((h 2).mul (h' 2) hβ)).mono ?_ φ
  linarith

/-- The commutators with the three components of `K`. -/
def Cd (K : Fin 3 → Op a) (A : Op a) (β : ℝ) : Prop := ∀ k, Bd (K k * A - A * K k) β

lemma Cd.add {K : Fin 3 → Op a} {A B : Op a} {β γ : ℝ} (h : Cd K A β) (h' : Cd K B γ) : Cd K (A + B) (β + γ) := fun k => by
  rw [show K k * (A + B) - (A + B) * K k = (K k * A - A * K k) + (K k * B - B * K k) by noncomm_ring]; exact (h k).add (h' k)

lemma Cd.sub {K : Fin 3 → Op a} {A B : Op a} {β γ : ℝ} (h : Cd K A β) (h' : Cd K B γ) : Cd K (A - B) (β + γ) := fun k => by
  rw [show K k * (A - B) - (A - B) * K k = (K k * A - A * K k) - (K k * B - B * K k) by noncomm_ring]; exact (h k).sub (h' k)

lemma Cd.mul {K : Fin 3 → Op a} {A B : Op a} {β γ β' γ' : ℝ} (h : Cd K A β) (h' : Cd K B γ) (hA : Bd A β') (hB : Bd B γ') (hβ : 0 ≤ β) (hβ' : 0 ≤ β') : Cd K (A * B) (β * γ' + β' * γ) := fun k => by
  rw [show K k * (A * B) - A * B * K k = (K k * A - A * K k) * B + A * (K k * B - B * K k) by noncomm_ring]; exact ((h k).mul hB hβ).add (hA.mul (h' k) hβ')

lemma Cd.dot {K X Y : Fin 3 → Op a} {β γ β' γ' : ℝ} (h : ∀ k, Cd K (X k) β) (h' : ∀ k, Cd K (Y k) γ) (hA : ∀ k, Bd (X k) β') (hB : ∀ k, Bd (Y k) γ') (hβ : 0 ≤ β) (hβ' : 0 ≤ β') :
    Cd K (dot X Y) (3 * (β * γ' + β' * γ)) := fun k => by
  rw [dot_eq]
  have e := fun j => (h j).mul (h' j) (hA j) (hB j) hβ hβ'
  exact ((((e 0).add (e 1)).add (e 2)) k).mono (by linarith)

/-- A component of the spin of an edge. -/
lemma bd_spin (I : Fin 5) (k : Fin 3) : Bd (spinOn a I k) ((a I : ℝ) / 2 + 1) := fun φ => by
  have h1 : ∀ l, inner ℂ φ (toEuclideanLin (spinOn a I l) (toEuclideanLin (spinOn a I l) φ)) = ((‖toEuclideanLin (spinOn a I l) φ‖ ^ 2 : ℝ) : ℂ) := fun l => by
    rw [Form.inner_act, (spinOn_isHermitian a I l).eq, inner_self_eq_norm_sq_to_K]; push_cast; rfl
  have h2 := congrArg (fun v => inner ℂ φ v) (dot_self I φ)
  simp only [act_dot, inner_sum, h1, inner_smul_right, inner_self_eq_norm_sq_to_K] at h2
  have h3 : ∑ l, ‖toEuclideanLin (spinOn a I l) φ‖ ^ 2 = ((a I : ℝ) / 2 * ((a I : ℝ) / 2 + 1)) * ‖φ‖ ^ 2 := by
    apply Complex.ofReal_injective
    unfold cas at h2
    push_cast at h2 ⊢; exact h2
  have h4 := single_le_sum (f := fun l => ‖toEuclideanLin (spinOn a I l) φ‖ ^ 2) (fun l _ => sq_nonneg _) (mem_univ k)
  have ha : (0 : ℝ) ≤ a I := (a I).cast_nonneg
  refine le_of_sq_le_sq ((h4.trans h3.le).trans ?_) (by positivity)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

/-- Two components of one edge. -/
lemma comm_spin (I : Fin 5) (k l : Fin 3) : spinOn a I k * spinOn a I l - spinOn a I l * spinOn a I k = 0 ∨
    ∃ (m : Fin 3) (c : ℂ), ‖c‖ = 1 ∧ spinOn a I k * spinOn a I l - spinOn a I l * spinOn a I k = c • spinOn a I m := by
  have h := fun k => spinOn_comm a I k
  have hd : l = k ∨ l = k + 1 ∨ k = l + 1 := by revert k l; decide
  rcases hd with rfl | rfl | rfl
  · exact Or.inl (sub_self _)
  · exact Or.inr ⟨k + 2, Complex.I, Complex.norm_I, h k⟩
  · exact Or.inr ⟨l + 2, -Complex.I, by rw [norm_neg, Complex.norm_I], by rw [neg_smul, ← h l, neg_sub]⟩

lemma bd_comm (I : Fin 5) (k l : Fin 3) : Bd (spinOn a I k * spinOn a I l - spinOn a I l * spinOn a I k) ((a I : ℝ) / 2 + 1) := by
  rcases comm_spin (a := a) I k l with h | ⟨m, c, hc, h⟩
  · rw [h]; exact Bd.zero (by positivity)
  · rw [h]; exact ((bd_spin I m).smul c).mono (by rw [hc, one_mul])

/-- The commutators of the total spin of a pair with an edge. -/
lemma cd_spin {I K : Fin 5} (hIK : I ≠ K) (J : Fin 5) (l : Fin 3) : Cd (spinOn a I + spinOn a K) (spinOn a J l) ((a J : ℝ) / 2 + 1) := fun k => by
  have e : (spinOn a I + spinOn a K) k * spinOn a J l - spinOn a J l * (spinOn a I + spinOn a K) k =
      (spinOn a I k * spinOn a J l - spinOn a J l * spinOn a I k) + (spinOn a K k * spinOn a J l - spinOn a J l * spinOn a K k) := by rw [Pi.add_apply]; noncomm_ring
  have z : ∀ {I : Fin 5}, I ≠ J → spinOn a I k * spinOn a J l - spinOn a J l * spinOn a I k = 0 := fun h => by rw [spinOn_commute a h, sub_self]
  rw [e]
  by_cases h1 : I = J
  · subst h1; rw [z hIK.symm, add_zero]; exact bd_comm I k l
  · rw [z h1, zero_add]
    by_cases h2 : K = J
    · subst h2; exact bd_comm K k l
    · rw [z h2]; exact Bd.zero (by positivity)

/-- `⟨K² ψ, B ψ⟩`, by the three components of `K`. -/
theorem pair_form {K : Fin 3 → Op a} (hK : ∀ k, (K k)ᴴ = K k) {B : Op a} {β γ : ℝ} (hγ : 0 ≤ γ) (h : Bd B β) (h' : Cd K B γ) (ψ : EuclideanSpace ℂ (SpinIndex a)) :
    ‖(inner ℂ (toEuclideanLin (dot K K) ψ) (toEuclideanLin B ψ) : ℂ)‖ ≤ (β + γ) * (∑ k, ‖toEuclideanLin (K k) ψ‖ ^ 2) + 3 * γ * ‖ψ‖ ^ 2 := by
  have e : inner ℂ (toEuclideanLin (dot K K) ψ) (toEuclideanLin B ψ) = ∑ k, inner ℂ (toEuclideanLin (K k) ψ) (toEuclideanLin (K k) (toEuclideanLin B ψ)) := by
    rw [act_dot, sum_inner]
    exact sum_congr rfl fun k _ => by rw [Form.inner_act (K k), hK]
  have h1 : ∀ k, ‖(inner ℂ (toEuclideanLin (K k) ψ) (toEuclideanLin (K k) (toEuclideanLin B ψ)) : ℂ)‖ ≤ (β + γ) * ‖toEuclideanLin (K k) ψ‖ ^ 2 + γ * ‖ψ‖ ^ 2 := fun k => by
    have e2 : toEuclideanLin (K k) (toEuclideanLin B ψ) = toEuclideanLin B (toEuclideanLin (K k) ψ) + toEuclideanLin (K k * B - B * K k) ψ := by
      rw [act_sub, Form.act_mul, Form.act_mul]; abel
    have h2 : ‖toEuclideanLin (K k) (toEuclideanLin B ψ)‖ ≤ β * ‖toEuclideanLin (K k) ψ‖ + γ * ‖ψ‖ := by rw [e2]; exact (norm_add_le _ _).trans (add_le_add (h _) (h' k ψ))
    refine (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans ?_)
    have h3 := mul_nonneg hγ (sq_nonneg (‖toEuclideanLin (K k) ψ‖ - ‖ψ‖))
    have h4 := mul_nonneg hγ (sq_nonneg ‖toEuclideanLin (K k) ψ‖)
    have h5 := mul_nonneg hγ (sq_nonneg ‖ψ‖)
    nlinarith
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => h1 k).trans (le_of_eq ?_))
  rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin]; simp only [nsmul_eq_mul]; push_cast; ring

end PairingMeasurements.StateQuad
