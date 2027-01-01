/-
The operator `D` on one sector as a hermitian matrix, and the frozen counts in terms of it.
-/
import PairingMeasurements.SpecCount
import PairingMeasurements.WavePhys
import PairingMeasurements.FrameEnergy

namespace PairingMeasurements.Spec

open Finset Module Radial SectorRow Wave PairingMeasurements.Frame

variable {D : Dat} {P : ℕ → ℕ → ℝ}

/-- A vector of coordinates as a function on `ℕ`. -/
def ex {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : ℕ) : ℂ := if h : i < n then v ⟨i, h⟩ else 0

lemma ex_fin {n : ℕ} (v : EuclideanSpace ℂ (Fin n)) (i : Fin n) : ex v i = v i := by unfold ex; rw [dite_eq_left i.2]

lemma sum_ex {n : ℕ} {M : Type*} [AddCommMonoid M] (f : ℕ → M) : ∑ i ∈ range n, f i = ∑ i : Fin n, f i := (Fin.sum_univ_eq_sum_range f n).symm

lemma nsq_ex (v : EuclideanSpace ℂ (Fin D.n)) : nsq D (ex v) = ‖v‖ ^ 2 := by
  unfold nsq
  rw [sum_ex, EuclideanSpace.norm_sq_eq]; exact sum_congr rfl fun i _ => by rw [ex_fin]

/-- The matrix of `log (1 + l) + log (1 + k) - L`. -/
noncomputable def mt (D : Dat) (P : ℕ → ℕ → ℝ) (L : ℝ) : Matrix (Fin D.n) (Fin D.n) ℂ := fun i j =>
  (((if i = j then Real.log (1 + D.ell i) - L else 0) + ∑ κ ∈ range D.n, Real.log (1 + D.kay κ) * (om D P i κ * om D P j κ) : ℝ) : ℂ)

lemma mt_herm (L : ℝ) : (mt D P L).IsHermitian := by
  ext i j
  rw [Matrix.conjTranspose_apply, mt, mt, Complex.star_def, Complex.conj_ofReal]
  congr 2
  · by_cases h : i = j
    · subst h; rfl
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  · exact sum_congr rfl fun κ _ => by ring

/-- The operator. -/
noncomputable def opT (D : Dat) (P : ℕ → ℕ → ℝ) (L : ℝ) : EuclideanSpace ℂ (Fin D.n) →ₗ[ℂ] EuclideanSpace ℂ (Fin D.n) := Matrix.toEuclideanLin (mt D P L)

lemma opT_inner (L : ℝ) (u : ℕ → ℂ) (v : EuclideanSpace ℂ (Fin D.n)) : inner ℂ (WithLp.toLp 2 fun i : Fin D.n => star (u i)) (opT D P L v) = B D P L u (ex v) := by
  have e1 : inner ℂ (WithLp.toLp 2 fun i : Fin D.n => star (u i)) (opT D P L v) = ∑ i : Fin D.n, ∑ j : Fin D.n, u i * (mt D P L i j * ex v j) := by
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    have : (opT D P L v) i = ∑ j, mt D P L i j * ex v j := by
      unfold opT
      rw [Matrix.toLpLin_apply]
      change ∑ j, mt D P L i j * v j = _
      exact sum_congr rfl fun j _ => by rw [ex_fin]
    rw [this, RCLike.inner_apply, mul_comm]; simp
  rw [e1]
  have e2 : ∀ i j : Fin D.n, u i * (mt D P L i j * ex v j) = (if i = j then ((Real.log (1 + D.ell i) - L : ℝ) : ℂ) * (u i * ex v j) else 0) +
      ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * ex v j)) := fun i j => by
    unfold mt
    have : ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * ex v j)) = ((∑ κ ∈ range D.n, Real.log (1 + D.kay κ) * (om D P i κ * om D P j κ) : ℝ) : ℂ) * (u i * ex v j) := by
      rw [Complex.ofReal_sum, sum_mul]; exact sum_congr rfl fun κ _ => by push_cast; ring
    rw [this]
    split_ifs <;> push_cast <;> ring
  simp only [e2, sum_add_distrib, sum_ite_eq, mem_univ, ite_true]
  unfold B
  have e3 : ∑ i : Fin D.n, ∑ j : Fin D.n, ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * ex v j)) =
      ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (tv D P u κ * tv D P (ex v) κ) := by
    have : ∀ i : Fin D.n, ∑ j : Fin D.n, ∑ κ ∈ range D.n, (Real.log (1 + D.kay κ) : ℂ) * (((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * ex v j)) =
        ∑ κ ∈ range D.n, ∑ j : Fin D.n, (Real.log (1 + D.kay κ) : ℂ) * (((om D P i κ : ℂ) * u i) * ((om D P j κ : ℂ) * ex v j)) := fun i => sum_comm
    simp only [this]
    rw [sum_comm]
    refine sum_congr rfl fun κ _ => ?_
    unfold tv
    rw [sum_ex, sum_ex, sum_mul_sum, mul_sum]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  rw [e3, sum_ex (n := D.n) (f := fun i => (Real.log (1 + D.ell i) : ℂ) * (u i * ex v i)), sum_ex (n := D.n) (f := fun i => u i * ex v i)]
  have e4 : ∑ i : Fin D.n, ((Real.log (1 + D.ell i) - L : ℝ) : ℂ) * (u i * ex v i) = ∑ i : Fin D.n, (Real.log (1 + D.ell i) : ℂ) * (u i * ex v i) - L * ∑ i : Fin D.n, u i * ex v i := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by push_cast; ring
  rw [e4]; ring

/-- The form on the diagonal is the energy. -/
lemma opT_form (L : ℝ) (v : EuclideanSpace ℂ (Fin D.n)) : (inner ℂ v (opT D P L v)).re = En D P L (ex v) := by
  have h := opT_inner (P := P) L (fun i => star (ex v i)) v
  have e : (WithLp.toLp 2 fun i : Fin D.n => star (star (ex v i))) = v := by ext i; simp [ex_fin]
  rw [e] at h
  rw [h]
  unfold B En nsq
  have q : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [tv_star, q, ← Complex.ofReal_mul, ← Complex.ofReal_sum, ← Complex.ofReal_add, ← Complex.ofReal_sub, Complex.ofReal_re]

/-- The spectral decomposition of the sector. -/
theorem exists_dia (L : ℝ) : ∃ (w : OrthonormalBasis (Fin D.n) ℂ (EuclideanSpace ℂ (Fin D.n))) (e : Fin D.n → ℝ), Dia (opT D P L) w e := by
  have h : (opT D P L).IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.2 (mt_herm L)
  exact ⟨h.eigenvectorBasis finrank_euclideanSpace_fin, h.eigenvalues finrank_euclideanSpace_fin, h, fun j => h.apply_eigenvectorBasis finrank_euclideanSpace_fin j⟩

end PairingMeasurements.Spec
