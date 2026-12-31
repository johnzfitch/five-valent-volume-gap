/-
Lemma 4.1 of "The Volume Gap at Five-Valent Vertices": the unitary that permutes the tensor factors
carries the triple products of the vertex `a` to those of the relabelled vertex `a ∘ π`.
-/
import VolumeGap.NormalFormAlgebra

namespace VolumeGap

open Matrix Finset

variable {n : ℕ} (a : Fin n → ℕ) (π : Equiv.Perm (Fin n))

/-- The relabelling of the states, `p ↦ p ∘ π`. -/
def stateEquiv : SpinIndex a ≃ SpinIndex (a ∘ π) :=
  (Equiv.piCongrLeft (fun I => Fin (a I + 1)) π).symm

lemma stateEquiv_apply (p : SpinIndex a) (I : Fin n) : stateEquiv a π p I = p (π I) := rfl

/-- The unitary that permutes the tensor factors. -/
noncomputable def stateUnitary :
    EuclideanSpace ℂ (SpinIndex a) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (SpinIndex (a ∘ π)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (stateEquiv a π)

/-- The conjugation by `stateUnitary`. -/
noncomputable def moveMatrix : Matrix (SpinIndex a) (SpinIndex a) ℂ ≃ₐ[ℂ]
    Matrix (SpinIndex (a ∘ π)) (SpinIndex (a ∘ π)) ℂ :=
  reindexAlgEquiv ℂ ℂ (stateEquiv a π)

lemma stateUnitary_apply (M : Matrix (SpinIndex a) (SpinIndex a) ℂ)
    (ψ : EuclideanSpace ℂ (SpinIndex a)) :
    stateUnitary a π (toEuclideanLin M ψ) =
      toEuclideanLin (moveMatrix a π M) (stateUnitary a π ψ) := by
  ext q
  change ∑ p, M ((stateEquiv a π).symm q) p * ψ p = ∑ p, M ((stateEquiv a π).symm q)
    ((stateEquiv a π).symm p) * ψ ((stateEquiv a π).symm p)
  exact ((stateEquiv a π).symm.sum_comp fun p => M ((stateEquiv a π).symm q) p * ψ p).symm

lemma moveMatrix_spinOn (I : Fin n) (k : Fin 3) :
    moveMatrix a π (spinOn a (π I) k) = spinOn (a ∘ π) I k := by
  ext p q
  obtain ⟨p, rfl⟩ := (stateEquiv a π).surjective p
  obtain ⟨q, rfl⟩ := (stateEquiv a π).surjective q
  change spinOn a (π I) k ((stateEquiv a π).symm _) ((stateEquiv a π).symm _) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  have h : (∀ L, L ≠ π I → p L = q L) ↔ ∀ L, L ≠ I → stateEquiv a π p L = stateEquiv a π q L :=
    ⟨fun h L hL => h (π L) fun h' => hL (π.injective h'), fun h L hL => by
      obtain ⟨L, rfl⟩ := π.surjective L
      exact h L fun h' => hL (by rw [h'])⟩
  unfold spinOn
  by_cases hp : ∀ L, L ≠ π I → p L = q L
  · rw [ite_eq_left hp, ite_eq_left (h.1 hp)]; rfl
  · rw [ite_eq_right hp, ite_eq_right fun h' => hp (h.2 h')]

lemma moveMatrix_tripleProduct (I K L : Fin n) :
    moveMatrix a π (tripleProduct a (π I) (π K) (π L)) = tripleProduct (a ∘ π) I K L := by
  unfold tripleProduct
  simp only [map_sum, map_mul, map_sub, moveMatrix_spinOn]

lemma moveMatrix_total (k : Fin 3) :
    moveMatrix a π (∑ I, spinOn a I k) = ∑ I, spinOn (a ∘ π) I k := by
  rw [← Equiv.sum_comp π, map_sum]
  exact Finset.sum_congr rfl fun I _ => moveMatrix_spinOn a π I k

lemma stateUnitary_mem {ψ : EuclideanSpace ℂ (SpinIndex a)} :
    stateUnitary a π ψ ∈ invariantSpace (a ∘ π) ↔ ψ ∈ invariantSpace a := by
  rw [mem_invariantSpace, mem_invariantSpace]
  refine forall_congr' fun k => ?_
  rw [← moveMatrix_total, ← stateUnitary_apply]
  exact (stateUnitary a π).map_eq_zero_iff

lemma stateUnitary_map :
    (invariantSpace a).map (stateUnitary a π).toLinearEquiv.toLinearMap =
      invariantSpace (a ∘ π) := by
  ext φ
  constructor
  · rintro ⟨ψ, hψ, rfl⟩
    exact (stateUnitary_mem a π).2 hψ
  · intro h
    refine ⟨(stateUnitary a π).symm φ, ?_, (stateUnitary a π).apply_symm_apply φ⟩
    rw [← (stateUnitary a π).apply_symm_apply φ] at h
    exact (stateUnitary_mem a π).1 h

/-! ### The sum over the triples -/

/-- For a function that is symmetric in three different edges and vanishes if two agree, the sum over
all ordered triples is six times the sum over `I < K < L`. -/
lemma sum_ordered {M : Type*} [AddCommGroup M] (F : Fin n → Fin n → Fin n → M)
    (h1 : ∀ I K L, F K I L = F I K L) (h2 : ∀ I K L, F I L K = F I K L)
    (h0 : ∀ I K, F I I K = 0) :
    ∑ I, ∑ K, ∑ L, F I K L = 6 • ∑ I, ∑ K, ∑ L, if I < K ∧ K < L then F I K L else 0 := by
  let g : Fin n → Fin n → Fin n → M := fun I K L => if I < K ∧ K < L then F I K L else 0
  have h0' : ∀ I K, F K I I = 0 := fun I K => by rw [← h1, h2, ← h1, h0]
  have key : ∀ I K L, F I K L = g I K L + g I L K + g K I L + g K L I + g L I K + g L K I := by
    intro I K L
    have e1 := h2 I K L
    have e2 := h1 I K L
    have e3 : F K L I = F I K L := by rw [h2, h1]
    have e4 : F L I K = F I K L := by rw [h1, h2]
    have e5 : F L K I = F I K L := by rw [h2, h1, h2]
    simp only [g, e1, e2, e3, e4, e5]
    rcases lt_trichotomy I K with h | h | h <;> rcases lt_trichotomy K L with h' | h' | h' <;>
      rcases lt_trichotomy I L with h'' | h'' | h'' <;>
      first
      | omega
      | (subst h; simp [h0])
      | (subst h'; simp [h0'])
      | (subst h''; rw [← e1]; simp [h0])
      | simp [h, h', h'', h.not_gt, h'.not_gt, h''.not_gt]
  have s1 : ∑ I, ∑ K, ∑ L, g I L K = ∑ I, ∑ K, ∑ L, g I K L :=
    Finset.sum_congr rfl fun I _ => Finset.sum_comm
  have s2 : ∑ I, ∑ K, ∑ L, g K I L = ∑ I, ∑ K, ∑ L, g I K L := Finset.sum_comm
  have s3 : ∑ I, ∑ K, ∑ L, g K L I = ∑ I, ∑ K, ∑ L, g I K L := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
  have s4 : ∑ I, ∑ K, ∑ L, g L I K = ∑ I, ∑ K, ∑ L, g I K L := by
    rw [← s2]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
  have s5 : ∑ I, ∑ K, ∑ L, g L K I = ∑ I, ∑ K, ∑ L, g I K L := by
    rw [← s3]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_comm
  change _ = 6 • ∑ I, ∑ K, ∑ L, g I K L
  simp only [key, Finset.sum_add_distrib, s1, s2, s3, s4, s5]
  abel

/-- **Lemma 4.1.** The unitary carries `Q` with the coefficients `ε` to `Q` with the relabelled
coefficients, if `ε` alternates. -/
theorem moveMatrix_volumeQ (ε : Fin n → Fin n → Fin n → ℝ) (h1 : ∀ I K L, ε K I L = -ε I K L)
    (h2 : ∀ I K L, ε I L K = -ε I K L) :
    moveMatrix a π (volumeQ a ε) = volumeQ (a ∘ π) fun I K L => ε (π I) (π K) (π L) := by
  have key : ∀ (b : Fin n → ℕ) (δ : Fin n → Fin n → Fin n → ℝ), (∀ I K L, δ K I L = -δ I K L) →
      (∀ I K L, δ I L K = -δ I K L) → ∑ I, ∑ K, ∑ L,
        ((δ I K L : ℝ) : ℂ) • ((-4 * Complex.I) • tripleProduct b I K L) = 6 • volumeQ b δ := by
    intro b δ h1 h2
    have h0 : ∀ I K, δ I I K = 0 := fun I K => by linarith [h1 I I K]
    have h0' : ∀ I K, δ K I I = 0 := fun I K => by linarith [h2 K I I]
    have h0'' : ∀ I K, δ I K I = 0 := fun I K => by linarith [h2 I K I, h0 I K]
    have s2 : ∀ I K L, ((δ I L K : ℝ) : ℂ) • ((-4 * Complex.I) • tripleProduct b I L K) =
        ((δ I K L : ℝ) : ℂ) • ((-4 * Complex.I) • tripleProduct b I K L) := by
      intro I K L
      by_cases h : K = L
      · subst h; rfl
      · rw [h2, tripleProduct_swap b h]; push_cast; module
    have s3 : ∀ I K L, ((δ K L I : ℝ) : ℂ) • ((-4 * Complex.I) • tripleProduct b K L I) =
        ((δ I K L : ℝ) : ℂ) • ((-4 * Complex.I) • tripleProduct b I K L) := by
      intro I K L
      by_cases h : I = K
      · subst h; simp [h0, h0'']
      by_cases h' : I = L
      · subst h'; simp [h0', h0'']
      rw [h2, h1, neg_neg, ← tripleProduct_cycle b h h']
    refine sum_ordered _ (fun I K L => ?_) s2 (fun I K => by simp [h0])
    rw [s2, s3]
  have h6 : (6 : ℕ) • moveMatrix a π (volumeQ a ε) =
      (6 : ℕ) • volumeQ (a ∘ π) fun I K L => ε (π I) (π K) (π L) := by
    rw [← map_nsmul, ← key a ε h1 h2,
      ← key (a ∘ π) (fun I K L => ε (π I) (π K) (π L)) (fun I K L => h1 _ _ _) (fun I K L => h2 _ _ _)]
    simp only [map_sum, map_smul]
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [← Equiv.sum_comp π]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [← Equiv.sum_comp π]
    exact Finset.sum_congr rfl fun L _ => by rw [moveMatrix_tripleProduct]
  have h6' : (6 : ℂ) • moveMatrix a π (volumeQ a ε) =
      (6 : ℂ) • volumeQ (a ∘ π) fun I K L => ε (π I) (π K) (π L) := by
    simpa only [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat] using h6
  exact smul_right_injective _ (by norm_num : (6 : ℂ) ≠ 0) h6'

end VolumeGap
