/-
The algebra of the spin matrices of `VolumeGap.Operator`: Hermiticity, `[J^k, J^{k+1}] = i J^{k+2}`,
the Casimir operator, and the fact that different edges commute. "The Volume Gap at Five-Valent
Vertices" uses these throughout Sections 2 and 4.
-/
import VolumeGap.Operator

namespace VolumeGap

open Matrix Finset

/-! ### One spin -/

lemma spinPlus_apply (a : ℕ) (p q : Fin (a + 1)) :
    spinPlus a p q = if (p : ℕ) + 1 = q then ((√((q : ℝ) * ((a : ℝ) + 1 - q)) : ℝ) : ℂ) else 0 := rfl

lemma spinPlus_conjTranspose_apply (a : ℕ) (p q : Fin (a + 1)) :
    (spinPlus a)ᴴ p q =
      if (q : ℕ) + 1 = p then ((√((p : ℝ) * ((a : ℝ) + 1 - p)) : ℝ) : ℂ) else 0 := by
  rw [conjTranspose_apply, spinPlus_apply]
  split_ifs <;> simp

/-- The weight `a/2 - i`. -/
noncomputable def spinWeight (a : ℕ) (i : Fin (a + 1)) : ℂ := (a : ℂ) / 2 - (i : ℕ)

lemma spinMat_two (a : ℕ) : spinMat a 2 = diagonal (spinWeight a) := rfl

lemma spinMat_zero (a : ℕ) : spinMat a 0 = (1 / 2 : ℂ) • (spinPlus a + (spinPlus a)ᴴ) := rfl

lemma spinMat_one (a : ℕ) :
    spinMat a 1 = (1 / (2 * Complex.I) : ℂ) • (spinPlus a - (spinPlus a)ᴴ) := rfl

lemma sqrt_mul_self_link {a i : ℕ} (hi : i ≤ a + 1) :
    ((√((i : ℝ) * ((a : ℝ) + 1 - i)) : ℝ) : ℂ) * ((√((i : ℝ) * ((a : ℝ) + 1 - i)) : ℝ) : ℂ) =
      (i : ℂ) * ((a : ℂ) + 1 - i) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt]
  · push_cast; ring
  · have : (i : ℝ) ≤ a + 1 := by exact_mod_cast hi
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)

/-- `J₊ J₋` is diagonal with the entries `(i + 1)(a - i)`. -/
lemma spinPlus_mul_conjTranspose (a : ℕ) :
    spinPlus a * (spinPlus a)ᴴ =
      diagonal fun i : Fin (a + 1) => (((i : ℕ) : ℂ) + 1) * ((a : ℂ) - (i : ℕ)) := by
  ext p q
  rw [mul_apply, diagonal_apply]
  simp only [spinPlus_apply, spinPlus_conjTranspose_apply]
  by_cases hp : (p : ℕ) + 1 < a + 1
  · rw [Finset.sum_eq_single (⟨p + 1, hp⟩ : Fin (a + 1))]
    · by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_left rfl, ite_eq_left rfl]
        have := sqrt_mul_self_link (a := a) (i := (p : ℕ) + 1) hp.le
        push_cast at this ⊢
        rw [this]; ring
      · rw [ite_eq_right hpq, ite_eq_right (c := (q : ℕ) + 1 = _), mul_zero]
        exact fun h => hpq (Fin.ext (by simpa using h.symm))
    · intro r _ hr
      have : ¬ ((p : ℕ) + 1 = r) := fun h => hr (Fin.ext h.symm)
      simp [this]
    · simp
  · have hpa : (p : ℕ) = a := by have := p.2; omega
    rw [Finset.sum_eq_zero]
    · by_cases hpq : p = q
      · subst hpq; simp [hpa]
      · simp [hpq]
    · intro r _
      have : ¬ ((p : ℕ) + 1 = r) := by have := r.2; omega
      simp [this]

/-- `J₋ J₊` is diagonal with the entries `i (a + 1 - i)`. -/
lemma conjTranspose_mul_spinPlus (a : ℕ) :
    (spinPlus a)ᴴ * spinPlus a =
      diagonal fun i : Fin (a + 1) => ((i : ℕ) : ℂ) * ((a : ℂ) + 1 - (i : ℕ)) := by
  ext p q
  rw [mul_apply, diagonal_apply]
  simp only [spinPlus_apply, spinPlus_conjTranspose_apply]
  by_cases hp : (p : ℕ) = 0
  · rw [Finset.sum_eq_zero]
    · by_cases hpq : p = q
      · subst hpq; simp [hp]
      · simp [hpq]
    · intro r _
      have : ¬ ((r : ℕ) + 1 = p) := by omega
      simp [this]
  · rw [Finset.sum_eq_single (⟨p - 1, by have := p.2; omega⟩ : Fin (a + 1))]
    · have h1 : (p : ℕ) - 1 + 1 = p := by omega
      by_cases hpq : p = q
      · subst hpq
        rw [ite_eq_left h1, ite_eq_left rfl]
        exact sqrt_mul_self_link p.2.le
      · have : ¬ ((p : ℕ) - 1 + 1 = q) := fun h => hpq (Fin.ext (by omega))
        simp [hpq, this]
    · intro r _ hr
      have : ¬ ((r : ℕ) + 1 = p) := fun h => hr (Fin.ext (by simp; omega))
      simp [this]
    · simp

/-- `[J³, J₊] = J₊`. -/
lemma spinMat_two_mul_plus (a : ℕ) :
    spinMat a 2 * spinPlus a - spinPlus a * spinMat a 2 = spinPlus a := by
  ext p q
  rw [spinMat_two, Matrix.sub_apply, diagonal_mul, mul_diagonal, spinPlus_apply]
  split_ifs with h
  · have : ((q : ℕ) : ℂ) = (p : ℕ) + 1 := by rw [← h]; push_cast; ring
    simp only [spinWeight, this]; ring
  · ring

lemma spinMat_isHermitian (a : ℕ) (k : Fin 3) : (spinMat a k).IsHermitian := by
  fin_cases k
  · change (spinMat a 0)ᴴ = spinMat a 0
    rw [spinMat_zero, conjTranspose_smul, conjTranspose_add, conjTranspose_conjTranspose,
      add_comm (spinPlus a)ᴴ]
    simp
  · change (spinMat a 1)ᴴ = spinMat a 1
    rw [spinMat_one, conjTranspose_smul, conjTranspose_sub, conjTranspose_conjTranspose,
      ← neg_sub (spinPlus a), smul_neg, ← neg_smul]
    congr 1
    simp
  · change (spinMat a 2)ᴴ = spinMat a 2
    rw [spinMat_two, diagonal_conjTranspose]
    congr 1
    ext i
    simp [spinWeight]

/-- `[J³, J₋] = -J₋`. -/
lemma spinMat_two_mul_minus (a : ℕ) :
    spinMat a 2 * (spinPlus a)ᴴ - (spinPlus a)ᴴ * spinMat a 2 = -(spinPlus a)ᴴ := by
  have h := congrArg conjTranspose (spinMat_two_mul_plus a)
  rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul,
    (spinMat_isHermitian a 2).eq] at h
  rw [← neg_sub, h]

/-- `[J₊, J₋] = 2 J³`. -/
lemma spinPlus_comm (a : ℕ) :
    spinPlus a * (spinPlus a)ᴴ - (spinPlus a)ᴴ * spinPlus a = (2 : ℂ) • spinMat a 2 := by
  rw [spinPlus_mul_conjTranspose, conjTranspose_mul_spinPlus, spinMat_two, diagonal_sub,
    ← diagonal_smul]
  congr 1
  ext i
  simp only [spinWeight, Pi.smul_apply, smul_eq_mul]
  ring

/-- The commutation relations `[J^k, J^{k+1}] = i J^{k+2}` (indices mod 3). -/
theorem spinMat_comm (a : ℕ) (k : Fin 3) :
    spinMat a k * spinMat a (k + 1) - spinMat a (k + 1) * spinMat a k =
      Complex.I • spinMat a (k + 2) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have h1 := spinPlus_comm a
  have h2 := spinMat_two_mul_plus a
  have h3 := spinMat_two_mul_minus a
  set P := spinPlus a
  set M := (spinPlus a)ᴴ
  set Z := spinMat a 2 with hZ
  fin_cases k
  · change spinMat a 0 * spinMat a 1 - spinMat a 1 * spinMat a 0 = Complex.I • Z
    have : spinMat a 0 * spinMat a 1 - spinMat a 1 * spinMat a 0 =
        (-(1 / (2 * Complex.I)) : ℂ) • (P * M - M * P) := by
      rw [spinMat_zero, spinMat_one]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub]
      module
    rw [this, h1, smul_smul]
    congr 1
    field_simp
    linear_combination -hI
  · change spinMat a 1 * Z - Z * spinMat a 1 = Complex.I • spinMat a 0
    have : spinMat a 1 * Z - Z * spinMat a 1 =
        (1 / (2 * Complex.I) : ℂ) • ((Z * M - M * Z) - (Z * P - P * Z)) := by
      rw [spinMat_one]
      simp only [smul_mul_assoc, mul_smul_comm, sub_mul, mul_sub]
      module
    rw [this, h2, h3, spinMat_zero, smul_smul, ← neg_add', smul_neg, ← neg_smul, add_comm M P]
    congr 1
    field_simp
    linear_combination -hI
  · change Z * spinMat a 0 - spinMat a 0 * Z = Complex.I • spinMat a 1
    have : Z * spinMat a 0 - spinMat a 0 * Z =
        (1 / 2 : ℂ) • ((Z * P - P * Z) + (Z * M - M * Z)) := by
      rw [spinMat_zero]
      simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add]
      module
    rw [this, h2, h3, spinMat_one, smul_smul, ← sub_eq_add_neg]
    congr 1
    field_simp

/-- The Casimir operator: `J² = (a/2)(a/2 + 1)`. -/
theorem spinMat_casimir (a : ℕ) :
    ∑ k, spinMat a k * spinMat a k = ((a : ℂ) / 2 * ((a : ℂ) / 2 + 1)) • 1 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hI0 : Complex.I ≠ 0 := Complex.I_ne_zero
  have : spinMat a 0 * spinMat a 0 + spinMat a 1 * spinMat a 1 =
      (1 / 2 : ℂ) • (spinPlus a * (spinPlus a)ᴴ + (spinPlus a)ᴴ * spinPlus a) := by
    have h4 : (1 / (2 * Complex.I) : ℂ) * (1 / (2 * Complex.I)) = -(1 / 4) := by
      rw [div_mul_div_comm, mul_mul_mul_comm, hI]
      norm_num
    rw [spinMat_zero, spinMat_one, smul_mul_smul_comm, smul_mul_smul_comm, h4]
    simp only [add_mul, mul_add, sub_mul, mul_sub]
    module
  rw [Fin.sum_univ_three, this, spinPlus_mul_conjTranspose, conjTranspose_mul_spinPlus, spinMat_two,
    diagonal_mul_diagonal, diagonal_add, ← diagonal_smul, diagonal_add, smul_one_eq_diagonal]
  congr 1
  ext i
  simp only [spinWeight, Pi.smul_apply, smul_eq_mul]
  ring

/-! ### Operators on one edge of the tensor product -/

variable {n : ℕ}

/-- The matrix `A` acting on the edge `I` of the tensor product. -/
noncomputable def onEdge (a : Fin n → ℕ) (I : Fin n) (A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := fun p q =>
  if ∀ L, L ≠ I → p L = q L then A (p I) (q I) else 0

lemma spinOn_eq_onEdge (a : Fin n → ℕ) (I : Fin n) (k : Fin 3) :
    spinOn a I k = onEdge a I (spinMat (a I) k) := rfl

lemma onEdge_add (a : Fin n → ℕ) (I : Fin n) (A B : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) :
    onEdge a I (A + B) = onEdge a I A + onEdge a I B := by
  ext p q; simp only [onEdge, Matrix.add_apply]; split_ifs <;> simp

lemma onEdge_sub (a : Fin n → ℕ) (I : Fin n) (A B : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) :
    onEdge a I (A - B) = onEdge a I A - onEdge a I B := by
  ext p q; simp only [onEdge, Matrix.sub_apply]; split_ifs <;> simp

lemma onEdge_smul (a : Fin n → ℕ) (I : Fin n) (c : ℂ)
    (A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) : onEdge a I (c • A) = c • onEdge a I A := by
  ext p q; simp only [onEdge, Matrix.smul_apply]; split_ifs <;> simp

lemma onEdge_one (a : Fin n → ℕ) (I : Fin n) : onEdge a I 1 = 1 := by
  ext p q
  simp only [onEdge, one_apply]
  by_cases h : p = q
  · subst h; simp
  · rw [ite_eq_right h]
    split_ifs with h1 h2
    · exact absurd (funext fun L => by
        by_cases hL : L = I
        · subst hL; exact h2
        · exact h1 L hL) h
    · rfl
    · rfl

lemma onEdge_conjTranspose (a : Fin n → ℕ) (I : Fin n)
    (A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) : (onEdge a I A)ᴴ = onEdge a I Aᴴ := by
  ext p q
  simp only [onEdge, conjTranspose_apply]
  by_cases h : ∀ L, L ≠ I → p L = q L
  · rw [ite_eq_left h, ite_eq_left fun L hL => (h L hL).symm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun L hL => (h' L hL).symm, star_zero]

lemma onEdge_mul (a : Fin n → ℕ) (I : Fin n) (A B : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) :
    onEdge a I A * onEdge a I B = onEdge a I (A * B) := by
  ext p q
  rw [mul_apply]
  have hinj : Function.Injective fun x : Fin (a I + 1) => Function.update p I x :=
    Function.update_injective p I
  rw [← Fintype.sum_of_injective _ hinj
    (fun x => onEdge a I A p (Function.update p I x) * onEdge a I B (Function.update p I x) q) _ ?_
    fun _ => rfl]
  · simp only [onEdge]
    by_cases h : ∀ L, L ≠ I → p L = q L
    · rw [ite_eq_left h, mul_apply]
      refine sum_congr rfl fun x _ => ?_
      rw [ite_eq_left fun L hL => by simp [hL], ite_eq_left fun L hL => by simpa [hL] using h L hL]
      simp
    · rw [ite_eq_right h]
      refine sum_eq_zero fun x _ => ?_
      rw [ite_eq_right (c := ∀ L, L ≠ I → Function.update p I x L = q L), mul_zero]
      exact fun h' => h fun L hL => by simpa [hL] using h' L hL
  · intro r hr
    have : ¬ ∀ L, L ≠ I → p L = r L := fun h => hr ⟨r I, funext fun L => by
      by_cases hL : L = I
      · subst hL; simp
      · simpa [hL] using h L hL⟩
    simp [onEdge, this]

lemma onEdge_mul_apply (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K)
    (A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) (B : Matrix (Fin (a K + 1)) (Fin (a K + 1)) ℂ)
    (p q : SpinIndex a) :
    (onEdge a I A * onEdge a K B) p q =
      if ∀ L, L ≠ I → L ≠ K → p L = q L then A (p I) (q I) * B (p K) (q K) else 0 := by
  rw [mul_apply, Finset.sum_eq_single (Function.update p I (q I))]
  · simp only [onEdge]
    rw [ite_eq_left fun L hL => by simp [hL]]
    by_cases h : ∀ L, L ≠ I → L ≠ K → p L = q L
    · rw [ite_eq_left h, ite_eq_left]
      · simp [hIK.symm]
      · intro L hL
        by_cases hLI : L = I
        · subst hLI; simp
        · simpa [hLI] using h L hLI hL
    · rw [ite_eq_right h, ite_eq_right, mul_zero]
      exact fun h' => h fun L hLI hLK => by simpa [hLI] using h' L hLK
  · intro r _ hr
    simp only [onEdge]
    by_cases h1 : ∀ L, L ≠ I → p L = r L
    · rw [ite_eq_right (c := ∀ L, L ≠ K → r L = q L), mul_zero]
      refine fun h2 => hr (funext fun L => ?_)
      by_cases hL : L = I
      · subst hL; simpa using h2 L hIK
      · simpa [hL] using (h1 L hL).symm
    · rw [ite_eq_right h1, zero_mul]
  · simp

/-- Operators on different edges commute. -/
theorem onEdge_commute (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K)
    (A : Matrix (Fin (a I + 1)) (Fin (a I + 1)) ℂ) (B : Matrix (Fin (a K + 1)) (Fin (a K + 1)) ℂ) :
    onEdge a I A * onEdge a K B = onEdge a K B * onEdge a I A := by
  ext p q
  rw [onEdge_mul_apply a hIK, onEdge_mul_apply a hIK.symm]
  by_cases h : ∀ L, L ≠ I → L ≠ K → p L = q L
  · rw [ite_eq_left h, ite_eq_left fun L h1 h2 => h L h2 h1, mul_comm]
  · rw [ite_eq_right h, ite_eq_right fun h' => h fun L h1 h2 => h' L h2 h1]

/-! ### The angular momenta of the edges -/

lemma spinOn_isHermitian (a : Fin n → ℕ) (I : Fin n) (k : Fin 3) : (spinOn a I k).IsHermitian := by
  change (spinOn a I k)ᴴ = _
  rw [spinOn_eq_onEdge, onEdge_conjTranspose, (spinMat_isHermitian _ k).eq]

/-- Different edges commute. -/
theorem spinOn_commute (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K) (k l : Fin 3) :
    spinOn a I k * spinOn a K l = spinOn a K l * spinOn a I k := onEdge_commute a hIK _ _

/-- `[J_I^k, J_I^{k+1}] = i J_I^{k+2}`. -/
theorem spinOn_comm (a : Fin n → ℕ) (I : Fin n) (k : Fin 3) :
    spinOn a I k * spinOn a I (k + 1) - spinOn a I (k + 1) * spinOn a I k =
      Complex.I • spinOn a I (k + 2) := by
  simp only [spinOn_eq_onEdge, onEdge_mul, ← onEdge_sub, spinMat_comm, onEdge_smul]

/-- `J_I² = j_I (j_I + 1)`. -/
theorem spinOn_casimir (a : Fin n → ℕ) (I : Fin n) :
    ∑ k, spinOn a I k * spinOn a I k = ((a I : ℂ) / 2 * ((a I : ℂ) / 2 + 1)) • 1 := by
  have h := spinMat_casimir (a I)
  rw [Fin.sum_univ_three] at h ⊢
  simp only [spinOn_eq_onEdge, onEdge_mul, ← onEdge_add, h, onEdge_smul, onEdge_one]

/-- A vector is invariant if and only if the three components of the total angular momentum
annihilate it. -/
theorem mem_invariantSpace {a : Fin n → ℕ} {ψ : EuclideanSpace ℂ (SpinIndex a)} :
    ψ ∈ invariantSpace a ↔ ∀ k, toEuclideanLin (∑ I, spinOn a I k) ψ = 0 := by
  simp [invariantSpace, Submodule.mem_iInf]

end VolumeGap
