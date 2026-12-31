/-
The decomposition of a pair of spins (Clebsch-Gordan): the tensor product of the spins `a / 2` and
`b / 2` is the orthogonal sum of one copy of each spin `(a + b) / 2 - r`, `0 ≤ r ≤ min a b`
(`exists_pair`). Used for "The Volume Gap at Five-Valent Vertices", Proposition 4.4.
-/
import VolumeGap.SpinLadder

namespace VolumeGap

open Matrix Finset
open scoped Kronecker ComplexOrder

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The angular momentum on a tensor product. -/
def tens (J : Fin 3 → Matrix ι ι ℂ) (J' : Fin 3 → Matrix κ κ ℂ) (k : Fin 3) :
    Matrix (ι × κ) (ι × κ) ℂ := J k ⊗ₖ 1 + 1 ⊗ₖ J' k

lemma IsRep.tens {J : Fin 3 → Matrix ι ι ℂ} {J' : Fin 3 → Matrix κ κ ℂ} (h : IsRep J)
    (h' : IsRep J') : IsRep (tens J J') := by
  constructor
  · intro k
    change (J k ⊗ₖ 1 + 1 ⊗ₖ J' k)ᴴ = _
    rw [conjTranspose_add, conjTranspose_kronecker, conjTranspose_kronecker, (h.herm k).eq,
      (h'.herm k).eq, conjTranspose_one, conjTranspose_one]
    rfl
  · intro k
    have h1 := sub_eq_iff_eq_add.1 (h.ang k)
    have h2 := sub_eq_iff_eq_add.1 (h'.ang k)
    simp only [VolumeGap.tens, mul_add, add_mul, ← mul_kronecker_mul, one_mul, mul_one, h1, h2,
      add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, smul_add]
    abel

lemma jPlus_tens (J : Fin 3 → Matrix ι ι ℂ) (J' : Fin 3 → Matrix κ κ ℂ) :
    jPlus (tens J J') = jPlus J ⊗ₖ 1 + 1 ⊗ₖ jPlus J' := by
  simp only [jPlus, tens, add_kronecker, kronecker_add, smul_kronecker, kronecker_smul, smul_add]
  abel

lemma kronecker_one_mulVec (A : Matrix ι ι ℂ) (f : ι × κ → ℂ) (i : ι) (j : κ) :
    ((A ⊗ₖ (1 : Matrix κ κ ℂ)) *ᵥ f) (i, j) = ∑ i', A i i' * f (i', j) := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]

lemma one_kronecker_mulVec (A : Matrix κ κ ℂ) (f : ι × κ → ℂ) (i : ι) (j : κ) :
    (((1 : Matrix ι ι ℂ) ⊗ₖ A) *ᵥ f) (i, j) = ∑ j', A j j' * f (i, j') := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, one_apply]

lemma lk_top (a : ℕ) : lk a (a + 1) = 0 := by simp [lk]

lemma sum_spinPlus_mul (a : ℕ) (i : Fin (a + 1)) (f : ℕ → ℂ) :
    ∑ i', spinPlus a i i' * f (i' : ℕ) = lk a (i + 1) * f (i + 1) := by
  by_cases hi : (i : ℕ) + 1 < a + 1
  · rw [Finset.sum_eq_single ⟨i + 1, hi⟩]
    · rw [spinPlus_apply, ite_eq_left rfl]; rfl
    · intro q _ hq
      rw [spinPlus_apply, ite_eq_right, zero_mul]
      exact fun h => hq (Fin.ext (by simpa using h.symm))
    · simp
  · rw [show (i : ℕ) = a by omega, lk_top, zero_mul]
    refine sum_eq_zero fun q _ => ?_
    rw [spinPlus_apply, ite_eq_right, zero_mul]
    have := q.2
    omega

/-- The coefficients of the highest-weight vector of spin `(a + b) / 2 - r`. -/
noncomputable def hwCoeff (a b r : ℕ) : ℕ → ℂ
  | 0 => 1
  | i + 1 => -(lk b (r - i) * (lk a (i + 1))⁻¹ * hwCoeff a b r i)

/-- The pair `a, b` has a unit highest-weight vector of weight `(a + b) / 2 - r`. -/
lemma exists_highest {a b r : ℕ} (ha : r ≤ a) (hb : r ≤ b) :
    ∃ h : Fin (a + 1) × Fin (b + 1) → ℂ, star h ⬝ᵥ h = 1 ∧
      jPlus (tens (spinMat a) (spinMat b)) *ᵥ h = 0 ∧
      tens (spinMat a) (spinMat b) 2 *ᵥ h = (((a + b - 2 * r : ℕ) : ℂ) / 2) • h := by
  let H : ℕ → ℕ → ℂ := fun i j => if i + j = r then hwCoeff a b r i else 0
  let h : Fin (a + 1) × Fin (b + 1) → ℂ := fun p => H p.1 p.2
  have h1 : jPlus (tens (spinMat a) (spinMat b)) *ᵥ h = 0 := by
    rw [jPlus_tens, add_mulVec, jPlus_spinMat, jPlus_spinMat]
    ext ⟨i, j⟩
    rw [Pi.add_apply, kronecker_one_mulVec, one_kronecker_mulVec]
    have e1 := sum_spinPlus_mul a i fun n => H n j
    have e2 := sum_spinPlus_mul b j fun n => H i n
    refine (congrArg₂ (· + ·) e1 e2).trans ?_
    simp only [H, Pi.zero_apply]
    by_cases hr : (i : ℕ) + j + 1 = r
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), hwCoeff,
        show r - (i : ℕ) = j + 1 by omega]
      have : lk a (i + 1) ≠ 0 := link_ne_zero (Nat.succ_pos _) (by omega)
      field_simp
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
  have h2 : tens (spinMat a) (spinMat b) 2 *ᵥ h = (((a + b - 2 * r : ℕ) : ℂ) / 2) • h := by
    rw [tens, add_mulVec, spinMat_two, spinMat_two]
    ext ⟨i, j⟩
    rw [Pi.add_apply, kronecker_one_mulVec, one_kronecker_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
    simp only [h, H, spinWeight]
    split_ifs with hr
    · rw [Nat.cast_sub (by omega), ← hr]; push_cast; ring
    · simp
  have h0 : star h ⬝ᵥ h ≠ 0 := by
    rw [Ne, dotProduct_star_self_eq_zero]
    intro h0
    have := congrFun h0 (0, ⟨r, by omega⟩)
    simp [h, H, hwCoeff] at this
  have hpos : 0 < star h ⬝ᵥ h := lt_of_le_of_ne (dotProduct_star_self_nonneg h) (Ne.symm h0)
  obtain ⟨N, hN, hNh⟩ : ∃ N : ℝ, 0 < N ∧ star h ⬝ᵥ h = N := by
    refine ⟨(star h ⬝ᵥ h).re, (Complex.pos_iff.1 hpos).1, ?_⟩
    exact Complex.ext rfl (by simpa using (Complex.pos_iff.1 hpos).2.symm)
  refine ⟨(((√N)⁻¹ : ℝ) : ℂ) • h, ?_, ?_, ?_⟩
  · rw [star_smul, smul_dotProduct, dotProduct_smul, hNh, Complex.star_def, Complex.conj_ofReal,
      smul_eq_mul, smul_eq_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    norm_cast
    have : √N ≠ 0 := (Real.sqrt_pos.2 hN).ne'
    field_simp
    exact (Real.sq_sqrt hN.le).symm
  · rw [mulVec_smul, h1, smul_zero]
  · rw [mulVec_smul, h2, smul_comm]

lemma sum_pair_card (a b : ℕ) :
    ∑ r : Fin (min a b + 1), (a + b - 2 * (r : ℕ) + 1) = (a + 1) * (b + 1) := by
  rw [← Finset.sum_range fun r => a + b - 2 * r + 1]
  have : ∀ n, n ≤ min a b + 1 →
      ∑ r ∈ range n, (a + b - 2 * r + 1) = n * (a + b + 2 - n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      rw [sum_range_succ, ih (by omega)]
      obtain ⟨d, hd⟩ : ∃ d, a + b = 2 * n + d := ⟨a + b - 2 * n, by omega⟩
      rw [hd, show 2 * n + d - 2 * n = d by omega, show 2 * n + d + 2 - n = n + d + 2 by omega,
        show 2 * n + d + 2 - (n + 1) = n + d + 1 by omega]
      ring
  rw [this _ le_rfl]
  rcases le_total a b with h | h
  · rw [min_eq_left h, show a + b + 2 - (a + 1) = b + 1 by omega]
  · rw [min_eq_right h, show a + b + 2 - (b + 1) = a + 1 by omega, mul_comm]

/-- **The pair decomposition.** -/
theorem exists_pair (a b : ℕ) :
    ∃ W : ∀ r : Fin (min a b + 1),
        Matrix (Fin (a + 1) × Fin (b + 1)) (Fin (a + b - 2 * (r : ℕ) + 1)) ℂ,
      (∀ r, (W r)ᴴ * W r = 1) ∧ (∀ r s, r ≠ s → (W r)ᴴ * W s = 0) ∧
      ∑ r, W r * (W r)ᴴ = 1 ∧
      ∀ r k, tens (spinMat a) (spinMat b) k * W r = W r * spinMat (a + b - 2 * (r : ℕ)) k := by
  have hrep := (spinMat_isRep a).tens (spinMat_isRep b)
  have hex : ∀ r : Fin (min a b + 1),
      ∃ W : Matrix (Fin (a + 1) × Fin (b + 1)) (Fin (a + b - 2 * (r : ℕ) + 1)) ℂ,
        Wᴴ * W = 1 ∧ ∀ k, tens (spinMat a) (spinMat b) k * W = W * spinMat _ k := by
    intro r
    have := r.2
    obtain ⟨h, h0, h1, h2⟩ := exists_highest (a := a) (b := b) (r := r) (by omega) (by omega)
    exact hrep.exists_isometry h0 h1 h2
  choose W hW1 hW2 using hex
  have horth : ∀ r s, r ≠ s → (W r)ᴴ * W s = 0 := by
    intro r s hrs
    refine hrep.orthogonal ?_ (hW2 r) (hW2 s)
    have := r.2; have := s.2
    intro h
    exact hrs (Fin.ext (by omega))
  refine ⟨W, hW1, horth, ?_, hW2⟩
  let V : Matrix (Fin (a + 1) × Fin (b + 1))
      (Σ r : Fin (min a b + 1), Fin (a + b - 2 * (r : ℕ) + 1)) ℂ := of fun p q => W q.1 p q.2
  have hV : Vᴴ * V = 1 := by
    ext ⟨r, i⟩ ⟨s, j⟩
    change ((W r)ᴴ * W s) i j = _
    by_cases hrs : r = s
    · subst hrs
      rw [hW1, one_apply, one_apply]
      simp
    · rw [horth r s hrs, one_apply, ite_eq_right]
      · rfl
      · intro h; exact hrs (congrArg Sigma.fst h)
  have hcard : Fintype.card (Σ r : Fin (min a b + 1), Fin (a + b - 2 * (r : ℕ) + 1)) =
      Fintype.card (Fin (a + 1) × Fin (b + 1)) := by
    simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin]
    exact sum_pair_card a b
  have hV' : V * Vᴴ = 1 := (mul_eq_one_comm_of_card_eq _ _ _ hcard).1 hV
  rw [← hV']
  ext p q
  rw [Matrix.sum_apply, mul_apply, Fintype.sum_sigma]
  rfl

end VolumeGap
