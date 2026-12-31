/-
Representations of `su(2)` by matrices: a unit highest-weight vector of weight `a / 2` spans a copy of
the spin `a / 2`, that is, there is an isometry that intertwines the matrices `spinMat a` with the
given ones (`IsRep.exists_isometry`). Used for "The Volume Gap at Five-Valent Vertices",
Proposition 4.4.
-/
import VolumeGap.SpinAlgebra
import VolumeGap.SpinRacah

namespace VolumeGap

set_option linter.unusedSectionVars false

open Matrix Finset
open scoped ComplexOrder

/-- Three Hermitian matrices with the commutation relations of an angular momentum. -/
structure IsRep {ι : Type*} [Fintype ι] [DecidableEq ι] (J : Fin 3 → Matrix ι ι ℂ) : Prop where
  herm : ∀ k, (J k).IsHermitian
  ang : Racah.IsAng J

lemma spinMat_isRep (a : ℕ) : IsRep (spinMat a) := ⟨spinMat_isHermitian a, spinMat_comm a⟩

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `J₊ = J¹ + i J²`. -/
def jPlus (J : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ := J 0 + Complex.I • J 1

/-- `J₋ = J¹ - i J²`. -/
def jMinus (J : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ := J 0 - Complex.I • J 1

omit [Fintype ι] [DecidableEq ι] in
lemma eq_of_plus_minus (J : Fin 3 → Matrix ι ι ℂ) :
    J 0 = (1 / 2 : ℂ) • (jPlus J + jMinus J) ∧
      J 1 = (1 / (2 * Complex.I) : ℂ) • (jPlus J - jMinus J) := by
  unfold jPlus jMinus
  constructor
  · module
  · have : (1 / (2 * Complex.I) : ℂ) * (2 * Complex.I) = 1 :=
      one_div_mul_cancel (mul_ne_zero two_ne_zero Complex.I_ne_zero)
    calc J 1 = ((1 / (2 * Complex.I) : ℂ) * (2 * Complex.I)) • J 1 := by rw [this, one_smul]
      _ = _ := by module

lemma jPlus_spinMat (a : ℕ) : jPlus (spinMat a) = spinPlus a := by
  have : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by field_simp
  rw [jPlus, spinMat_zero, spinMat_one, smul_smul, this]; module

lemma jMinus_spinMat (a : ℕ) : jMinus (spinMat a) = (spinPlus a)ᴴ := by
  have : Complex.I * (1 / (2 * Complex.I)) = 1 / 2 := by field_simp
  rw [jMinus, spinMat_zero, spinMat_one, smul_smul, this]; module

variable {J : Fin 3 → Matrix ι ι ℂ}

lemma IsRep.plus_conj (h : IsRep J) : (jPlus J)ᴴ = jMinus J := by
  rw [jPlus, jMinus, conjTranspose_add, conjTranspose_smul, (h.herm 0).eq, (h.herm 1).eq]
  simp [sub_eq_add_neg]

lemma IsRep.two_plus (h : IsRep J) : J 2 * jPlus J = jPlus J * J 2 + jPlus J := by
  have hI := Complex.I_mul_I
  simp only [jPlus, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, h.ang.r20, h.ang.r21, smul_sub,
    smul_smul, hI]
  module

lemma IsRep.two_minus (h : IsRep J) : J 2 * jMinus J = jMinus J * J 2 - jMinus J := by
  have hI := Complex.I_mul_I
  simp only [jMinus, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, h.ang.r20, h.ang.r21, smul_sub,
    smul_smul, hI]
  module

lemma IsRep.plus_minus (h : IsRep J) :
    jPlus J * jMinus J = jMinus J * jPlus J + (2 : ℂ) • J 2 := by
  have hI := Complex.I_mul_I
  simp only [jMinus, jPlus, mul_sub, sub_mul, mul_add, add_mul, mul_smul_comm, smul_mul_assoc,
    h.ang.r10, smul_sub, smul_add, smul_smul, hI]
  match_scalars <;> ring_nf

/-- An isometry intertwines all three components when it intertwines `J₊`, `J₋` and `J³`. -/
lemma intertwine_of_plus_minus {J : Fin 3 → Matrix ι ι ℂ} {J' : Fin 3 → Matrix κ κ ℂ}
    {W : Matrix ι κ ℂ} (h1 : jPlus J * W = W * jPlus J') (h2 : jMinus J * W = W * jMinus J')
    (h3 : J 2 * W = W * J' 2) (k : Fin 3) : J k * W = W * J' k := by
  fin_cases k
  · change J 0 * W = W * J' 0
    rw [(eq_of_plus_minus J).1, (eq_of_plus_minus J').1, Matrix.smul_mul, Matrix.add_mul, h1, h2,
      Matrix.mul_smul, Matrix.mul_add]
  · change J 1 * W = W * J' 1
    rw [(eq_of_plus_minus J).2, (eq_of_plus_minus J').2, Matrix.smul_mul, Matrix.sub_mul, h1, h2,
      Matrix.mul_smul, Matrix.mul_sub]
  · exact h3

lemma intertwine_plus {J : Fin 3 → Matrix ι ι ℂ} {J' : Fin 3 → Matrix κ κ ℂ}
    {W : Matrix ι κ ℂ} (h : ∀ k, J k * W = W * J' k) : jPlus J * W = W * jPlus J' := by
  rw [jPlus, jPlus, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, h, h]

/-! ### Schur's lemma for one spin -/

lemma link_ne_zero {a i : ℕ} (h0 : 0 < i) (h1 : i ≤ a) :
    ((√((i : ℝ) * ((a : ℝ) + 1 - i)) : ℝ) : ℂ) ≠ 0 := by
  have h2 : (0 : ℝ) < i := by exact_mod_cast h0
  have h3 : (i : ℝ) ≤ a := by exact_mod_cast h1
  exact Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 (mul_pos h2 (by linarith))).ne'

/-- A matrix that commutes with the spin matrices is a scalar. -/
lemma eq_smul_one_of_commute {a : ℕ} {G : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ}
    (h : ∀ k, spinMat a k * G = G * spinMat a k) : G = G 0 0 • 1 := by
  have hd : ∀ p q, p ≠ q → G p q = 0 := by
    intro p q hpq
    have := congrFun (congrFun (h 2) p) q
    rw [spinMat_two, diagonal_mul, mul_diagonal] at this
    have h2 : (((q : ℕ) : ℂ) - (p : ℕ)) * G p q = 0 := by
      simp only [spinWeight] at this; linear_combination this
    refine (mul_eq_zero.1 h2).resolve_left ?_
    exact fun h => hpq (Fin.ext (by exact_mod_cast (sub_eq_zero.1 h).symm))
  have hp := intertwine_plus h
  rw [jPlus_spinMat] at hp
  have hs : ∀ i (hi : i < a + 1), G ⟨i, hi⟩ ⟨i, hi⟩ = G 0 0 := by
    intro i
    induction i with
    | zero => intro hi; rfl
    | succ i ih =>
      intro hi
      rw [← ih (by omega)]
      have := congrFun (congrFun hp ⟨i, by omega⟩) ⟨i + 1, hi⟩
      rw [mul_apply, mul_apply, Finset.sum_eq_single ⟨i + 1, hi⟩,
        Finset.sum_eq_single ⟨i, by omega⟩, spinPlus_apply, ite_eq_left rfl, mul_comm] at this
      · exact mul_right_cancel₀ (link_ne_zero (Nat.succ_pos i) (by omega)) this
      · intro q _ hq
        rw [spinPlus_apply, ite_eq_right, mul_zero]
        exact fun h => hq (Fin.ext (by simpa using h))
      · simp
      · intro q _ hq
        rw [hd q _ hq, mul_zero]
      · simp
  ext p q
  rw [Matrix.smul_apply, one_apply]
  split_ifs with hpq
  · subst hpq; rw [hs p p.2]; simp
  · rw [hd p q hpq]; simp

/-! ### The ladder of a highest-weight vector -/

/-- The number `√(i (a + 1 - i))` as a complex number. -/
noncomputable def lk (a i : ℕ) : ℂ := ((√((i : ℝ) * ((a : ℝ) + 1 - i)) : ℝ) : ℂ)

lemma lk_mul_self {a i : ℕ} (hi : i ≤ a + 1) : lk a i * lk a i = (i : ℂ) * ((a : ℂ) + 1 - i) :=
  sqrt_mul_self_link hi

/-- The states below the highest-weight vector `h`, normalised. -/
noncomputable def ladder (J : Fin 3 → Matrix ι ι ℂ) (a : ℕ) (h : ι → ℂ) : ℕ → ι → ℂ
  | 0 => h
  | i + 1 => (lk a (i + 1))⁻¹ • (jMinus J *ᵥ ladder J a h i)

lemma ladder_two (hJ : IsRep J) {a : ℕ} {h : ι → ℂ} (h2 : J 2 *ᵥ h = ((a : ℂ) / 2) • h) (i : ℕ) :
    J 2 *ᵥ ladder J a h i = ((a : ℂ) / 2 - i) • ladder J a h i := by
  induction i with
  | zero => simpa [ladder] using h2
  | succ i ih =>
    rw [ladder, mulVec_smul, mulVec_mulVec, hJ.two_minus, sub_mulVec, ← mulVec_mulVec, ih,
      mulVec_smul]
    push_cast
    module

lemma ladder_plus_minus (hJ : IsRep J) {a : ℕ} {h : ι → ℂ} (h1 : jPlus J *ᵥ h = 0)
    (h2 : J 2 *ᵥ h = ((a : ℂ) / 2) • h) (i : ℕ) :
    jPlus J *ᵥ (jMinus J *ᵥ ladder J a h i) = (((i : ℂ) + 1) * ((a : ℂ) - i)) • ladder J a h i := by
  induction i with
  | zero =>
    rw [mulVec_mulVec, hJ.plus_minus, add_mulVec, ← mulVec_mulVec, smul_mulVec, ladder, h1, h2,
      mulVec_zero]
    push_cast
    module
  | succ i ih =>
    rw [mulVec_mulVec, hJ.plus_minus, add_mulVec, ← mulVec_mulVec, smul_mulVec,
      ladder_two hJ h2, ladder, mulVec_smul, ih, mulVec_smul, mulVec_smul]
    push_cast
    module

/-- A unit highest-weight vector of weight `a / 2` spans a copy of the spin `a / 2`. -/
theorem IsRep.exists_isometry (hJ : IsRep J) {a : ℕ} {h : ι → ℂ} (h0 : star h ⬝ᵥ h = 1)
    (h1 : jPlus J *ᵥ h = 0) (h2 : J 2 *ᵥ h = ((a : ℂ) / 2) • h) :
    ∃ W : Matrix ι (Fin (a + 1)) ℂ, Wᴴ * W = 1 ∧ ∀ k, J k * W = W * spinMat a k := by
  have hlk : ∀ i, 0 < i → i ≤ a → lk a i ≠ 0 := fun i h0 h1 => link_ne_zero h0 h1
  have hmul : ∀ (M : Matrix ι ι ℂ) (p : ι) (q : Fin (a + 1)),
      (M * of fun p (i : Fin (a + 1)) => ladder J a h i p) p q = (M *ᵥ ladder J a h q) p := by
    intro M p q; rfl
  have hplus : ∀ i, i < a → jPlus J *ᵥ ladder J a h (i + 1) = lk a (i + 1) • ladder J a h i := by
    intro i hi
    rw [ladder, mulVec_smul, ladder_plus_minus hJ h1 h2, smul_smul]
    congr 1
    rw [inv_mul_eq_iff_eq_mul₀ (hlk _ (Nat.succ_pos i) hi), lk_mul_self (by omega)]
    push_cast; ring
  have hminus : ∀ i, i < a → jMinus J *ᵥ ladder J a h i = lk a (i + 1) • ladder J a h (i + 1) := by
    intro i hi
    rw [ladder, smul_smul, mul_inv_cancel₀ (hlk _ (Nat.succ_pos i) hi), one_smul]
  have hlast : jMinus J *ᵥ ladder J a h a = 0 := by
    rw [← dotProduct_star_self_eq_zero, star_mulVec, ← hJ.plus_conj,
      conjTranspose_conjTranspose, ← dotProduct_mulVec, hJ.plus_conj, ladder_plus_minus hJ h1 h2]
    simp
  set W : Matrix ι (Fin (a + 1)) ℂ := of fun p (i : Fin (a + 1)) => ladder J a h i p with hW
  have hWp : ∀ p i, W p i = ladder J a h i p := fun p i => rfl
  have key : ∀ k, J k * W = W * spinMat a k := by
    refine intertwine_of_plus_minus ?_ ?_ ?_
    · rw [jPlus_spinMat]
      ext p ⟨q, hq⟩
      rw [hmul, mul_apply]
      cases q with
      | zero =>
        rw [show ladder J a h ((⟨0, hq⟩ : Fin (a + 1)) : ℕ) = h from rfl, h1, sum_eq_zero]
        · rfl
        · intro x _
          rw [spinPlus_apply, ite_eq_right (by simp), mul_zero]
      | succ q =>
        rw [Finset.sum_eq_single ⟨q, by omega⟩]
        · rw [spinPlus_apply, ite_eq_left rfl, hWp]
          change (jPlus J *ᵥ ladder J a h (q + 1)) p = _
          rw [hplus q (by omega), Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
        · intro x _ hx
          rw [spinPlus_apply, ite_eq_right, mul_zero]
          exact fun h => hx (Fin.ext (by simpa using h))
        · simp
    · rw [jMinus_spinMat]
      ext p ⟨q, hq⟩
      rw [hmul, mul_apply]
      change (jMinus J *ᵥ ladder J a h q) p = _
      by_cases hqa : q = a
      · subst hqa
        rw [hlast, sum_eq_zero]
        · rfl
        · intro x _
          rw [spinPlus_conjTranspose_apply, ite_eq_right (by have := x.2; simp; omega), mul_zero]
      · rw [Finset.sum_eq_single ⟨q + 1, by omega⟩]
        · rw [spinPlus_conjTranspose_apply, ite_eq_left rfl, hWp, hminus q (by omega),
            Pi.smul_apply, smul_eq_mul, mul_comm]
          rfl
        · intro x _ hx
          rw [spinPlus_conjTranspose_apply, ite_eq_right, mul_zero]
          exact fun h => hx (Fin.ext (by simpa using h.symm))
        · simp
    · ext p q
      rw [hmul, ladder_two hJ h2, spinMat_two, mul_diagonal, hWp, Pi.smul_apply, smul_eq_mul,
        mul_comm]
      rfl
  refine ⟨W, ?_, key⟩
  have hc : ∀ k, spinMat a k * (Wᴴ * W) = (Wᴴ * W) * spinMat a k := by
    intro k
    have := congrArg conjTranspose (key k)
    rw [conjTranspose_mul, conjTranspose_mul, (hJ.herm k).eq, (spinMat_isHermitian a k).eq] at this
    rw [← Matrix.mul_assoc, ← this, Matrix.mul_assoc, key, Matrix.mul_assoc]
  rw [eq_smul_one_of_commute hc]
  have : (Wᴴ * W) 0 0 = 1 := h0
  rw [this, one_smul]

/-- Copies of different spins are orthogonal. -/
theorem IsRep.orthogonal (hJ : IsRep J) {a b : ℕ} (hab : a ≠ b) {W : Matrix ι (Fin (a + 1)) ℂ}
    {V : Matrix ι (Fin (b + 1)) ℂ} (hW : ∀ k, J k * W = W * spinMat a k)
    (hV : ∀ k, J k * V = V * spinMat b k) : Wᴴ * V = 0 := by
  have hW' : ∀ k, Wᴴ * J k = spinMat a k * Wᴴ := by
    intro k
    have := congrArg conjTranspose (hW k)
    rwa [conjTranspose_mul, conjTranspose_mul, (hJ.herm k).eq, (spinMat_isHermitian a k).eq] at this
  have h1 : Wᴴ * (∑ k, J k * J k) * V = ((a : ℂ) / 2 * ((a : ℂ) / 2 + 1)) • (Wᴴ * V) := by
    calc _ = (∑ k, spinMat a k * spinMat a k) * (Wᴴ * V) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
          refine sum_congr rfl fun k _ => ?_
          rw [← Matrix.mul_assoc Wᴴ, hW', Matrix.mul_assoc (spinMat a k), hW']
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [spinMat_casimir, Matrix.smul_mul, Matrix.one_mul]
  have h2 : Wᴴ * (∑ k, J k * J k) * V = ((b : ℂ) / 2 * ((b : ℂ) / 2 + 1)) • (Wᴴ * V) := by
    calc _ = Wᴴ * V * (∑ k, spinMat b k * spinMat b k) := by
          simp only [Matrix.mul_sum, Matrix.sum_mul]
          refine sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_assoc, Matrix.mul_assoc (J k), hV, ← Matrix.mul_assoc (J k), hV]
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [spinMat_casimir, Matrix.mul_smul, Matrix.mul_one]
  have h3 := h1.symm.trans h2
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at h3
  refine h3.resolve_left fun h => hab ?_
  have h4 : ((a : ℂ) - b) * ((a : ℂ) + b + 2) = 0 := by linear_combination 4 * h
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact_mod_cast sub_eq_zero.1 h5
  · exact absurd h5 (by exact_mod_cast (show a + b + 2 ≠ 0 by omega))

end VolumeGap
