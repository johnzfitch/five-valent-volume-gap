/-
Complete decompositions of a representation into spins (`Dec`), their tensor products (`Dec.tensor`),
and the orthonormal basis of the invariant space of five spins numbered by the sites of the grid
(`exists_site_basis`): the pair `(2, 3)` has the spin `b`, the pair `(4, 5)` the spin `c`, and
`(b, c)` couple to the spin of the edge `1`. Used for "The Volume Gap at Five-Valent Vertices",
Proposition 4.4.
-/
import VolumeGap.SpinPair

namespace VolumeGap

open Matrix Finset
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The representation `J` is the orthogonal sum of the spins `d i / 2`, embedded by `W i`. -/
structure Dec (J : Fin 3 → Matrix ι ι ℂ) {σ : Type*} [Fintype σ] (d : σ → ℕ)
    (W : ∀ i, Matrix ι (Fin (d i + 1)) ℂ) : Prop where
  iso : ∀ i, (W i)ᴴ * W i = 1
  orth : ∀ i j, i ≠ j → (W i)ᴴ * W j = 0
  complete : ∑ i, W i * (W i)ᴴ = 1
  inter : ∀ i k, J k * W i = W i * spinMat (d i) k

/-- One spin. -/
lemma Dec.single (a : ℕ) : Dec (spinMat a) (fun _ : Unit => a) (fun _ => 1) where
  iso := by simp
  orth := fun i j h => absurd (Subsingleton.elim i j) h
  complete := by simp
  inter := by simp

/-- The Casimir operator of a representation. -/
def casimir (J : Fin 3 → Matrix ι ι ℂ) : Matrix ι ι ℂ := ∑ k, J k * J k

/-- The value of the Casimir operator on the spin `a / 2`. -/
noncomputable def cas (a : ℕ) : ℂ := (a : ℂ) / 2 * ((a : ℂ) / 2 + 1)

lemma casimir_mul {J : Fin 3 → Matrix ι ι ℂ} {a : ℕ} {W : Matrix ι (Fin (a + 1)) ℂ}
    (h : ∀ k, J k * W = W * spinMat a k) : casimir J * W = cas a • W := by
  rw [casimir, Matrix.sum_mul]
  have : ∀ k, J k * J k * W = W * (spinMat a k * spinMat a k) := fun k => by
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.mul_sum, spinMat_casimir, Matrix.mul_smul, Matrix.mul_one]
  rfl

/-- The labels of the spins of a tensor product. -/
abbrev TIdx {σ τ : Type*} (d : σ → ℕ) (d' : τ → ℕ) : Type _ :=
  Σ ij : σ × τ, Fin (min (d ij.1) (d' ij.2) + 1)

/-- The spins of a tensor product. -/
abbrev tDim {σ τ : Type*} (d : σ → ℕ) (d' : τ → ℕ) (t : TIdx d d') : ℕ :=
  d t.1.1 + d' t.1.2 - 2 * (t.2 : ℕ)

/-- The decomposition of a tensor product. -/
theorem Dec.tensor {J : Fin 3 → Matrix ι ι ℂ} {J' : Fin 3 → Matrix κ κ ℂ} {σ τ : Type*} [Fintype σ]
    [Fintype τ] {d : σ → ℕ} {d' : τ → ℕ}
    {W : ∀ i, Matrix ι (Fin (d i + 1)) ℂ} {W' : ∀ i, Matrix κ (Fin (d' i + 1)) ℂ}
    (h : Dec J d W) (h' : Dec J' d' W') :
    ∃ U : ∀ t : TIdx d d', Matrix (ι × κ) (Fin (tDim d d' t + 1)) ℂ,
      Dec (tens J J') (tDim d d') U ∧ ∀ t, ∃ V : Matrix _ (Fin (tDim d d' t + 1)) ℂ, U t = (W t.1.1 ⊗ₖ W' t.1.2) * V := by
  choose V h1 h2 h3 h4 using fun ij : σ × τ => exists_pair (d ij.1) (d' ij.2)
  have hk : ∀ i i' : σ, ∀ j j' : τ, (W i ⊗ₖ W' j)ᴴ * (W i' ⊗ₖ W' j') =
      ((W i)ᴴ * W i') ⊗ₖ ((W' j)ᴴ * W' j') := fun i i' j j' => by
    rw [conjTranspose_kronecker, ← mul_kronecker_mul]
  refine ⟨fun t => (W t.1.1 ⊗ₖ W' t.1.2) * V t.1 t.2, ⟨?_, ?_, ?_, ?_⟩, fun t => ⟨_, rfl⟩⟩
  · rintro ⟨⟨i, j⟩, r⟩
    dsimp only
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (V (i, j) r), hk, h.iso,
      h'.iso, one_kronecker_one, Matrix.one_mul, h1]
  · rintro ⟨⟨i, j⟩, r⟩ ⟨⟨i', j'⟩, r'⟩ hne
    dsimp only
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ (V (i', j') r'), hk]
    by_cases hi : i = i'
    · subst hi
      by_cases hj : j = j'
      · subst hj
        rw [h.iso, h'.iso, one_kronecker_one, Matrix.one_mul]
        exact h2 (i, j) r r' fun h => hne (by rw [h])
      · rw [h'.orth _ _ hj, kronecker_zero, Matrix.zero_mul, Matrix.mul_zero]
    · rw [h.orth _ _ hi, zero_kronecker, Matrix.zero_mul, Matrix.mul_zero]
  · rw [Fintype.sum_sigma]
    have : ∀ ij : σ × τ, ∑ r, ((W ij.1 ⊗ₖ W' ij.2) * V ij r) * ((W ij.1 ⊗ₖ W' ij.2) * V ij r)ᴴ =
        (W ij.1 * (W ij.1)ᴴ) ⊗ₖ (W' ij.2 * (W' ij.2)ᴴ) := fun ij => by
      have : ∀ r, ((W ij.1 ⊗ₖ W' ij.2) * V ij r) * ((W ij.1 ⊗ₖ W' ij.2) * V ij r)ᴴ =
          (W ij.1 ⊗ₖ W' ij.2) * (V ij r * (V ij r)ᴴ) * (W ij.1 ⊗ₖ W' ij.2)ᴴ := fun r => by
        rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      simp only [this]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, h3, Matrix.mul_one, conjTranspose_kronecker,
        ← mul_kronecker_mul]
    refine (sum_congr rfl fun ij _ => this ij).trans ?_
    rw [Fintype.sum_prod_type]
    calc _ = (∑ i, W i * (W i)ᴴ) ⊗ₖ (∑ j, W' j * (W' j)ᴴ) := by
          ext ⟨x, y⟩ ⟨x', y'⟩
          simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul_sum]
      _ = 1 := by rw [h.complete, h'.complete, one_kronecker_one]
  · rintro ⟨⟨i, j⟩, r⟩ k
    have hW : tens J J' k * (W i ⊗ₖ W' j) =
        (W i ⊗ₖ W' j) * tens (spinMat (d i)) (spinMat (d' j)) k := by
      rw [VolumeGap.tens, VolumeGap.tens, Matrix.add_mul, Matrix.mul_add]
      simp only [← mul_kronecker_mul, h.inter, h'.inter, Matrix.one_mul, Matrix.mul_one]
    change tens J J' k * ((W i ⊗ₖ W' j) * V (i, j) r) = _
    have h5 : tens (spinMat (d i)) (spinMat (d' j)) k * V (i, j) r = V (i, j) r * spinMat _ k :=
      h4 (i, j) r k
    rw [← Matrix.mul_assoc, hW, Matrix.mul_assoc, h5, Matrix.mul_assoc]
    rfl

/-- A vector annihilated by a spin different from zero vanishes. -/
lemma eq_zero_of_spin {a : ℕ} (ha : a ≠ 0) {v : Fin (a + 1) → ℂ} (h : ∀ k, spinMat a k *ᵥ v = 0) :
    v = 0 := by
  have h1 : (∑ k, spinMat a k * spinMat a k) *ᵥ v = 0 := by
    rw [sum_mulVec]
    exact sum_eq_zero fun k _ => by rw [← mulVec_mulVec, h, mulVec_zero]
  rw [spinMat_casimir, smul_mulVec, one_mulVec] at h1
  refine (smul_eq_zero.1 h1).resolve_left ?_
  have : (a : ℂ) ≠ 0 := by exact_mod_cast ha
  have h2 : (a : ℂ) / 2 + 1 ≠ 0 := by
    intro h
    have : (a : ℂ) + 2 = 0 := by linear_combination 2 * h
    exact absurd this (by exact_mod_cast (show a + 2 ≠ 0 by omega))
  exact mul_ne_zero (div_ne_zero this two_ne_zero) h2

lemma spinMat_zero_eq {a : ℕ} (ha : a = 0) (k : Fin 3) : spinMat a k = 0 := by
  subst ha
  have hp : spinPlus 0 = 0 := by
    ext p q; rw [spinPlus_apply, ite_eq_right (by omega)]; rfl
  fin_cases k
  · change spinMat 0 0 = 0
    rw [spinMat_zero, hp]; simp
  · change spinMat 0 1 = 0
    rw [spinMat_one, hp]; simp
  · change spinMat 0 2 = 0
    rw [spinMat_two]
    ext p q
    have : p = q := Fin.ext (by omega)
    subst this
    simp [spinWeight]

/-- The invariant vectors of a decomposed representation: the copies of the spin zero form an
orthonormal basis. -/
theorem Dec.invariants {J : Fin 3 → Matrix ι ι ℂ} {σ : Type*} [Fintype σ] {d : σ → ℕ}
    {W : ∀ i, Matrix ι (Fin (d i + 1)) ℂ} (h : Dec J d W) (hJ : IsRep J) :
    (∀ i, d i = 0 → ∀ k, J k *ᵥ (W i).col 0 = 0) ∧
      (∀ i, star ((W i).col 0) ⬝ᵥ (W i).col 0 = 1) ∧
      (∀ i j, i ≠ j → star ((W i).col 0) ⬝ᵥ (W j).col 0 = 0) ∧
      ∀ φ : ι → ℂ, (∀ k, J k *ᵥ φ = 0) →
        φ = ∑ i with d i = 0, (star ((W i).col 0) ⬝ᵥ φ) • (W i).col 0 := by
  refine ⟨fun i hi k => ?_, fun i => ?_, fun i j hij => ?_, fun φ hφ => ?_⟩
  · have := h.inter i k
    rw [spinMat_zero_eq hi, Matrix.mul_zero] at this
    ext p
    exact congrFun (congrFun this p) 0
  · change ((W i)ᴴ * W i) 0 0 = _
    rw [h.iso]; simp
  · change ((W i)ᴴ * W j) 0 0 = _
    rw [h.orth i j hij]; rfl
  · have hz : ∀ i, ∀ k, spinMat (d i) k *ᵥ ((W i)ᴴ *ᵥ φ) = 0 := by
      intro i k
      have := congrArg conjTranspose (h.inter i k)
      rw [conjTranspose_mul, conjTranspose_mul, (hJ.herm k).eq, (spinMat_isHermitian _ k).eq] at this
      rw [mulVec_mulVec, ← this, ← mulVec_mulVec, hφ, mulVec_zero]
    have h1 : φ = ∑ i, W i *ᵥ ((W i)ᴴ *ᵥ φ) := by
      simp only [mulVec_mulVec]
      rw [← sum_mulVec, h.complete, one_mulVec]
    have h2 : ∀ i, d i ≠ 0 → W i *ᵥ ((W i)ᴴ *ᵥ φ) = 0 := fun i hi => by
      rw [eq_zero_of_spin hi (hz i), mulVec_zero]
    have h3 : ∀ i, d i = 0 → W i *ᵥ ((W i)ᴴ *ᵥ φ) =
        (star ((W i).col 0) ⬝ᵥ φ) • (W i).col 0 := by
      intro i hi
      ext p
      rw [mulVec, dotProduct, Finset.sum_eq_single 0]
      · rw [mul_comm]; rfl
      · intro q _ hq; exact absurd (Fin.ext (by have := q.2; simp; omega)) hq
      · simp
    refine h1.trans ?_
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with hi
    · exact h3 i hi
    · exact h2 i hi

/-! ### Five spins -/

/-- The value `b (b + 1)` of the Casimir operator for a doubled label `2b`. -/
noncomputable def casZ (z : ℤ) : ℂ := (z : ℂ) / 2 * ((z : ℂ) / 2 + 1)

/-- The space of five spins as an iterated tensor product: the edge `1`, the pair `(2, 3)` and the
pair `(4, 5)`. -/
abbrev Five (S a₂ a₃ a₄ a₅ : ℕ) : Type :=
  Fin (S + 1) × ((Fin (a₂ + 1) × Fin (a₃ + 1)) × (Fin (a₄ + 1) × Fin (a₅ + 1)))

section Five

variable (S a₂ a₃ a₄ a₅ : ℕ)

/-- The angular momentum of the pair `(2, 3)`. -/
noncomputable def pairK (k : Fin 3) : Matrix (Five S a₂ a₃ a₄ a₅) (Five S a₂ a₃ a₄ a₅) ℂ :=
  1 ⊗ₖ (tens (spinMat a₂) (spinMat a₃) k ⊗ₖ 1)

/-- The angular momentum of the pair `(4, 5)`. -/
noncomputable def pairL (k : Fin 3) : Matrix (Five S a₂ a₃ a₄ a₅) (Five S a₂ a₃ a₄ a₅) ℂ :=
  1 ⊗ₖ (1 ⊗ₖ tens (spinMat a₄) (spinMat a₅) k)

/-- The total angular momentum. -/
noncomputable def total (k : Fin 3) : Matrix (Five S a₂ a₃ a₄ a₅) (Five S a₂ a₃ a₄ a₅) ℂ :=
  tens (spinMat S) (tens (tens (spinMat a₂) (spinMat a₃)) (tens (spinMat a₄) (spinMat a₅))) k

lemma col_eigen {ι κ : Type*} [Fintype ι] [Fintype κ] {C : Matrix ι ι ℂ} {U : Matrix ι κ ℂ} {c : ℂ}
    (h : C * U = c • U) (i : κ) : C *ᵥ U.col i = c • U.col i := by
  ext p; exact congrFun (congrFun h p) i

lemma pull_left {α β γ : Type*} [Fintype α] [Fintype β] {C : Matrix ι ι ℂ} {W : Matrix ι α ℂ} {c : ℂ}
    (h : C * W = c • W) (W' : Matrix κ β ℂ) (V : Matrix (α × β) γ ℂ) :
    (C ⊗ₖ (1 : Matrix κ κ ℂ)) * ((W ⊗ₖ W') * V) = c • ((W ⊗ₖ W') * V) := by
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, h, Matrix.one_mul, smul_kronecker, Matrix.smul_mul]

lemma pull_right {α β γ : Type*} [Fintype α] [Fintype β] {C : Matrix κ κ ℂ} {W' : Matrix κ β ℂ}
    {c : ℂ} (h : C * W' = c • W') (W : Matrix ι α ℂ) (V : Matrix (α × β) γ ℂ) :
    ((1 : Matrix ι ι ℂ) ⊗ₖ C) * ((W ⊗ₖ W') * V) = c • ((W ⊗ₖ W') * V) := by
  rw [← Matrix.mul_assoc, ← mul_kronecker_mul, h, Matrix.one_mul, kronecker_smul, Matrix.smul_mul]

lemma casimir_pairK : casimir (pairK S a₂ a₃ a₄ a₅) =
    1 ⊗ₖ (casimir (tens (spinMat a₂) (spinMat a₃)) ⊗ₖ 1) := by
  simp only [casimir, pairK, ← mul_kronecker_mul, Matrix.one_mul, Fin.sum_univ_three, add_kronecker,
    kronecker_add]

lemma casimir_pairL : casimir (pairL S a₂ a₃ a₄ a₅) =
    1 ⊗ₖ (1 ⊗ₖ casimir (tens (spinMat a₄) (spinMat a₅))) := by
  simp only [casimir, pairL, ← mul_kronecker_mul, Matrix.one_mul, Fin.sum_univ_three, kronecker_add]

/-- The labels of the spins in the tensor product of five spins, coupled in the order
`1 (23)(45)`. -/
abbrev FiveIdx : Type :=
  TIdx (fun _ : Unit => S) (tDim (tDim (fun _ : Unit => a₂) fun _ : Unit => a₃)
    (tDim (fun _ : Unit => a₄) fun _ : Unit => a₅))

/-- The total spin of a label. -/
abbrev fiveDim : FiveIdx S a₂ a₃ a₄ a₅ → ℕ :=
  tDim (fun _ : Unit => S) (tDim (tDim (fun _ : Unit => a₂) fun _ : Unit => a₃)
    (tDim (fun _ : Unit => a₄) fun _ : Unit => a₅))

/-- The four numbers of a label. -/
def fiveNum (t : FiveIdx S a₂ a₃ a₄ a₅) : ℕ × ℕ × ℕ × ℕ :=
  (t.1.2.1.1.2.1, t.1.2.1.2.2.1, t.1.2.2.1, t.2.1)

/-- The point `(2b, 2c)` of a label. -/
def fiveSite (t : FiveIdx S a₂ a₃ a₄ a₅) : ℤ × ℤ :=
  (((a₂ + a₃ - 2 * t.1.2.1.1.2.1 : ℕ) : ℤ), ((a₄ + a₅ - 2 * t.1.2.1.2.2.1 : ℕ) : ℤ))

variable {S a₂ a₃ a₄ a₅}

lemma fiveNum_injective : Function.Injective (fiveNum S a₂ a₃ a₄ a₅) := by
  rintro ⟨⟨⟨⟩, ⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, r1⟩, ⟨⟨⟨⟩, ⟨⟩⟩, r2⟩⟩, r3⟩⟩, r4⟩
    ⟨⟨⟨⟩, ⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, s1⟩, ⟨⟨⟨⟩, ⟨⟩⟩, s2⟩⟩, s3⟩⟩, s4⟩ h
  simp only [fiveNum, Prod.mk.injEq] at h
  obtain ⟨k1, k2, k3, k4⟩ := h
  obtain rfl : r1 = s1 := Fin.ext k1
  obtain rfl : r2 = s2 := Fin.ext k2
  obtain rfl : r3 = s3 := Fin.ext k3
  obtain rfl : r4 = s4 := Fin.ext k4
  rfl

/-- The numbers of a label with total spin zero satisfy the triangle conditions. -/
lemma fiveNum_spec (t : FiveIdx S a₂ a₃ a₄ a₅) (ht : fiveDim S a₂ a₃ a₄ a₅ t = 0) :
    ∃ r1 r2 r3 r4 : ℕ, fiveNum S a₂ a₃ a₄ a₅ t = (r1, r2, r3, r4) ∧
      fiveSite S a₂ a₃ a₄ a₅ t = (((a₂ + a₃ - 2 * r1 : ℕ) : ℤ), ((a₄ + a₅ - 2 * r2 : ℕ) : ℤ)) ∧
      r1 ≤ a₂ ∧ r1 ≤ a₃ ∧ r2 ≤ a₄ ∧ r2 ≤ a₅ ∧ r3 ≤ a₂ + a₃ - 2 * r1 ∧ r3 ≤ a₄ + a₅ - 2 * r2 ∧
      r4 = S ∧ (a₂ + a₃ - 2 * r1) + (a₄ + a₅ - 2 * r2) - 2 * r3 = S := by
  refine ⟨_, _, _, _, rfl, rfl, ?_⟩
  have b1 : t.1.2.1.1.2.1 < min a₂ a₃ + 1 := t.1.2.1.1.2.2
  have b2 : t.1.2.1.2.2.1 < min a₄ a₅ + 1 := t.1.2.1.2.2.2
  have b3 : t.1.2.2.1 < min (a₂ + a₃ - 2 * t.1.2.1.1.2.1) (a₄ + a₅ - 2 * t.1.2.1.2.2.1) + 1 :=
    t.1.2.2.2
  have b4 : t.2.1 < min S ((a₂ + a₃ - 2 * t.1.2.1.1.2.1) + (a₄ + a₅ - 2 * t.1.2.1.2.2.1) -
    2 * t.1.2.2.1) + 1 := t.2.2
  have b5 : S + ((a₂ + a₃ - 2 * t.1.2.1.1.2.1) + (a₄ + a₅ - 2 * t.1.2.1.2.2.1) -
    2 * t.1.2.2.1) - 2 * t.2.1 = 0 := ht
  clear ht
  generalize t.1.2.1.1.2.1 = r1 at *
  generalize t.1.2.1.2.2.1 = r2 at *
  generalize t.1.2.2.1 = r3 at *
  generalize t.2.1 = r4 at *
  clear t
  generalize a₂ + a₃ - 2 * r1 = X at *
  generalize a₄ + a₅ - 2 * r2 = Y at *
  omega

lemma fiveSite_mem (t : FiveIdx S a₂ a₃ a₄ a₅) (ht : fiveDim S a₂ a₃ a₄ a₅ t = 0) :
    fiveSite S a₂ a₃ a₄ a₅ t ∈ gridSite S a₂ a₃ a₄ a₅ := by
  obtain ⟨r1, r2, r3, r4, -, h, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fiveNum_spec t ht
  rw [h, mem_gridSite]
  dsimp only
  obtain ⟨X, hX⟩ : ∃ X, X = a₂ + a₃ - 2 * r1 := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = a₄ + a₅ - 2 * r2 := ⟨_, rfl⟩
  rw [← hX, ← hY] at h8 ⊢
  rw [← hX] at h5
  rw [← hY] at h6
  have : X + 2 * r1 = a₂ + a₃ := by omega
  have : Y + 2 * r2 = a₄ + a₅ := by omega
  clear hX hY h
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> omega

lemma fiveSite_inj (t t' : FiveIdx S a₂ a₃ a₄ a₅) (ht : fiveDim S a₂ a₃ a₄ a₅ t = 0)
    (ht' : fiveDim S a₂ a₃ a₄ a₅ t' = 0)
    (h : fiveSite S a₂ a₃ a₄ a₅ t = fiveSite S a₂ a₃ a₄ a₅ t') : t = t' := by
  obtain ⟨r1, r2, r3, r4, k, hs, h1, h2, h3, h4, h5, h6, h7, h8⟩ := fiveNum_spec t ht
  obtain ⟨s1, s2, s3, s4, k', hs', i1, i2, i3, i4, i5, i6, i7, i8⟩ := fiveNum_spec t' ht'
  rw [hs, hs', Prod.mk.injEq] at h
  obtain ⟨e1, e2⟩ := h
  have e1 : a₂ + a₃ - 2 * r1 = a₂ + a₃ - 2 * s1 := by exact_mod_cast e1
  have e2 : a₄ + a₅ - 2 * r2 = a₄ + a₅ - 2 * s2 := by exact_mod_cast e2
  have j1 : r1 = s1 := by omega
  have j2 : r2 = s2 := by omega
  subst j1 j2
  have j3 : r3 = s3 := by omega
  subst j3 h7 i7
  exact fiveNum_injective (k.trans k'.symm)

lemma fiveSite_surj (p : gridSite S a₂ a₃ a₄ a₅) :
    ∃ t, fiveDim S a₂ a₃ a₄ a₅ t = 0 ∧ fiveSite S a₂ a₃ a₄ a₅ t = p.1 := by
  obtain ⟨⟨x, y⟩, hp⟩ := p
  rw [mem_gridSite] at hp
  dsimp only at hp
  obtain ⟨X, rfl⟩ : ∃ X : ℕ, x = X := ⟨x.toNat, by omega⟩
  obtain ⟨Y, rfl⟩ : ∃ Y : ℕ, y = Y := ⟨y.toNat, by omega⟩
  obtain ⟨r1, e1, l1⟩ : ∃ r1, a₂ + a₃ - 2 * r1 = X ∧ r1 < min a₂ a₃ + 1 :=
    ⟨(a₂ + a₃ - X) / 2, by omega, by omega⟩
  obtain ⟨r2, e2, l2⟩ : ∃ r2, a₄ + a₅ - 2 * r2 = Y ∧ r2 < min a₄ a₅ + 1 :=
    ⟨(a₄ + a₅ - Y) / 2, by omega, by omega⟩
  obtain ⟨r3, e3, l3⟩ : ∃ r3, X + Y - 2 * r3 = S ∧ r3 < min X Y + 1 :=
    ⟨(X + Y - S) / 2, by omega, by omega⟩
  subst e1 e2
  refine ⟨⟨((), ⟨(⟨((), ()), ⟨r1, l1⟩⟩, ⟨((), ()), ⟨r2, l2⟩⟩), ⟨r3, l3⟩⟩), ⟨S, ?_⟩⟩, ?_, rfl⟩
  · change S < min S ((a₂ + a₃ - 2 * r1) + (a₄ + a₅ - 2 * r2) - 2 * r3) + 1
    rw [e3]; omega
  · change S + ((a₂ + a₃ - 2 * r1) + (a₄ + a₅ - 2 * r2) - 2 * r3) - 2 * S = 0
    rw [e3]; omega

variable (S a₂ a₃ a₄ a₅)

/-- **The recoupling basis.** The invariant vectors of five spins have an orthonormal basis of joint
eigenvectors of `K² = (J₂ + J₃)²` and `L² = (J₄ + J₅)²`, numbered by the sites of the grid. -/
theorem exists_site_basis_five :
    ∃ e : gridSite S a₂ a₃ a₄ a₅ → Five S a₂ a₃ a₄ a₅ → ℂ,
      (∀ p k, total S a₂ a₃ a₄ a₅ k *ᵥ e p = 0) ∧
      (∀ p, star (e p) ⬝ᵥ e p = 1) ∧ (∀ p q, p ≠ q → star (e p) ⬝ᵥ e q = 0) ∧
      (∀ φ, (∀ k, total S a₂ a₃ a₄ a₅ k *ᵥ φ = 0) → φ = ∑ p, (star (e p) ⬝ᵥ φ) • e p) ∧
      (∀ p, casimir (pairK S a₂ a₃ a₄ a₅) *ᵥ e p = casZ p.1.1 • e p) ∧
      (∀ p, casimir (pairL S a₂ a₃ a₄ a₅) *ᵥ e p = casZ p.1.2 • e p) := by
  obtain ⟨U23, D23, -⟩ := (Dec.single a₂).tensor (Dec.single a₃)
  obtain ⟨U45, D45, -⟩ := (Dec.single a₄).tensor (Dec.single a₅)
  obtain ⟨U4, D4, H4⟩ := D23.tensor D45
  obtain ⟨U5, D5, H5⟩ := (Dec.single S).tensor D4
  have hrep := (spinMat_isRep S).tens (((spinMat_isRep a₂).tens (spinMat_isRep a₃)).tens
    ((spinMat_isRep a₄).tens (spinMat_isRep a₅)))
  obtain ⟨I1, I2, I3, I4⟩ := D5.invariants hrep
  choose g hg1 hg2 using fiveSite_surj (S := S) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
  refine ⟨fun p => (U5 (g p)).col 0, fun p k => I1 _ (hg1 p) k, fun p => I2 _, fun p q hpq =>
    I3 _ _ fun h => hpq (Subtype.ext (by rw [← hg2 p, ← hg2 q, h])), fun φ hφ => ?_, fun p => ?_,
    fun p => ?_⟩
  · refine (I4 φ hφ).trans (Finset.sum_bij (fun (p : gridSite S a₂ a₃ a₄ a₅) _ => g p)
      ?_ ?_ ?_ ?_).symm
    · intro p _; exact mem_filter.2 ⟨mem_univ _, hg1 p⟩
    · intro p _ q _ h; exact Subtype.ext (by rw [← hg2 p, ← hg2 q, h])
    · intro t ht
      have ht := (mem_filter.1 ht).2
      exact ⟨⟨_, fiveSite_mem t ht⟩, mem_univ _, fiveSite_inj _ _ (hg1 _) ht (hg2 _)⟩
    · intro p _; rfl
  · have h1 := casimir_mul (D23.inter (g p).1.2.1.1)
    obtain ⟨V4, h4⟩ := H4 (g p).1.2
    obtain ⟨V5, h5⟩ := H5 (g p)
    have h6 : casimir (pairK S a₂ a₃ a₄ a₅) * U5 (g p) = cas (a₂ + a₃ - 2 * ((g p).1.2.1.1.2 : ℕ)) •
        U5 (g p) := by
      rw [casimir_pairK, h5]
      refine pull_right ?_ _ _
      rw [h4]
      exact pull_left h1 _ _
    have h7 := congrArg Prod.fst (hg2 p)
    simp only [fiveSite] at h7
    rw [col_eigen h6, ← h7]
    rfl
  · have h1 := casimir_mul (D45.inter (g p).1.2.1.2)
    obtain ⟨V4, h4⟩ := H4 (g p).1.2
    obtain ⟨V5, h5⟩ := H5 (g p)
    have h6 : casimir (pairL S a₂ a₃ a₄ a₅) * U5 (g p) = cas (a₄ + a₅ - 2 * ((g p).1.2.1.2.2 : ℕ)) •
        U5 (g p) := by
      rw [casimir_pairL, h5]
      refine pull_right ?_ _ _
      rw [h4]
      exact pull_right h1 _ _
    have h7 := congrArg Prod.snd (hg2 p)
    simp only [fiveSite] at h7
    rw [col_eigen h6, ← h7]
    rfl

end Five

end VolumeGap
