/-
The space of six spins as an iterated tensor product, coupled in the order `((1 3) (2 (4 5))) 6`, and its
decomposition into spins (`exists_six_dec`), used for the basis of Appendix H.
-/
import VolumeGap.SpinDecomp

namespace VolumeGap

open Matrix Finset
open scoped Kronecker

/-- The space of the edges `((1 3) (2 (4 5))) 6`. -/
abbrev SixSpace (b₀ b₁ b₂ b₃ b₄ b₅ : ℕ) : Type :=
  ((Fin (b₀ + 1) × Fin (b₂ + 1)) × (Fin (b₁ + 1) × (Fin (b₃ + 1) × Fin (b₄ + 1)))) × Fin (b₅ + 1)

section Space

variable (b₀ b₁ b₂ b₃ b₄ b₅ : ℕ)

/-- `J₁ + J₃`. -/
noncomputable def six13 (k : Fin 3) : Matrix (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) ℂ :=
  (tens (spinMat b₀) (spinMat b₂) k ⊗ₖ 1) ⊗ₖ 1

/-- `J₄ + J₅`. -/
noncomputable def six45 (k : Fin 3) : Matrix (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) ℂ :=
  (1 ⊗ₖ (1 ⊗ₖ tens (spinMat b₃) (spinMat b₄) k)) ⊗ₖ 1

/-- `J₂ + J₄ + J₅`. -/
noncomputable def six245 (k : Fin 3) : Matrix (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) ℂ :=
  (1 ⊗ₖ tens (spinMat b₁) (tens (spinMat b₃) (spinMat b₄)) k) ⊗ₖ 1

/-- The total angular momentum. -/
noncomputable def sixTotal (k : Fin 3) :
    Matrix (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) (SixSpace b₀ b₁ b₂ b₃ b₄ b₅) ℂ :=
  tens (tens (tens (spinMat b₀) (spinMat b₂)) (tens (spinMat b₁) (tens (spinMat b₃) (spinMat b₄)))) (spinMat b₅) k

lemma casimir_six13 : casimir (six13 b₀ b₁ b₂ b₃ b₄ b₅) =
    (casimir (tens (spinMat b₀) (spinMat b₂)) ⊗ₖ 1) ⊗ₖ 1 := by
  simp only [casimir, six13, ← mul_kronecker_mul, Matrix.one_mul, Fin.sum_univ_three, add_kronecker]

lemma casimir_six45 : casimir (six45 b₀ b₁ b₂ b₃ b₄ b₅) =
    (1 ⊗ₖ (1 ⊗ₖ casimir (tens (spinMat b₃) (spinMat b₄)))) ⊗ₖ 1 := by
  simp only [casimir, six45, ← mul_kronecker_mul, Matrix.one_mul, Fin.sum_univ_three, add_kronecker,
    kronecker_add]

lemma casimir_six245 : casimir (six245 b₀ b₁ b₂ b₃ b₄ b₅) =
    (1 ⊗ₖ casimir (tens (spinMat b₁) (tens (spinMat b₃) (spinMat b₄)))) ⊗ₖ 1 := by
  simp only [casimir, six245, ← mul_kronecker_mul, Matrix.one_mul, Fin.sum_univ_three, add_kronecker,
    kronecker_add]

/-- The labels of the spins of the pair `(1, 3)`, of `2 (4 5)`, and of all edges. -/
abbrev Six13Idx : Type := TIdx (fun _ : Unit => b₀) (fun _ : Unit => b₂)
abbrev Six245Idx : Type := TIdx (fun _ : Unit => b₁) (tDim (fun _ : Unit => b₃) fun _ : Unit => b₄)
abbrev SixIdx : Type :=
  TIdx (tDim (tDim (fun _ : Unit => b₀) fun _ : Unit => b₂)
    (tDim (fun _ : Unit => b₁) (tDim (fun _ : Unit => b₃) fun _ : Unit => b₄))) (fun _ : Unit => b₅)

/-- The total spin of a label. -/
abbrev sixDim : SixIdx b₀ b₁ b₂ b₃ b₄ b₅ → ℕ :=
  tDim (tDim (tDim (fun _ : Unit => b₀) fun _ : Unit => b₂)
    (tDim (fun _ : Unit => b₁) (tDim (fun _ : Unit => b₃) fun _ : Unit => b₄))) (fun _ : Unit => b₅)

/-- The five numbers of a label. -/
def sixNum (t : SixIdx b₀ b₁ b₂ b₃ b₄ b₅) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (t.1.1.1.1.2.1, t.1.1.1.2.1.2.2.1, t.1.1.1.2.2.1, t.1.1.2.1, t.2.1)

variable {b₀ b₁ b₂ b₃ b₄ b₅}

lemma sixNum_injective : Function.Injective (sixNum b₀ b₁ b₂ b₃ b₄ b₅) := by
  rintro ⟨⟨⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, r1⟩, ⟨⟨⟨⟩, ⟨⟨⟨⟩, ⟨⟩⟩, r2⟩⟩, r3⟩⟩, r4⟩, ⟨⟩⟩, r5⟩
    ⟨⟨⟨⟨⟨⟨⟨⟩, ⟨⟩⟩, s1⟩, ⟨⟨⟨⟩, ⟨⟨⟨⟩, ⟨⟩⟩, s2⟩⟩, s3⟩⟩, s4⟩, ⟨⟩⟩, s5⟩ h
  simp only [sixNum, Prod.mk.injEq] at h
  obtain ⟨k1, k2, k3, k4, k5⟩ := h
  obtain rfl : r1 = s1 := Fin.ext k1
  obtain rfl : r2 = s2 := Fin.ext k2
  obtain rfl : r3 = s3 := Fin.ext k3
  obtain rfl : r4 = s4 := Fin.ext k4
  obtain rfl : r5 = s5 := Fin.ext k5
  rfl

/-- The numbers of a label with total spin zero. -/
lemma sixNum_spec (t : SixIdx b₀ b₁ b₂ b₃ b₄ b₅) (ht : sixDim b₀ b₁ b₂ b₃ b₄ b₅ t = 0) :
    ∃ r1 r2 r3 r4 r5 C E H : ℕ, sixNum b₀ b₁ b₂ b₃ b₄ b₅ t = (r1, r2, r3, r4, r5) ∧
      C = b₀ + b₂ - 2 * r1 ∧ E = b₃ + b₄ - 2 * r2 ∧ H = b₁ + E - 2 * r3 ∧
      r1 ≤ b₀ ∧ r1 ≤ b₂ ∧ r2 ≤ b₃ ∧ r2 ≤ b₄ ∧ r3 ≤ b₁ ∧ r3 ≤ E ∧ r4 ≤ C ∧ r4 ≤ H ∧
      r5 = b₅ ∧ C + H - 2 * r4 = b₅ := by
  refine ⟨_, _, _, _, _, _, _, _, rfl, rfl, rfl, rfl, ?_⟩
  have c1 : t.1.1.1.1.2.1 < min b₀ b₂ + 1 := t.1.1.1.1.2.2
  have c2 : t.1.1.1.2.1.2.2.1 < min b₃ b₄ + 1 := t.1.1.1.2.1.2.2.2
  have c3 : t.1.1.1.2.2.1 < min b₁ (b₃ + b₄ - 2 * t.1.1.1.2.1.2.2.1) + 1 := t.1.1.1.2.2.2
  have c4 : t.1.1.2.1 < min (b₀ + b₂ - 2 * t.1.1.1.1.2.1)
    (b₁ + (b₃ + b₄ - 2 * t.1.1.1.2.1.2.2.1) - 2 * t.1.1.1.2.2.1) + 1 := t.1.1.2.2
  have c5 : t.2.1 < min ((b₀ + b₂ - 2 * t.1.1.1.1.2.1) +
    (b₁ + (b₃ + b₄ - 2 * t.1.1.1.2.1.2.2.1) - 2 * t.1.1.1.2.2.1) - 2 * t.1.1.2.1) b₅ + 1 := t.2.2
  have c6 : ((b₀ + b₂ - 2 * t.1.1.1.1.2.1) +
    (b₁ + (b₃ + b₄ - 2 * t.1.1.1.2.1.2.2.1) - 2 * t.1.1.1.2.2.1) - 2 * t.1.1.2.1) + b₅ - 2 * t.2.1 = 0 := ht
  clear ht
  generalize t.1.1.1.1.2.1 = r1 at *
  generalize t.1.1.1.2.1.2.2.1 = r2 at *
  generalize t.1.1.1.2.2.1 = r3 at *
  generalize t.1.1.2.1 = r4 at *
  generalize t.2.1 = r5 at *
  clear t
  generalize b₀ + b₂ - 2 * r1 = C at *
  generalize b₃ + b₄ - 2 * r2 = E at *
  generalize b₁ + E - 2 * r3 = H at *
  omega

lemma exists_sixIdx {r1 r2 r3 r4 C E H : ℕ} (hC : C = b₀ + b₂ - 2 * r1) (hE : E = b₃ + b₄ - 2 * r2)
    (hH : H = b₁ + E - 2 * r3) (h1 : r1 ≤ b₀) (h2 : r1 ≤ b₂) (h3 : r2 ≤ b₃) (h4 : r2 ≤ b₄) (h5 : r3 ≤ b₁)
    (h6 : r3 ≤ E) (h7 : r4 ≤ C) (h8 : r4 ≤ H) (h9 : C + H - 2 * r4 = b₅) :
    ∃ t, sixDim b₀ b₁ b₂ b₃ b₄ b₅ t = 0 ∧ sixNum b₀ b₁ b₂ b₃ b₄ b₅ t = (r1, r2, r3, r4, b₅) := by
  subst hC hE hH
  refine ⟨⟨(⟨(⟨((), ()), ⟨r1, ?_⟩⟩, ⟨((), ⟨((), ()), ⟨r2, ?_⟩⟩), ⟨r3, ?_⟩⟩), ⟨r4, ?_⟩⟩, ()), ⟨b₅, ?_⟩⟩, ?_, rfl⟩
  · dsimp only; omega
  · dsimp only; omega
  · change r3 < min b₁ (b₃ + b₄ - 2 * r2) + 1; omega
  · change r4 < min (b₀ + b₂ - 2 * r1) (b₁ + (b₃ + b₄ - 2 * r2) - 2 * r3) + 1; omega
  · change b₅ < min ((b₀ + b₂ - 2 * r1) + (b₁ + (b₃ + b₄ - 2 * r2) - 2 * r3) - 2 * r4) b₅ + 1; omega
  · change ((b₀ + b₂ - 2 * r1) + (b₁ + (b₃ + b₄ - 2 * r2) - 2 * r3) - 2 * r4) + b₅ - 2 * b₅ = 0; omega

variable (b₀ b₁ b₂ b₃ b₄ b₅)

/-- The orthonormal basis of the invariant vectors of six spins, numbered by the labels of total spin zero, of
joint eigenvectors of `(J₁ + J₃)²`, `(J₄ + J₅)²` and `(J₂ + J₄ + J₅)²`. -/
theorem exists_six_dec :
    ∃ e : SixIdx b₀ b₁ b₂ b₃ b₄ b₅ → SixSpace b₀ b₁ b₂ b₃ b₄ b₅ → ℂ,
      (∀ t, sixDim b₀ b₁ b₂ b₃ b₄ b₅ t = 0 → ∀ k, sixTotal b₀ b₁ b₂ b₃ b₄ b₅ k *ᵥ e t = 0) ∧
      (∀ t, star (e t) ⬝ᵥ e t = 1) ∧ (∀ t s, t ≠ s → star (e t) ⬝ᵥ e s = 0) ∧
      (∀ φ, (∀ k, sixTotal b₀ b₁ b₂ b₃ b₄ b₅ k *ᵥ φ = 0) →
        φ = ∑ t with sixDim b₀ b₁ b₂ b₃ b₄ b₅ t = 0, (star (e t) ⬝ᵥ φ) • e t) ∧
      (∀ t, casimir (six13 b₀ b₁ b₂ b₃ b₄ b₅) *ᵥ e t = cas (b₀ + b₂ - 2 * t.1.1.1.1.2.1) • e t) ∧
      (∀ t, casimir (six45 b₀ b₁ b₂ b₃ b₄ b₅) *ᵥ e t = cas (b₃ + b₄ - 2 * t.1.1.1.2.1.2.2.1) • e t) ∧
      (∀ t, casimir (six245 b₀ b₁ b₂ b₃ b₄ b₅) *ᵥ e t =
        cas (b₁ + (b₃ + b₄ - 2 * t.1.1.1.2.1.2.2.1) - 2 * t.1.1.1.2.2.1) • e t) := by
  obtain ⟨U13, D13, -⟩ := (Dec.single b₀).tensor (Dec.single b₂)
  obtain ⟨U45, D45, -⟩ := (Dec.single b₃).tensor (Dec.single b₄)
  obtain ⟨U3, D3, H3⟩ := (Dec.single b₁).tensor D45
  obtain ⟨U5, D5, H5⟩ := D13.tensor D3
  obtain ⟨U6, D6, H6⟩ := D5.tensor (Dec.single b₅)
  have hrep := (((spinMat_isRep b₀).tens (spinMat_isRep b₂)).tens
    ((spinMat_isRep b₁).tens ((spinMat_isRep b₃).tens (spinMat_isRep b₄)))).tens (spinMat_isRep b₅)
  obtain ⟨I1, I2, I3, I4⟩ := D6.invariants hrep
  refine ⟨fun t => (U6 t).col 0, I1, I2, I3, I4, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · refine col_eigen (C := casimir (six13 b₀ b₁ b₂ b₃ b₄ b₅)) (U := U6 t) ?_ 0
    obtain ⟨V6, h6⟩ := H6 t
    obtain ⟨V5, h5⟩ := H5 t.1.1
    rw [casimir_six13, h6]
    refine pull_left ?_ _ _
    rw [h5]
    exact pull_left (casimir_mul (D13.inter t.1.1.1.1)) _ _
  · refine col_eigen (C := casimir (six45 b₀ b₁ b₂ b₃ b₄ b₅)) (U := U6 t) ?_ 0
    obtain ⟨V6, h6⟩ := H6 t
    obtain ⟨V5, h5⟩ := H5 t.1.1
    obtain ⟨V3, h3⟩ := H3 t.1.1.1.2
    rw [casimir_six45, h6]
    refine pull_left ?_ _ _
    rw [h5]
    refine pull_right ?_ _ _
    rw [h3]
    exact pull_right (casimir_mul (D45.inter t.1.1.1.2.1.2)) _ _
  · refine col_eigen (C := casimir (six245 b₀ b₁ b₂ b₃ b₄ b₅)) (U := U6 t) ?_ 0
    obtain ⟨V6, h6⟩ := H6 t
    obtain ⟨V5, h5⟩ := H5 t.1.1
    rw [casimir_six245, h6]
    refine pull_left ?_ _ _
    rw [h5]
    exact pull_right (casimir_mul (D3.inter t.1.1.1.2)) _ _

end Space

end VolumeGap
