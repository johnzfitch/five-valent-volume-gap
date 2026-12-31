/-
"The Volume Gap at Five-Valent Vertices", Section 6.4: the grid matrix at `j₁ = 1` and its middle
diagonal. The two colour classes are the diagonal `b = c` and the two walls `b - c = ±1`, so the
positive eigenvalues of `8T` are the roots of those of `BᵀB`, which acts on the diagonal.
-/
import VolumeGap.Grid

namespace VolumeGap

open Matrix Finset Module.End

variable {a₂ a₃ a₄ a₅ : ℕ}

/-! ### The square of the grid matrix on the middle diagonal -/

/-- The function on the lattice with the values `φ` on the diagonal. -/
def onDiag (φ : ℤ → ℝ) (p : ℤ × ℤ) : ℝ := if p.1 = p.2 then φ p.1 else 0

/-- `gridOp` maps functions that vanish outside the grid to such functions. -/
lemma gridOp_support {α β : ℝ} {S : ℕ} {v : ℤ × ℤ → ℝ}
    (hv : ∀ p, p ∉ gridSite S a₂ a₃ a₄ a₅ → v p = 0) {p : ℤ × ℤ}
    (hp : p ∉ gridSite S a₂ a₃ a₄ a₅) : gridOp α β S a₂ a₃ a₄ a₅ v p = 0 := by
  have hX : ∀ q : ℤ × ℤ, ¬(q ∈ gridSite S a₂ a₃ a₄ a₅ ↔ (q.1 - 2, q.2) ∈ gridSite S a₂ a₃ a₄ a₅) →
      gridX S a₂ a₃ q = 0 := fun q => gridX_eq_zero_of_mem_xor
  have hD : ∀ q : ℤ × ℤ, ¬(q ∈ gridSite S a₂ a₃ a₄ a₅ ↔ (q.1, q.2 - 2) ∈ gridSite S a₂ a₃ a₄ a₅) →
      gridD S a₄ a₅ q = 0 := fun q => gridD_eq_zero_of_mem_xor
  obtain ⟨b, c⟩ := p
  have t1 : gridX S a₂ a₃ (b + 2, c) * v (b + 2, c) = 0 := by
    by_cases h : (b + 2, c) ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [hX _ (by simp only [add_sub_cancel_right]; tauto), zero_mul]
    · rw [hv _ h, mul_zero]
  have t2 : gridX S a₂ a₃ (b, c) * v (b - 2, c) = 0 := by
    by_cases h : (b - 2, c) ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [hX _ (by dsimp only; tauto), zero_mul]
    · rw [hv _ h, mul_zero]
  have t3 : gridD S a₄ a₅ (b, c + 2) * v (b, c + 2) = 0 := by
    by_cases h : (b, c + 2) ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [hD _ (by simp only [add_sub_cancel_right]; tauto), zero_mul]
    · rw [hv _ h, mul_zero]
  have t4 : gridD S a₄ a₅ (b, c) * v (b, c - 2) = 0 := by
    by_cases h : (b, c - 2) ∈ gridSite S a₂ a₃ a₄ a₅
    · rw [hD _ (by dsimp only; tauto), zero_mul]
    · rw [hv _ h, mul_zero]
  rw [gridOp_apply]
  dsimp only
  linear_combination |α| * t1 + |α| * t2 + |β| * t3 + |β| * t4

/-- `(8T)²` at a diagonal site, from the functions on the diagonal. -/
lemma gridOp_sq_onDiag (φ : ℤ → ℝ) (L : ℤ) :
    gridOp 2 2 2 a₂ a₃ a₄ a₅ (gridOp 2 2 2 a₂ a₃ a₄ a₅ (onDiag φ)) (L, L) =
      4 * (gridX 2 a₂ a₃ (L, L) *
            (gridX 2 a₂ a₃ (L, L) * φ L + gridX 2 a₄ a₅ (L, L - 2) * φ (L - 2)) +
          gridX 2 a₄ a₅ (L, L) *
            (gridX 2 a₄ a₅ (L, L) * φ L + gridX 2 a₂ a₃ (L, L - 2) * φ (L - 2)) +
          gridX 2 a₂ a₃ (L + 2, L) *
            (gridX 2 a₂ a₃ (L + 2, L) * φ L + gridX 2 a₄ a₅ (L + 2, L + 2) * φ (L + 2)) +
          gridX 2 a₄ a₅ (L + 2, L) *
            (gridX 2 a₄ a₅ (L + 2, L) * φ L + gridX 2 a₂ a₃ (L + 2, L + 2) * φ (L + 2))) := by
  have d1 : ¬(L + 2 + 2 = L) := by omega
  have d2 : ¬(L = L + 2 + 2) := by omega
  have d3 : ¬(L - 2 - 2 = L) := by omega
  have d4 : ¬(L = L - 2 - 2) := by omega
  have d5 : ¬(L + 2 = L - 2) := by omega
  have d6 : ¬(L - 2 = L + 2) := by omega
  simp only [gridOp_apply, gridD_eq_gridX_swap, Prod.swap_prod_mk, onDiag, add_sub_cancel_right,
    sub_add_cancel, d1, d2, d3, d4, d5, d6, ite_true, ite_false, abs_two]
  ring

/-- The colouring: the middle diagonal against the walls. -/
def wallColour (p : ℤ × ℤ) : Bool := decide (p.1 ≠ p.2)

lemma gridMatrix_wallColour (p q : gridSite 2 a₂ a₃ a₄ a₅) (h : wallColour p = wallColour q) :
    gridMatrix 2 2 2 a₂ a₃ a₄ a₅ p q = 0 := by
  have hp := mem_gridSite.1 p.2
  have hq := mem_gridSite.1 q.2
  simp only [wallColour, decide_eq_decide] at h
  unfold gridMatrix gridEntry linkKernel
  split_ifs <;> first | rfl | (exfalso; omega)

/-- The positive eigenvalues of `8T` through the middle diagonal: `μ` is an eigenvalue if and only
if `μ²` is one of `BᵀB`. -/
lemma hasEigenvalue_iff_diag {μ : ℝ} (hμ : 0 < μ) :
    HasEigenvalue (toLin' (gridMatrix 2 2 2 a₂ a₃ a₄ a₅)) μ ↔
      ∃ φ : ℤ → ℝ, (∀ L, (L, L) ∉ gridSite 2 a₂ a₃ a₄ a₅ → φ L = 0) ∧ (∃ L, φ L ≠ 0) ∧
        ∀ L, (L, L) ∈ gridSite 2 a₂ a₃ a₄ a₅ →
          gridOp 2 2 2 a₂ a₃ a₄ a₅ (gridOp 2 2 2 a₂ a₃ a₄ a₅ (onDiag φ)) (L, L) =
            μ ^ 2 * φ L := by
  -- the square of the matrix is the square of `gridOp`
  have hsq : ∀ (x : gridSite 2 a₂ a₃ a₄ a₅ → ℝ) (v : ℤ × ℤ → ℝ),
      (∀ p, p ∉ gridSite 2 a₂ a₃ a₄ a₅ → v p = 0) → (∀ p, x p = v p) →
      ∀ p : gridSite 2 a₂ a₃ a₄ a₅, (gridMatrix 2 2 2 a₂ a₃ a₄ a₅ *ᵥ
        (gridMatrix 2 2 2 a₂ a₃ a₄ a₅ *ᵥ x)) p =
          gridOp 2 2 2 a₂ a₃ a₄ a₅ (gridOp 2 2 2 a₂ a₃ a₄ a₅ v) p := by
    intro x v hv hx p
    have e1 : (fun q => if h : q ∈ gridSite 2 a₂ a₃ a₄ a₅ then x ⟨q, h⟩ else 0) = v := by
      funext q
      by_cases h : q ∈ gridSite 2 a₂ a₃ a₄ a₅
      · simp only [h, dite_true]; exact hx ⟨q, h⟩
      · simp only [h, dite_false]; exact (hv q h).symm
    rw [gridMatrix_mulVec]
    congr 1
    funext q
    by_cases h : q ∈ gridSite 2 a₂ a₃ a₄ a₅
    · simp only [h, dite_true]; rw [gridMatrix_mulVec, e1]
    · simp only [h, dite_false]; exact (gridOp_support hv h).symm
  constructor
  · intro h
    obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (col := fun p : gridSite 2 a₂ a₃ a₄ a₅ => wallColour p)
      gridMatrix_wallColour h hμ.ne'
    refine ⟨fun L => if h : (L, L) ∈ gridSite 2 a₂ a₃ a₄ a₅ then x ⟨(L, L), h⟩ else 0,
      fun L hL => by simp [hL], ?_, fun L hL => ?_⟩
    · obtain ⟨⟨⟨b, c⟩, hp⟩, hne⟩ := Function.ne_iff.1 hx0
      by_cases hbc : b = c
      · subst hbc
        exact ⟨b, by simpa [hp] using hne⟩
      · exact absurd (hx _ (by simp [wallColour, hbc])) hne
    · rw [← hsq x _ ?_ ?_ ⟨(L, L), hL⟩, hxx]
      · simp [hL]
      · rintro ⟨b, c⟩ hp
        by_cases hbc : b = c
        · subst hbc; simp [onDiag, hp]
        · simp [onDiag, hbc]
      · rintro ⟨⟨b, c⟩, hp⟩
        by_cases hbc : b = c
        · subst hbc; simp [onDiag, hp]
        · simp only [onDiag, hbc, ite_false]
          exact hx _ (by simp [wallColour, hbc])
  · rintro ⟨φ, hφ, ⟨L₀, hL₀⟩, h⟩
    have hv : ∀ p, p ∉ gridSite 2 a₂ a₃ a₄ a₅ → onDiag φ p = 0 := by
      rintro ⟨b, c⟩ hp
      by_cases hbc : b = c
      · subst hbc; simp [onDiag, hφ b hp]
      · simp [onDiag, hbc]
    obtain ⟨x, hxd⟩ : ∃ x : gridSite 2 a₂ a₃ a₄ a₅ → ℝ,
        x = fun p : gridSite 2 a₂ a₃ a₄ a₅ => onDiag φ p := ⟨_, rfl⟩
    have hL₀' : (L₀, L₀) ∈ gridSite 2 a₂ a₃ a₄ a₅ := by
      by_contra hn; exact hL₀ (hφ _ hn)
    have hx0 : x ≠ 0 := fun h0 => hL₀ (by
      have := congrFun h0 ⟨(L₀, L₀), hL₀'⟩
      simpa [hxd, onDiag] using this)
    have hx1 : ∀ p : gridSite 2 a₂ a₃ a₄ a₅, wallColour p = true → x p = 0 := by
      intro p hp
      have : ¬(p : ℤ × ℤ).1 = (p : ℤ × ℤ).2 := by simpa [wallColour] using hp
      simp [hxd, onDiag, this]
    have hMx : ∀ p : gridSite 2 a₂ a₃ a₄ a₅, wallColour p = false →
        (gridMatrix 2 2 2 a₂ a₃ a₄ a₅ *ᵥ x) p = 0 := fun p hp =>
      mulVec_eq_zero_of_class (col := fun p : gridSite 2 a₂ a₃ a₄ a₅ => wallColour p) gridMatrix_wallColour hx1 hp
    have hxx : gridMatrix 2 2 2 a₂ a₃ a₄ a₅ *ᵥ (gridMatrix 2 2 2 a₂ a₃ a₄ a₅ *ᵥ x) = μ ^ 2 • x := by
      funext p
      cases hp : wallColour p
      · have hd : (p : ℤ × ℤ).1 = (p : ℤ × ℤ).2 := by simpa [wallColour] using hp
        have hp' : (p : ℤ × ℤ) = ((p : ℤ × ℤ).1, (p : ℤ × ℤ).1) := Prod.ext rfl hd.symm
        have h1 := h (p : ℤ × ℤ).1 (by rw [← hp']; exact p.2)
        rw [← hp'] at h1
        rw [hsq x _ hv (fun q => by rw [hxd]) p, h1]
        simp [hxd, onDiag, hd]
      · rw [mulVec_eq_zero_of_class (col := fun p : gridSite 2 a₂ a₃ a₄ a₅ => !wallColour p)
          (fun i j hij => gridMatrix_wallColour i j (by simpa using hij))
          (fun i hi => hMx i (by simpa using hi)) (by simpa using hp)]
        simp [hx1 p hp]
    by_cases hy : gridMatrix 2 2 2 a₂ a₃ a₄ a₅ *ᵥ x + μ • x = 0
    · have h1 := hasEigenvalue_neg (col := fun p : gridSite 2 a₂ a₃ a₄ a₅ => wallColour p)
        gridMatrix_wallColour (hasEigenvalue_iff_mulVec.2
          ⟨x, hx0, show _ = (-μ) • x by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hy⟩)
      rwa [neg_neg] at h1
    · refine hasEigenvalue_iff_mulVec.2 ⟨_, hy, ?_⟩
      rw [mulVec_add, hxx, mulVec_smul, smul_add, smul_smul, ← sq, add_comm]

end VolumeGap
