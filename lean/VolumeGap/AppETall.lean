/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`), Lemma E.1: a zigzag with at least as many rows as
columns is injective, and `λ(T) = σ_min(B)`. The final statements are in `AppE.lean`.
-/
import VolumeGap.AppELinks
import VolumeGap.EvenChain

namespace VolumeGap

open Matrix Finset Module.End

/-! ### The bipartite matrix of an injective block -/

section Bipartite

variable {r c : Type*} [Fintype r] [DecidableEq r] [Fintype c] [DecidableEq c]

omit [DecidableEq r] [DecidableEq c] in
lemma bip_mulVec (B : Matrix r c ℝ) (z : r ⊕ c → ℝ) :
    fromBlocks 0 B Bᵀ 0 *ᵥ z = Sum.elim (B *ᵥ (z ∘ Sum.inr)) (Bᵀ *ᵥ (z ∘ Sum.inl)) := by
  rw [fromBlocks_mulVec, zero_mulVec, zero_mulVec, zero_add, add_zero]

lemma bip_eigen {B : Matrix r c ℝ} {μ : ℝ} (hμ : HasEigenvalue (toLin' (fromBlocks 0 B Bᵀ 0)) μ) (h0 : μ ≠ 0) :
    HasEigenvalue (toLin' (Bᵀ * B)) (μ ^ 2) := by
  obtain ⟨z, hz0, hz⟩ := hasEigenvalue_iff_mulVec.1 hμ
  rw [bip_mulVec] at hz
  have e1 : B *ᵥ (z ∘ Sum.inr) = μ • (z ∘ Sum.inl) := funext fun i => congrFun hz (Sum.inl i)
  have e2 : Bᵀ *ᵥ (z ∘ Sum.inl) = μ • (z ∘ Sum.inr) := funext fun i => congrFun hz (Sum.inr i)
  refine hasEigenvalue_iff_mulVec.2 ⟨z ∘ Sum.inr, fun h => hz0 ?_, ?_⟩
  · rw [h, mulVec_zero] at e1
    have e3 : z ∘ Sum.inl = 0 := (smul_eq_zero.1 e1.symm).resolve_left h0
    funext i
    rcases i with i | i
    · exact congrFun e3 i
    · exact congrFun h i
  · rw [← mulVec_mulVec, e1, mulVec_smul, e2, smul_smul, sq]

/-- For an injective `B` the smallest nonzero eigenvalue modulus of `(0 B; Bᵀ 0)` is `σ_min(B)`. -/
theorem qmin_bip {B : Matrix r c ℝ} (hB : Function.Injective B.mulVec) :
    qmin (fromBlocks 0 B Bᵀ 0) = smin B := by
  rcases isEmpty_or_nonempty c with hc | hc
  · have : nonzeroModuli (fromBlocks 0 B Bᵀ 0) = ∅ := by
      ext t
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨μ, hμ, h0, -⟩
      obtain ⟨x, hx, -⟩ := hasEigenvalue_iff_mulVec.1 (bip_eigen hμ h0)
      exact hx (Subsingleton.elim _ _)
    rw [qmin, this, Real.sInf_empty, smin, lamMin_of_isEmpty, Real.sqrt_zero]
  · have hl := lamMin_isLeast (gram_isHermitian B)
    have hpos : 0 < smin B := Real.sqrt_pos.2 (lamMin_gram_pos hB)
    refine IsLeast.csInf_eq ⟨⟨smin B, ?_, hpos.ne', (abs_of_pos hpos).symm⟩, ?_⟩
    · obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hl.1
      refine hasEigenvalue_iff_mulVec.2 ⟨Sum.elim (B *ᵥ x) (smin B • x), fun h => hx0 ?_, ?_⟩
      · have : smin B • x = 0 := funext fun i => congrFun h (Sum.inr i)
        exact (smul_eq_zero.1 this).resolve_left hpos.ne'
      · rw [bip_mulVec, Sum.elim_comp_inr, Sum.elim_comp_inl, mulVec_mulVec, hx, mulVec_smul, ← smin_sq]
        funext i
        rcases i with i | i
        · rfl
        · simp only [Sum.elim_inr, Pi.smul_apply, smul_eq_mul]; ring
    · rintro t ⟨μ, hμ, h0, rfl⟩
      rw [smin, ← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (hl.2 (bip_eigen hμ h0))

end Bipartite

/-! ### A zigzag with no surplus column is injective -/

variable {S a₂ a₃ a₄ a₅ : ℕ} {δ : ℤ}

lemma mem_gridDiag' {p : ℤ × ℤ} : p ∈ gridDiag S a₂ a₃ a₄ a₅ δ ↔ p ∈ gridSite S a₂ a₃ a₄ a₅ ∧ p.1 - p.2 = δ :=
  mem_filter

/-- With no surplus column, every column has a row below it, or every column has a row above it. -/
lemma tall_ends (h2 : δ + 2 ≤ S)
    (h : (gridDiag S a₂ a₃ a₄ a₅ (δ + 2)).card ≤ (gridDiag S a₂ a₃ a₄ a₅ δ).card) :
    (∀ x y : ℤ, (x, y) ∈ gridDiag S a₂ a₃ a₄ a₅ (δ + 2) → (x - 2, y) ∈ gridSite S a₂ a₃ a₄ a₅) ∨
      ∀ x y : ℤ, (x, y) ∈ gridDiag S a₂ a₃ a₄ a₅ (δ + 2) → (x, y + 2) ∈ gridSite S a₂ a₃ a₄ a₅ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨⟨x, y, h3, h4⟩, x', y', h5, h6⟩ := hcon
  have key : (gridDiag S a₂ a₃ a₄ a₅ δ).card ≤ ((gridDiag S a₂ a₃ a₄ a₅ (δ + 2)).erase (x, y)).card := by
    refine card_le_card_of_injOn (fun p => (p.1 + 2, p.2)) (fun q hq => ?_) fun p _ q _ hpq => ?_
    · obtain ⟨q1, q2⟩ := q
      have hq' := mem_gridDiag'.1 hq
      refine mem_erase.2 ⟨fun h7 => h4 ?_, mem_gridDiag'.2 ⟨?_, by dsimp only; omega⟩⟩
      · simp only [Prod.mk.injEq] at h7
        obtain ⟨rfl, rfl⟩ := h7
        simpa using hq'.1
      · rw [mem_gridDiag', mem_gridSite] at h3 h5
        rw [mem_gridSite] at h4 h6 hq' ⊢
        dsimp only at *
        omega
    · simp only [Prod.mk.injEq] at hpq
      exact Prod.ext (by omega) (by omega)
  rw [card_erase_of_mem h3] at key
  have : 0 < (gridDiag S a₂ a₃ a₄ a₅ (δ + 2)).card := card_pos.2 ⟨_, h3⟩
  omega

/-- A row of the block `Z(δ + 2, δ)`: the two links of the row `(x, y)`. -/
lemma zBlock_row {v : ℤ × ℤ → ℝ} (hv : ∀ p, p ∉ gridDiag S a₂ a₃ a₄ a₅ (δ + 2) → v p = 0) {x y : ℤ}
    (hr : (x, y) ∈ gridDiag S a₂ a₃ a₄ a₅ δ) :
    (zBlock S a₂ a₃ a₄ a₅ (δ + 2) δ *ᵥ fun q => v q) ⟨(x, y), hr⟩ =
      gridX S a₂ a₃ (x + 2, y) / 4 * v (x + 2, y) + gridD S a₄ a₅ (x, y) / 4 * v (x, y - 2) := by
  obtain ⟨h1, h2⟩ := mem_gridDiag'.1 hr
  change ∑ q : gridDiag S a₂ a₃ a₄ a₅ (δ + 2), tEntry S a₂ a₃ a₄ a₅ (x, y) q * v q = _
  have hsub : gridDiag S a₂ a₃ a₄ a₅ (δ + 2) ⊆ gridSite S a₂ a₃ a₄ a₅ := filter_subset _ _
  rw [sum_coe_sort (gridDiag S a₂ a₃ a₄ a₅ (δ + 2)) fun q => tEntry S a₂ a₃ a₄ a₅ (x, y) q * v q,
    sum_subset hsub (fun q _ hq => by rw [hv q hq, mul_zero])]
  unfold tEntry
  rw [sum_linkKernel_mul (fun q hq => by
    have := gridEntry_closed (α := 1 / 4) (β := 1 / 4) h1 hq
    rwa [← tEntry_eq_gridEntry] at this), linkOp]
  have e1 : v (x - 2, y) = 0 := hv _ fun h => by
    have := (mem_gridDiag'.1 h).2; dsimp only at this h2; omega
  have e2 : v (x, y + 2) = 0 := hv _ fun h => by
    have := (mem_gridDiag'.1 h).2; dsimp only at this h2; omega
  dsimp only
  rw [e1, e2]; ring

/-- **Lemma E.1**, one chain: a zigzag with at least as many rows as columns is injective. -/
theorem zBlock_injective (h1 : -(S : ℤ) ≤ δ) (h2 : δ + 2 ≤ S)
    (h : (gridDiag S a₂ a₃ a₄ a₅ (δ + 2)).card ≤ (gridDiag S a₂ a₃ a₄ a₅ δ).card) :
    Function.Injective (zBlock S a₂ a₃ a₄ a₅ (δ + 2) δ).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  rw [coe_mulVecLin] at hw
  let v : ℤ × ℤ → ℝ := fun p => if hp : p ∈ gridDiag S a₂ a₃ a₄ a₅ (δ + 2) then w ⟨p, hp⟩ else 0
  have hv : ∀ p, p ∉ gridDiag S a₂ a₃ a₄ a₅ (δ + 2) → v p = 0 := fun p hp => dite_eq_right hp
  have hvw : (fun q : gridDiag S a₂ a₃ a₄ a₅ (δ + 2) => v q) = w := funext fun q => dite_eq_left q.2
  have row : ∀ x y, (x, y) ∈ gridDiag S a₂ a₃ a₄ a₅ δ →
      gridX S a₂ a₃ (x + 2, y) / 4 * v (x + 2, y) + gridD S a₄ a₅ (x, y) / 4 * v (x, y - 2) = 0 := fun x y hr => by
    rw [← zBlock_row hv hr, hvw, hw]; rfl
  have main : ∀ p, v p = 0 := by
    rcases tall_ends h2 h with h3 | h3
    · -- from below
      have : ∀ n : ℕ, ∀ x y : ℤ, x ≤ n → v (x, y) = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro x y hxn
          by_cases hp : (x, y) ∈ gridDiag S a₂ a₃ a₄ a₅ (δ + 2)
          · have h4 := h3 x y hp
            obtain ⟨h5, h6⟩ := mem_gridDiag'.1 hp
            have hr := row (x - 2) y (mem_gridDiag'.2 ⟨h4, by dsimp only at h6 ⊢; omega⟩)
            have h7 : 0 ≤ x - 2 := by rw [mem_gridSite] at h4; dsimp only at h4; omega
            rw [ih (n - 1) (by omega) (x - 2) (y - 2) (by omega), mul_zero, add_zero, sub_add_cancel] at hr
            exact (mul_eq_zero.1 hr).resolve_left (div_pos (gridX_pos_of_mem h5 h4) (by norm_num)).ne'
          · exact hv _ hp
      exact fun p => this p.1.toNat p.1 p.2 (by omega)
    · -- from above
      have : ∀ n : ℕ, ∀ x y : ℤ, (a₂ : ℤ) + a₃ - x ≤ n → v (x, y) = 0 := by
        intro n
        induction n using Nat.strong_induction_on with
        | _ n ih =>
          intro x y hxn
          by_cases hp : (x, y) ∈ gridDiag S a₂ a₃ a₄ a₅ (δ + 2)
          · have h4 := h3 x y hp
            obtain ⟨h5, h6⟩ := mem_gridDiag'.1 hp
            have hr := row x (y + 2) (mem_gridDiag'.2 ⟨h4, by dsimp only at h6 ⊢; omega⟩)
            have h8 : v (x + 2, y + 2) = 0 := by
              by_cases hq : (x + 2, y + 2) ∈ gridDiag S a₂ a₃ a₄ a₅ (δ + 2)
              · have h7 := (mem_gridDiag'.1 hq).1
                rw [mem_gridSite] at h7; dsimp only at h7
                exact ih (n - 1) (by omega) (x + 2) (y + 2) (by omega)
              · exact hv _ hq
            rw [h8, mul_zero, zero_add, add_sub_cancel_right] at hr
            exact (mul_eq_zero.1 hr).resolve_left (div_pos (gridD_pos_of_mem h4 (by simpa using h5)) (by norm_num)).ne'
          · exact hv _ hp
      exact fun p => this ((a₂ : ℤ) + a₃ - p.1).toNat p.1 p.2 (by omega)
  rw [← hvw]
  exact funext fun q => main q

/-! ### The matrix `T` and its block -/

/-- `T = J₁·(J₂ × J₃ + J₄ × J₅)` at `j₁ = 3/2`: the matrix of Proposition 4.4 with both weights `1/4`. -/
noncomputable abbrev tMatrix (a₂ a₃ a₄ a₅ : ℕ) := gridMatrix (1 / 4) (1 / 4) 3 a₂ a₃ a₄ a₅

/-- The bipartite block `B = (D₀ 0; N D₁)` of `T` at `j₁ = 3/2`. -/
noncomputable def tBlock (a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridDiag 3 a₂ a₃ a₄ a₅ (-3) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 1)
      (gridDiag 3 a₂ a₃ a₄ a₅ (-1) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 3) ℝ :=
  lowerBlock (zigD₀ a₂ a₃ a₄ a₅) (zigN a₂ a₃ a₄ a₅) (zigD₁ a₂ a₃ a₄ a₅)

/-- The sites, sorted into the rows and the columns of `B`. -/
def blockSite (a₂ a₃ a₄ a₅ : ℕ) :
    (gridDiag 3 a₂ a₃ a₄ a₅ (-3) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 1) ⊕
      (gridDiag 3 a₂ a₃ a₄ a₅ (-1) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 3) → gridSite 3 a₂ a₃ a₄ a₅ :=
  Sum.elim (Sum.elim (fun p => ⟨p, (mem_gridDiag'.1 p.2).1⟩) fun p => ⟨p, (mem_gridDiag'.1 p.2).1⟩)
    (Sum.elim (fun p => ⟨p, (mem_gridDiag'.1 p.2).1⟩) fun p => ⟨p, (mem_gridDiag'.1 p.2).1⟩)

lemma blockSite_bijective (a₂ a₃ a₄ a₅ : ℕ) : Function.Bijective (blockSite a₂ a₃ a₄ a₅) := by
  constructor
  · intro i j hij
    have hij := congrArg Subtype.val hij
    rcases i with (⟨p, hp⟩ | ⟨p, hp⟩) | (⟨p, hp⟩ | ⟨p, hp⟩) <;> rcases j with (⟨q, hq⟩ | ⟨q, hq⟩) | (⟨q, hq⟩ | ⟨q, hq⟩) <;>
      change p = q at hij <;> subst hij <;> first
        | rfl
        | (exfalso; have h1 := (mem_gridDiag'.1 hp).2; have h2 := (mem_gridDiag'.1 hq).2; omega)
  · rintro ⟨p, hp⟩
    have h := mem_gridSite.1 hp
    have h' : p.1 - p.2 = -3 ∨ p.1 - p.2 = 1 ∨ p.1 - p.2 = -1 ∨ p.1 - p.2 = 3 := by omega
    rcases h' with h' | h' | h' | h'
    · exact ⟨Sum.inl (Sum.inl ⟨p, mem_gridDiag'.2 ⟨hp, h'⟩⟩), rfl⟩
    · exact ⟨Sum.inl (Sum.inr ⟨p, mem_gridDiag'.2 ⟨hp, h'⟩⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨p, mem_gridDiag'.2 ⟨hp, h'⟩⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inr ⟨p, mem_gridDiag'.2 ⟨hp, h'⟩⟩), rfl⟩

/-- `T` is `(0 B; Bᵀ 0)` when the rows of `B` come first. -/
theorem tMatrix_eq_blocks (a₂ a₃ a₄ a₅ : ℕ) :
    (tMatrix a₂ a₃ a₄ a₅).submatrix (blockSite a₂ a₃ a₄ a₅) (blockSite a₂ a₃ a₄ a₅) =
      fromBlocks 0 (tBlock a₂ a₃ a₄ a₅) (tBlock a₂ a₃ a₄ a₅)ᵀ 0 := by
  ext i j
  have e : ∀ p q, gridEntry (1 / 4) (1 / 4) 3 a₂ a₃ a₄ a₅ p q = tEntry 3 a₂ a₃ a₄ a₅ p q := fun p q => by
    rw [tEntry_eq_gridEntry]
  rcases i with (⟨p, hp⟩ | ⟨p, hp⟩) | (⟨p, hp⟩ | ⟨p, hp⟩) <;> rcases j with (⟨q, hq⟩ | ⟨q, hq⟩) | (⟨q, hq⟩ | ⟨q, hq⟩) <;>
    change gridEntry (1 / 4) (1 / 4) 3 a₂ a₃ a₄ a₅ p q = _ <;> rw [e] <;> first
      | rfl
      | exact tEntry_symm p q
      | (have h1 := (mem_gridDiag'.1 hp).2
         have h2 := (mem_gridDiag'.1 hq).2
         exact linkKernel_eq_zero_of_diag (by omega) (by omega))

theorem tBlock_injective (h₀ : (gridDiag 3 a₂ a₃ a₄ a₅ (-1)).card ≤ (gridDiag 3 a₂ a₃ a₄ a₅ (-3)).card)
    (h₁ : (gridDiag 3 a₂ a₃ a₄ a₅ 3).card ≤ (gridDiag 3 a₂ a₃ a₄ a₅ 1).card) :
    Function.Injective (zigD₀ a₂ a₃ a₄ a₅).mulVec ∧ Function.Injective (zigD₁ a₂ a₃ a₄ a₅).mulVec ∧
      Function.Injective (tBlock a₂ a₃ a₄ a₅).mulVec := by
  have e0 := zBlock_injective (S := 3) (δ := -3) (by norm_num) (by norm_num) h₀
  have e1 := zBlock_injective (S := 3) (δ := 1) (by norm_num) (by norm_num) h₁
  exact ⟨e0, e1, lowerBlock_injective _ e0 e1⟩

theorem qmin_tMatrix (h : Function.Injective (tBlock a₂ a₃ a₄ a₅).mulVec) :
    qmin (tMatrix a₂ a₃ a₄ a₅) = smin (tBlock a₂ a₃ a₄ a₅) := by
  rw [← qmin_bip h, ← tMatrix_eq_blocks]
  exact (qmin_submatrix (Equiv.ofBijective _ (blockSite_bijective a₂ a₃ a₄ a₅)) _).symm

end VolumeGap
