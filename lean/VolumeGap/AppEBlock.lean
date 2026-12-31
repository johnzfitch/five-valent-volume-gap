/-
"The Volume Gap at Five-Valent Vertices", Appendix E (`appD_z32.tex`): the two-chain inequality of
Section 6, Corollary E.4 and Lemma E.8, for arbitrary real matrices. The final statements are in `AppE.lean`.
-/
import VolumeGap.AppELin

namespace VolumeGap

open Matrix Finset

section Block

variable {r₀ c₀ r₁ c₁ : Type*} [Fintype r₀] [Fintype c₀] [DecidableEq c₀] [Fintype r₁] [Fintype c₁]
  [DecidableEq c₁]

/-- The block `B = (D₀ 0; N D₁)` of Appendix E: the rows and the columns of zigzag `0` come first. -/
def lowerBlock (D₀ : Matrix r₀ c₀ ℝ) (N : Matrix r₁ c₀ ℝ) (D₁ : Matrix r₁ c₁ ℝ) :
    Matrix (r₀ ⊕ r₁) (c₀ ⊕ c₁) ℝ := fromBlocks D₀ 0 N D₁

omit [Fintype r₀] [DecidableEq c₀] [Fintype r₁] [DecidableEq c₁] in
lemma lowerBlock_mulVec (D₀ : Matrix r₀ c₀ ℝ) (N : Matrix r₁ c₀ ℝ) (D₁ : Matrix r₁ c₁ ℝ) (z : c₀ ⊕ c₁ → ℝ) :
    lowerBlock D₀ N D₁ *ᵥ z = Sum.elim (D₀ *ᵥ (z ∘ Sum.inl)) (N *ᵥ (z ∘ Sum.inl) + D₁ *ᵥ (z ∘ Sum.inr)) := by
  rw [lowerBlock, fromBlocks_mulVec, zero_mulVec, add_zero]

omit [DecidableEq c₀] [DecidableEq c₁] in
/-- `‖B(x, y)‖² = ‖D₀ x‖² + ‖N x + D₁ y‖²`. -/
lemma lowerBlock_sq (D₀ : Matrix r₀ c₀ ℝ) (N : Matrix r₁ c₀ ℝ) (D₁ : Matrix r₁ c₁ ℝ) (z : c₀ ⊕ c₁ → ℝ) :
    ∑ i, (lowerBlock D₀ N D₁ *ᵥ z) i ^ 2 = ∑ i, (D₀ *ᵥ (z ∘ Sum.inl)) i ^ 2 +
      ∑ i, ((N *ᵥ (z ∘ Sum.inl)) i + (D₁ *ᵥ (z ∘ Sum.inr)) i) ^ 2 := by
  rw [lowerBlock_mulVec, Fintype.sum_sum_type]
  rfl

omit [DecidableEq c₀] [DecidableEq c₁] [Fintype r₀] [Fintype r₁] in
/-- A block with injective diagonal blocks is injective. -/
lemma lowerBlock_injective {D₀ : Matrix r₀ c₀ ℝ} (N : Matrix r₁ c₀ ℝ) {D₁ : Matrix r₁ c₁ ℝ}
    (h₀ : Function.Injective D₀.mulVec) (h₁ : Function.Injective D₁.mulVec) :
    Function.Injective (lowerBlock D₀ N D₁).mulVec := by
  rw [← coe_mulVecLin, ← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro z hz
  rw [coe_mulVecLin, lowerBlock_mulVec] at hz
  have e0 : D₀ *ᵥ (z ∘ Sum.inl) = 0 := funext fun i => congrFun hz (Sum.inl i)
  have x0 : z ∘ Sum.inl = 0 := h₀ (by rw [e0, mulVec_zero])
  have e1 : D₁ *ᵥ (z ∘ Sum.inr) = 0 := funext fun i => by
    have := congrFun hz (Sum.inr i)
    rw [x0] at this
    simpa using this
  have x1 : z ∘ Sum.inr = 0 := h₁ (by rw [e1, mulVec_zero])
  funext i
  rcases i with i | i
  · exact congrFun x0 i
  · exact congrFun x1 i

omit [DecidableEq c₀] [DecidableEq c₁] [Fintype c₀] [Fintype c₁] [Fintype r₀] in
lemma cross_le {b : ℝ} (hb : b < 1) (n d : r₁ → ℝ) :
    b * ∑ i, d i ^ 2 ≤ ∑ i, (n i + d i) ^ 2 + b / (1 - b) * ∑ i, n i ^ 2 := by
  have h : 0 < 1 - b := by linarith
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have e : (n i + d i) ^ 2 + b / (1 - b) * n i ^ 2 - b * d i ^ 2 = ((1 - b) * d i + n i) ^ 2 / (1 - b) := by
    field_simp; ring
  have := div_nonneg (sq_nonneg ((1 - b) * d i + n i)) h.le
  linarith

omit [DecidableEq c₀] [DecidableEq c₁] [Fintype c₀] [Fintype c₁] [Fintype r₀] in
lemma cross_tau {τ : ℝ} (hτ : 0 < τ) (n d : r₁ → ℝ) :
    τ / (1 + τ) * ∑ i, d i ^ 2 ≤ ∑ i, (n i + d i) ^ 2 + τ * ∑ i, n i ^ 2 := by
  have h1 : 0 < 1 + τ := by linarith
  have h := cross_le (b := τ / (1 + τ)) (by rw [div_lt_one h1]; linarith) n d
  rwa [show τ / (1 + τ) / (1 - τ / (1 + τ)) = τ by field_simp; ring] at h

omit [DecidableEq c₀] [DecidableEq c₁] in
lemma sum_sq_split (z : c₀ ⊕ c₁ → ℝ) :
    ∑ i, z i ^ 2 = ∑ i, (z ∘ Sum.inl) i ^ 2 + ∑ i, (z ∘ Sum.inr) i ^ 2 := by
  rw [Fintype.sum_sum_type]; rfl

/-- The **two-chain inequality** of Section 6 (label `eq:twochain`), for arbitrary real matrices. -/
theorem two_chain (D₀ : Matrix r₀ c₀ ℝ) (N : Matrix r₁ c₀ ℝ) (D₁ : Matrix r₁ c₁ ℝ) {τ : ℝ} (hτ : 0 < τ) :
    min (lamMin (D₀ᵀ * D₀ - τ • (Nᵀ * N))) (τ / (1 + τ) * lamMin (D₁ᵀ * D₁)) ≤ smin (lowerBlock D₀ N D₁) ^ 2 := by
  rw [smin_sq]
  have ht : 0 ≤ τ / (1 + τ) := by positivity
  rcases isEmpty_or_nonempty (c₀ ⊕ c₁) with h | h
  · rw [lamMin_of_isEmpty ((lowerBlock D₀ N D₁)ᵀ * lowerBlock D₀ N D₁)]
    have : IsEmpty c₁ := (isEmpty_sum.1 h).2
    rw [lamMin_of_isEmpty (D₁ᵀ * D₁), mul_zero]
    exact min_le_right _ _
  refine le_lamMin_gram fun z => ?_
  rw [lowerBlock_sq, sum_sq_split, mul_add]
  set x := z ∘ Sum.inl
  set y := z ∘ Sum.inr
  have hs : (D₀ᵀ * D₀ - τ • (Nᵀ * N)).IsHermitian :=
    (gram_isHermitian D₀).sub (by rw [IsHermitian, conjTranspose_smul, star_trivial, gram_isHermitian N])
  have e1 := lamMin_mul_le hs x
  rw [sub_mulVec, smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_gram, dotProduct_gram,
    smul_eq_mul] at e1
  have e2 := mul_le_mul_of_nonneg_left (lamMin_gram_mul_le D₁ y) ht
  have e3 := cross_tau hτ (N *ᵥ x) (D₁ *ᵥ y)
  have x0 : 0 ≤ ∑ i, x i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have y0 : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have e4 := mul_le_mul_of_nonneg_right
    (min_le_left (lamMin (D₀ᵀ * D₀ - τ • (Nᵀ * N))) (τ / (1 + τ) * lamMin (D₁ᵀ * D₁))) x0
  have e5 := mul_le_mul_of_nonneg_right
    (min_le_right (lamMin (D₀ᵀ * D₀ - τ • (Nᵀ * N))) (τ / (1 + τ) * lamMin (D₁ᵀ * D₁))) y0
  linarith

omit [DecidableEq c₁] [Fintype c₁] in
/-- The square of the coupling, from the coupling identity. -/
lemma coupling_sq {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {Λ : c₀ → ℝ}
    (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ) (x : c₀ → ℝ) :
    ∑ i, (N *ᵥ x) i ^ 2 = 4 / 3 * ∑ i, (D₀ *ᵥ x) i ^ 2 + x ⬝ᵥ diagonal Λ *ᵥ x := by
  rw [← dotProduct_gram, hN, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_gram,
    smul_eq_mul]

/-- `C_Λ ≥ sup_{x ≠ 0} xᵀ Λ x / ‖D₀ x‖²`: the number `C` is an upper bound of the quotients. -/
def IsLambdaBound (D₀ : Matrix r₀ c₀ ℝ) (Λ : c₀ → ℝ) (C : ℝ) : Prop :=
  ∀ x : c₀ → ℝ, x ≠ 0 → (x ⬝ᵥ diagonal Λ *ᵥ x) / ∑ i, (D₀ *ᵥ x) i ^ 2 ≤ C

lemma isLambdaBound_iff {D₀ : Matrix r₀ c₀ ℝ} (h₀ : Function.Injective D₀.mulVec) {Λ : c₀ → ℝ} {C : ℝ} :
    IsLambdaBound D₀ Λ C ↔ ∀ x : c₀ → ℝ, x ⬝ᵥ diagonal Λ *ᵥ x ≤ C * ∑ i, (D₀ *ᵥ x) i ^ 2 := by
  constructor
  · intro h x
    by_cases hx : x = 0
    · subst hx; simp
    · exact (div_le_iff₀ (sum_sq_mulVec_pos h₀ hx)).1 (h x hx)
  · exact fun h x hx => (div_le_iff₀ (sum_sq_mulVec_pos h₀ hx)).2 (h x)

/-- **Corollary E.4** as a bound of the quadratic form. Here empty chains and `F = 0` lose nothing. -/
theorem corollary_E4_form {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ} {Λ : c₀ → ℝ}
    (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ)
    (h₀ : Function.Injective D₀.mulVec) (h₁ : Function.Injective D₁.mulVec) {F₀ F₁ C τ g : ℝ}
    (hF₀ : 1 / lamMin (D₀ᵀ * D₀) ≤ F₀) (hF₁ : 1 / lamMin (D₁ᵀ * D₁) ≤ F₁) (hC : IsLambdaBound D₀ Λ C)
    (hτ : 0 < τ) (hg : 0 ≤ g) (hg₀ : g * F₀ ≤ 1 - τ * (4 / 3 + C)) (hg₁ : g * ((1 + τ) * F₁) ≤ τ)
    (z : c₀ ⊕ c₁ → ℝ) : g * ∑ i, z i ^ 2 ≤ ∑ i, (lowerBlock D₀ N D₁ *ᵥ z) i ^ 2 := by
  rw [lowerBlock_sq, sum_sq_split, mul_add]
  set x := z ∘ Sum.inl
  set y := z ∘ Sum.inr
  have hτ' : 0 < 1 + τ := by linarith
  have u0 : 0 ≤ ∑ i, (D₀ *ᵥ x) i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have v0 : 0 ≤ ∑ i, (D₁ *ᵥ y) i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have e1 := mul_le_mul_of_nonneg_left (form_of_inv_lamMin_le h₀ hF₀ x) hg
  have e2 := mul_le_mul_of_nonneg_left (form_of_inv_lamMin_le h₁ hF₁ y) hg
  have e3 := cross_tau hτ (N *ᵥ x) (D₁ *ᵥ y)
  have e4 := coupling_sq hN x
  have e5 := (isLambdaBound_iff h₀).1 hC x
  have e6 := mul_le_mul_of_nonneg_right hg₀ u0
  have h7 : g * F₁ ≤ τ / (1 + τ) := by rw [le_div_iff₀ hτ']; linarith
  have e7 := mul_le_mul_of_nonneg_right h7 v0
  have e8 : τ * ∑ i, (N *ᵥ x) i ^ 2 ≤ τ * ((4 / 3 + C) * ∑ i, (D₀ *ᵥ x) i ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) hτ.le
  linarith

theorem corollary_E4_smin [Nonempty (c₀ ⊕ c₁)] {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ}
    {Λ : c₀ → ℝ} (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ)
    (h₀ : Function.Injective D₀.mulVec) (h₁ : Function.Injective D₁.mulVec) {F₀ F₁ C τ : ℝ}
    (hF₀ : 1 / lamMin (D₀ᵀ * D₀) ≤ F₀) (hF₁ : 1 / lamMin (D₁ᵀ * D₁) ≤ F₁) (hC : IsLambdaBound D₀ Λ C)
    (hτ : 0 < τ) :
    min ((1 - τ * (4 / 3 + C)) / F₀) (τ / ((1 + τ) * F₁)) ≤ smin (lowerBlock D₀ N D₁) ^ 2 := by
  rcases le_or_gt (min ((1 - τ * (4 / 3 + C)) / F₀) (τ / ((1 + τ) * F₁))) 0 with h | h
  · exact h.trans (sq_nonneg _)
  rw [smin_sq]
  have f0 : 0 ≤ F₀ := (one_div_nonneg.2 (lamMin_gram_nonneg D₀)).trans hF₀
  have f1 : 0 ≤ F₁ := (one_div_nonneg.2 (lamMin_gram_nonneg D₁)).trans hF₁
  obtain ⟨h1, h2⟩ := lt_min_iff.1 h
  have f0' : 0 < F₀ := lt_of_le_of_ne f0 fun h => by rw [← h, div_zero] at h1; exact lt_irrefl _ h1
  have f1' : 0 < F₁ := lt_of_le_of_ne f1 fun h => by rw [← h, mul_zero, div_zero] at h2; exact lt_irrefl _ h2
  exact le_lamMin_gram (corollary_E4_form hN h₀ h₁ hF₀ hF₁ hC hτ h.le
    ((le_div_iff₀ f0').1 (min_le_left _ _)) ((le_div_iff₀ (by positivity)).1 (min_le_right _ _)))

lemma dotProduct_diagonal (Λ x : c₀ → ℝ) : x ⬝ᵥ diagonal Λ *ᵥ x = ∑ c, Λ c * x c ^ 2 := by
  refine sum_congr rfl fun c _ => ?_
  rw [mulVec_diagonal]; ring

lemma isLambdaBound_zero (D₀ : Matrix r₀ c₀ ℝ) {Λ : c₀ → ℝ} (h : ∀ c, Λ c ≤ 0) : IsLambdaBound D₀ Λ 0 := by
  intro x _
  refine div_nonpos_of_nonpos_of_nonneg ?_ (sum_nonneg fun i _ => sq_nonneg _)
  rw [dotProduct_diagonal]
  exact sum_nonpos fun c _ => mul_nonpos_of_nonpos_of_nonneg (h c) (sq_nonneg _)

lemma isLambdaBound_of_inverse [DecidableEq r₀] {D₀ : Matrix r₀ c₀ ℝ} {E : Matrix c₀ r₀ ℝ} (hE : E * D₀ = 1)
    {R : c₀ → ℝ} (hR : ∀ c, ∑ k, E c k ^ 2 ≤ R c) (Λ : c₀ → ℝ) :
    IsLambdaBound D₀ Λ (∑ c, max (Λ c) 0 * R c) := by
  have h₀ : Function.Injective D₀.mulVec := fun x y hxy => by
    have := congrArg (E *ᵥ ·) hxy
    simpa only [mulVec_mulVec, hE, one_mulVec] using this
  refine (isLambdaBound_iff h₀).2 fun x => ?_
  have u0 : 0 ≤ ∑ i, (D₀ *ᵥ x) i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  rw [dotProduct_diagonal, sum_mul]
  refine sum_le_sum fun c _ => ?_
  calc Λ c * x c ^ 2 ≤ max (Λ c) 0 * x c ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
    _ ≤ max (Λ c) 0 * (R c * ∑ i, (D₀ *ᵥ x) i ^ 2) := mul_le_mul_of_nonneg_left
        ((form_of_left_inverse hE x c).trans (mul_le_mul_of_nonneg_right (hR c) u0)) (le_max_right _ _)
    _ = _ := by ring

/-- **Lemma E.8** as a bound of the quadratic form, with any `lam ≥ 0` in the place of `(3.7/8)²`. -/
theorem lemma_E8_form {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ} {Λ : c₀ → ℝ}
    (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ)
    (h₀ : Function.Injective D₀.mulVec) (h₁ : Function.Injective D₁.mulVec) {F₀ F₁ C lam : ℝ}
    (hF₀ : 1 / lamMin (D₀ᵀ * D₀) ≤ F₀) (hF₁ : 1 / lamMin (D₁ᵀ * D₁) ≤ F₁) (hC : IsLambdaBound D₀ Λ C)
    (hC₀ : 0 ≤ C ∨ Nonempty c₀) (hlam : 0 ≤ lam) (h : lam * (F₀ + 7 / 3 * F₁ + C * F₁) ≤ 1)
    (z : c₀ ⊕ c₁ → ℝ) : lam * ∑ i, z i ^ 2 ≤ ∑ i, (lowerBlock D₀ N D₁ *ᵥ z) i ^ 2 := by
  have f0 : 0 ≤ F₀ := (one_div_nonneg.2 (lamMin_gram_nonneg D₀)).trans hF₀
  have f1 : 0 ≤ F₁ := (one_div_nonneg.2 (lamMin_gram_nonneg D₁)).trans hF₁
  have hNx : ∀ x, ∑ i, (N *ᵥ x) i ^ 2 ≤ (4 / 3 + C) * ∑ i, (D₀ *ᵥ x) i ^ 2 := fun x => by
    have e4 := coupling_sq hN x
    have e5 := (isLambdaBound_iff h₀).1 hC x
    linarith
  have hK : 0 ≤ 4 / 3 + C := by
    rcases hC₀ with h | ⟨⟨c⟩⟩
    · linarith
    · have hx : (Pi.single c 1 : c₀ → ℝ) ≠ 0 := by simp
      have := (sum_nonneg fun i _ => sq_nonneg _).trans (hNx (Pi.single c 1))
      exact nonneg_of_mul_nonneg_left this (sum_sq_mulVec_pos h₀ hx)
  rw [lowerBlock_sq, sum_sq_split, mul_add]
  set x := z ∘ Sum.inl
  set y := z ∘ Sum.inr
  have u0 : 0 ≤ ∑ i, (D₀ *ᵥ x) i ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  have e1 := mul_le_mul_of_nonneg_left (form_of_inv_lamMin_le h₀ hF₀ x) hlam
  have e2 := mul_le_mul_of_nonneg_left (form_of_inv_lamMin_le h₁ hF₁ y) hlam
  have e3 := hNx x
  have a0 : 0 ≤ lam * F₀ := mul_nonneg hlam f0
  have b0 : 0 ≤ lam * F₁ := mul_nonneg hlam f1
  have hab : lam * F₀ + lam * F₁ + lam * F₁ * (4 / 3 + C) ≤ 1 := by linarith
  generalize 4 / 3 + C = K at hK e3 hab
  have hbK := mul_nonneg b0 hK
  rcases lt_or_ge (lam * F₁) 1 with hb | hb
  · have hb' : 0 < 1 - lam * F₁ := by linarith
    have e4 := cross_le hb (N *ᵥ x) (D₁ *ᵥ y)
    have e5 := mul_le_mul_of_nonneg_left e3 (div_nonneg b0 hb'.le)
    have e6 : lam * F₁ / (1 - lam * F₁) * K ≤ 1 - lam * F₀ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hb']
      nlinarith [mul_nonneg a0 b0]
    have e7 := mul_le_mul_of_nonneg_right e6 u0
    linarith
  · have hb1 : lam * F₁ = 1 := by linarith
    have ha0 : lam * F₀ = 0 := by linarith
    have hK0 : K = 0 := by rw [hb1, one_mul] at hbK hab; linarith
    rw [hK0, zero_mul] at e3
    have hz : ∀ i, (N *ᵥ x) i = 0 := fun i => pow_eq_zero_iff two_ne_zero |>.1
      ((sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1
        (le_antisymm e3 (sum_nonneg fun i _ => sq_nonneg _)) i (mem_univ i))
    simp only [hz, zero_add]
    rw [← mul_assoc, hb1, one_mul] at e2
    rw [← mul_assoc, ha0, zero_mul] at e1
    linarith

theorem lemma_E8_smin [Nonempty (c₀ ⊕ c₁)] {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ}
    {Λ : c₀ → ℝ} (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ)
    (h₀ : Function.Injective D₀.mulVec) (h₁ : Function.Injective D₁.mulVec) {F₀ F₁ C lam : ℝ}
    (hF₀ : 1 / lamMin (D₀ᵀ * D₀) ≤ F₀) (hF₁ : 1 / lamMin (D₁ᵀ * D₁) ≤ F₁) (hC : IsLambdaBound D₀ Λ C)
    (hC₀ : 0 ≤ C ∨ Nonempty c₀) (hlam : 0 ≤ lam) (h : lam * (F₀ + 7 / 3 * F₁ + C * F₁) ≤ 1) :
    lam ≤ smin (lowerBlock D₀ N D₁) ^ 2 := by
  rw [smin_sq]
  exact le_lamMin_gram (lemma_E8_form hN h₀ h₁ hF₀ hF₁ hC hC₀ hlam h)

end Block

end VolumeGap
