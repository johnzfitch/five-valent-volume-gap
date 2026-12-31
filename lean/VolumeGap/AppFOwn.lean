/-
"The Volume Gap at Five-Valent Vertices", Appendix F (`appE_jtwo.tex`): the block `B` of `T` on a colour class of
columns, and Theorem F.2 (ownership).

All diagonals are doubled: `δ = 2d`, and the neighbours of `δ` are `δ ± 2`.
-/
import VolumeGap.RemainingZigzag
import Mathlib.LinearAlgebra.Matrix.PosDef

namespace VolumeGap

open Matrix Finset

/-- `σ_min(M)² ≥ c`, written without division: `c ‖x‖² ≤ ‖M x‖²` for every `x`. A matrix without columns
satisfies it for every `c`. -/
def SminSqGe {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (c : ℝ) : Prop :=
  ∀ x : n → ℝ, c * (x ⬝ᵥ x) ≤ (M *ᵥ x) ⬝ᵥ (M *ᵥ x)

lemma dot_self_nonneg {n : Type*} [Fintype n] (x : n → ℝ) : 0 ≤ x ⬝ᵥ x :=
  sum_nonneg fun i _ => mul_self_nonneg (x i)

lemma SminSqGe.mono {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} {c d : ℝ} (h : SminSqGe M c)
    (hd : d ≤ c) : SminSqGe M d := fun x =>
  (mul_le_mul_of_nonneg_right hd (dot_self_nonneg x)).trans (h x)

lemma SminSqGe.injective {m n : Type*} [Fintype m] [Fintype n] {M : Matrix m n ℝ} {c : ℝ} (h : SminSqGe M c)
    (hc : 0 < c) : Function.Injective M.mulVec := by
  intro x y hxy
  have h1 := h (x - y)
  have h2 : M *ᵥ (x - y) = 0 := by rw [mulVec_sub]; exact sub_eq_zero.2 hxy
  rw [h2, dotProduct_zero] at h1
  have h3 : (x - y) ⬝ᵥ (x - y) = 0 := le_antisymm (by nlinarith) (dot_self_nonneg _)
  exact sub_eq_zero.1 (dotProduct_self_eq_zero.1 h3)

/-- The sites `(b, c)` with `d + s ≡ ε (mod 2)`, `d = b - c`. These are the two colour classes. -/
def colourSites (S a₂ a₃ a₄ a₅ : ℕ) (ε : ℤ) : Finset (ℤ × ℤ) :=
  {p ∈ gridSite S a₂ a₃ a₄ a₅ | (p.1 - p.2 + S) / 2 % 2 = ε}

/-- The block `B` of `T` whose columns are the sites of the colour class `ε` (`ε = 0` or `1`) and whose rows are
the sites of the other class. -/
noncomputable def bBlock (S a₂ a₃ a₄ a₅ : ℕ) (ε : ℤ) :
    Matrix (colourSites S a₂ a₃ a₄ a₅ (1 - ε)) (colourSites S a₂ a₃ a₄ a₅ ε) ℝ :=
  fun r p => tEntry S a₂ a₃ a₄ a₅ r p

/-- The part `x_δ` of a vector on the columns of `B` that lives on the column diagonal `δ`. -/
def diagPart {S a₂ a₃ a₄ a₅ : ℕ} {ε : ℤ} (x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ) (δ : ℤ) :
    gridDiag S a₂ a₃ a₄ a₅ δ → ℝ :=
  fun p => if h : (p : ℤ × ℤ) ∈ colourSites S a₂ a₃ a₄ a₅ ε then x ⟨p, h⟩ else 0

/-- The coefficient with which the row diagonal `ρ` enters the stage of its neighbour `δ`. `D` is the set of
column diagonals, `own ρ` the owner of `ρ` (`none` if `ρ` is dropped). An owner has the coefficient `1` if `ρ`
touches only one column diagonal (a wall) and `1 - θ_ρ` otherwise; the other neighbour has `-(θ_ρ⁻¹ - 1)`. -/
noncomputable def ownCoeff (D : Finset ℤ) (own : ℤ → Option ℤ) (θ : ℤ → ℝ) (ρ δ : ℤ) : ℝ :=
  if own ρ = none then 0
  else if own ρ = some δ then (if ρ - 2 ∈ D ∧ ρ + 2 ∈ D then 1 - θ ρ else 1)
  else -((θ ρ)⁻¹ - 1)

/-- `Stage_δ` of Theorem F.2: the sum over the two neighbours `ρ = δ - 2, δ + 2` of the column diagonal `δ`. -/
noncomputable def stage (S a₂ a₃ a₄ a₅ : ℕ) (D : Finset ℤ) (own : ℤ → Option ℤ) (θ : ℤ → ℝ) (δ : ℤ) :
    Matrix (gridDiag S a₂ a₃ a₄ a₅ δ) (gridDiag S a₂ a₃ a₄ a₅ δ) ℝ :=
  ownCoeff D own θ (δ - 2) δ •
      ((zBlock S a₂ a₃ a₄ a₅ δ (δ - 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ - 2)) +
    ownCoeff D own θ (δ + 2) δ •
      ((zBlock S a₂ a₃ a₄ a₅ δ (δ + 2))ᵀ * zBlock S a₂ a₃ a₄ a₅ δ (δ + 2))

/-- The hypothesis of Theorem F.2 on a row diagonal `ρ`: if it touches two column diagonals it is dropped, or
owned by one of them with `θ_ρ ∈ (0, 1)`; if it touches one it is owned by it. -/
def OwnRule (D : Finset ℤ) (own : ℤ → Option ℤ) (θ : ℤ → ℝ) (ρ : ℤ) : Prop :=
  (ρ - 2 ∈ D → ρ + 2 ∈ D → own ρ = none ∨
    ((own ρ = some (ρ - 2) ∨ own ρ = some (ρ + 2)) ∧ 0 < θ ρ ∧ θ ρ < 1)) ∧
  (ρ - 2 ∈ D → ρ + 2 ∉ D → own ρ = some (ρ - 2)) ∧
  (ρ - 2 ∉ D → ρ + 2 ∈ D → own ρ = some (ρ + 2))

variable {S a₂ a₃ a₄ a₅ : ℕ}

lemma weighted_sq (a b : ℝ) {θ : ℝ} (h0 : 0 < θ) :
    (1 - θ) * a ^ 2 + -(θ⁻¹ - 1) * b ^ 2 ≤ (a + b) ^ 2 := by
  have h : (a + b) ^ 2 - ((1 - θ) * a ^ 2 + -(θ⁻¹ - 1) * b ^ 2) = θ * (a + b / θ) ^ 2 := by
    field_simp; ring
  have : 0 ≤ θ * (a + b / θ) ^ 2 := by positivity
  linarith

/-- The inequality on one row. `a` is the contribution of `ρ - 2`, `b` that of `ρ + 2`. -/
lemma own_row {D : Finset ℤ} {own : ℤ → Option ℤ} {θ : ℤ → ℝ} {ρ : ℤ} (h : OwnRule D own θ ρ) {a b : ℝ}
    (ha : ρ - 2 ∉ D → a = 0) (hb : ρ + 2 ∉ D → b = 0) :
    ownCoeff D own θ ρ (ρ - 2) * a ^ 2 + ownCoeff D own θ ρ (ρ + 2) * b ^ 2 ≤ (a + b) ^ 2 := by
  obtain ⟨h1, h2, h3⟩ := h
  have ne : ρ - 2 ≠ ρ + 2 := by omega
  unfold ownCoeff
  by_cases hA : ρ - 2 ∈ D <;> by_cases hB : ρ + 2 ∈ D
  · rcases h1 hA hB with h | ⟨h | h, h4, h5⟩
    · simp only [h, ite_true]; nlinarith [sq_nonneg (a + b)]
    · simpa [h, hA, hB, ne] using weighted_sq a b h4
    · have := weighted_sq b a h4
      simp only [h, hA, hB, ne.symm, reduceCtorEq, Option.some.injEq, and_self, ite_true, ite_false]
      linarith
  · rw [h2 hA hB, hb hB]; simp [hB]
  · rw [h3 hA hB, ha hA]; simp [hA]
  · rw [ha hA, hb hB]; simp

lemma dot_gram {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℝ) (x : n → ℝ) :
    x ⬝ᵥ ((Mᵀ * M) *ᵥ x) = ∑ r, (M *ᵥ x) r ^ 2 := by
  rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
  exact sum_congr rfl fun i _ => by ring

lemma diag_empty {δ : ℤ} (h : ¬(-(S : ℤ) ≤ δ ∧ δ ≤ S)) : IsEmpty (gridDiag S a₂ a₃ a₄ a₅ δ) := by
  refine ⟨fun p => h ?_⟩
  obtain ⟨h1, h2⟩ := mem_filter.1 p.2
  have := mem_gridSite.1 h1
  omega

lemma mem_colour {ε : ℤ} {p : ℤ × ℤ} : p ∈ colourSites S a₂ a₃ a₄ a₅ ε ↔
    p ∈ gridSite S a₂ a₃ a₄ a₅ ∧ (p.1 - p.2 + S) / 2 % 2 = ε := mem_filter

/-- `‖B x‖²` by row diagonals, the first formula of Lemma F.1 for the block `B`. -/
lemma bBlock_norm_sq {ε : ℤ} (x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ) :
    (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) ⬝ᵥ (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) =
      ∑ ρ ∈ (Icc (-(S : ℤ)) S).filter (fun ρ => (ρ + S) / 2 % 2 = 1 - ε), ∑ r : gridDiag S a₂ a₃ a₄ a₅ ρ,
        ((zBlock S a₂ a₃ a₄ a₅ (ρ - 2) ρ *ᵥ diagPart x (ρ - 2)) r +
          (zBlock S a₂ a₃ a₄ a₅ (ρ + 2) ρ *ᵥ diagPart x (ρ + 2)) r) ^ 2 := by
  classical
  let X : ℤ × ℤ → ℝ := fun p => if h : p ∈ colourSites S a₂ a₃ a₄ a₅ ε then x ⟨p, h⟩ else 0
  have h := norm_sq_by_diagonals (S := S) (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅)
    (fun ρ => (ρ + S) / 2 % 2 = 1 - ε) X
  refine Eq.trans ?_ h
  change ∑ r, _ = ∑ p ∈ colourSites S a₂ a₃ a₄ a₅ (1 - ε), _
  rw [← sum_coe_sort (colourSites S a₂ a₃ a₄ a₅ (1 - ε))]
  refine sum_congr rfl fun r _ => ?_
  rw [← pow_two]
  congr 1
  have e : ∑ q ∈ gridSite S a₂ a₃ a₄ a₅, tEntry S a₂ a₃ a₄ a₅ r q * X q =
      ∑ q ∈ colourSites S a₂ a₃ a₄ a₅ ε, tEntry S a₂ a₃ a₄ a₅ r q * X q :=
    (sum_subset (filter_subset _ _) fun q _ h2 => by
      change q ∉ colourSites S a₂ a₃ a₄ a₅ ε at h2
      simp only [X, h2, dite_false, mul_zero]).symm
  rw [e, ← sum_coe_sort]
  exact sum_congr rfl fun q _ => by simp only [X, q.2, dite_true]; rfl

lemma sum_colour_eq {ε : ℤ} {D : Finset ℤ} (hD : ∀ p ∈ colourSites S a₂ a₃ a₄ a₅ ε, p.1 - p.2 ∈ D)
    (x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ) : x ⬝ᵥ x = ∑ δ ∈ D, diagPart x δ ⬝ᵥ diagPart x δ := by
  classical
  let X : ℤ × ℤ → ℝ := fun p => if h : p ∈ colourSites S a₂ a₃ a₄ a₅ ε then x ⟨p, h⟩ else 0
  have e1 : x ⬝ᵥ x = ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, X p * X p := by
    rw [← sum_subset (filter_subset (fun p : ℤ × ℤ => (p.1 - p.2 + S) / 2 % 2 = ε) _) (fun q _ h2 => ?_)]
    · change _ = ∑ p ∈ colourSites S a₂ a₃ a₄ a₅ ε, _
      rw [← sum_coe_sort]
      exact sum_congr rfl fun q _ => by simp only [X, q.2, dite_true]
    · change q ∉ colourSites S a₂ a₃ a₄ a₅ ε at h2
      simp only [X, h2, dite_false, mul_zero]
  have e2 : ∀ δ ∈ D, diagPart x δ ⬝ᵥ diagPart x δ =
      ∑ p ∈ gridSite S a₂ a₃ a₄ a₅, if p.1 - p.2 = δ then X p * X p else 0 := by
    intro δ _
    rw [← sum_filter]
    exact sum_coe_sort (gridDiag S a₂ a₃ a₄ a₅ δ) fun p => X p * X p
  rw [e1, sum_congr rfl e2, sum_comm]
  refine sum_congr rfl fun p hp => ?_
  rw [sum_ite_eq]
  split_ifs with h
  · rfl
  · have : p ∉ colourSites S a₂ a₃ a₄ a₅ ε := fun h' => h (hD p h')
    simp only [X, this, dite_false, mul_zero]

/-- **Theorem F.2 (ownership).** Any `j₁ = S/2`, any spins, a colour class `ε` of columns (`ε = 0` or `1`; other
values give an empty class), `D` a finite set of
diagonals that contains every column diagonal (the diagonals `|δ| ≤ S` of the class, or only the occupied ones).
Every row diagonal follows `OwnRule`. Then `‖B x‖² ≥ ∑_δ x_δᵀ Stage_δ x_δ`; and if every `Stage_δ ⪰ λ` with
`λ > 0`, then `B` is injective and `σ_min(B)² ≥ λ`. -/
theorem ownership {ε : ℤ} (D : Finset ℤ)
    (hD : ∀ p ∈ colourSites S a₂ a₃ a₄ a₅ ε, p.1 - p.2 ∈ D) (own : ℤ → Option ℤ) (θ : ℤ → ℝ)
    (hown : ∀ ρ : ℤ, -(S : ℤ) ≤ ρ → ρ ≤ S → (ρ + S) / 2 % 2 = 1 - ε → OwnRule D own θ ρ) :
    (∀ x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ,
      ∑ δ ∈ D, diagPart x δ ⬝ᵥ (stage S a₂ a₃ a₄ a₅ D own θ δ *ᵥ diagPart x δ) ≤
        (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) ⬝ᵥ (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x)) ∧
    ∀ lam : ℝ, 0 < lam →
      (∀ δ ∈ D, Matrix.PosSemidef (stage S a₂ a₃ a₄ a₅ D own θ δ - lam • 1)) →
      Function.Injective (bBlock S a₂ a₃ a₄ a₅ ε).mulVec ∧ SminSqGe (bBlock S a₂ a₃ a₄ a₅ ε) lam := by
  classical
  have main : ∀ x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ,
      ∑ δ ∈ D, diagPart x δ ⬝ᵥ (stage S a₂ a₃ a₄ a₅ D own θ δ *ᵥ diagPart x δ) ≤
        (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) ⬝ᵥ (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) := by
    intro x
    let f : ℤ → ℤ → ℝ := fun ρ δ => ownCoeff D own θ ρ δ *
      ∑ r, (zBlock S a₂ a₃ a₄ a₅ δ ρ *ᵥ diagPart x δ) r ^ 2
    let R := (Icc (-(S : ℤ)) S).filter (fun ρ => (ρ + S) / 2 % 2 = 1 - ε)
    have part0 : ∀ δ, (δ ∉ D ∨ (δ + S) / 2 % 2 ≠ ε) → diagPart x δ = 0 := by
      intro δ h
      funext p
      have hp := (mem_filter.1 p.2).2
      have : (p : ℤ × ℤ) ∉ colourSites S a₂ a₃ a₄ a₅ ε := fun h' => by
        rcases h with h | h
        · exact h (hp ▸ hD _ h')
        · exact h (hp ▸ (mem_colour.1 h').2)
      simp only [diagPart, this, dite_false, Pi.zero_apply]
    have f0 : ∀ ρ δ, (δ ∉ D ∨ (δ + S) / 2 % 2 ≠ ε) → f ρ δ = 0 := fun ρ δ h => by
      simp [f, part0 δ h]
    have fR : ∀ ρ δ, (δ = ρ - 2 ∨ δ = ρ + 2) → ρ ∉ R → f ρ δ = 0 := by
      intro ρ δ h h'
      by_cases hr : -(S : ℤ) ≤ ρ ∧ ρ ≤ S
      · have : (ρ + S) / 2 % 2 ≠ 1 - ε := fun h2 => h' (mem_filter.2 ⟨mem_Icc.2 hr, h2⟩)
        exact f0 _ _ (Or.inr (by omega))
      · have := diag_empty (a₂ := a₂) (a₃ := a₃) (a₄ := a₄) (a₅ := a₅) hr
        change _ * ∑ r, _ = (0 : ℝ)
        rw [Fintype.sum_empty, mul_zero]
    have shift : ∀ t : ℤ, (t = 2 ∨ t = -2) → ∑ δ ∈ D, f (δ + t) δ = ∑ ρ ∈ R, f ρ (ρ - t) := by
      intro t ht
      have e : ∑ δ ∈ D, f (δ + t) δ = ∑ ρ ∈ D.image (· + t), f ρ (ρ - t) := by
        rw [sum_image fun a _ b _ h => by simpa using h]
        exact sum_congr rfl fun δ _ => by rw [add_sub_cancel_right]
      rw [e]
      refine (sum_subset (subset_union_left (s₂ := R)) fun ρ _ h => ?_).trans
        (sum_subset (subset_union_right (s₁ := D.image (· + t))) fun ρ _ h => ?_).symm
      · exact f0 _ _ (Or.inl fun h' => h (mem_image.2 ⟨_, h', by ring⟩))
      · exact fR _ _ (by omega) h
    have e1 : ∑ δ ∈ D, diagPart x δ ⬝ᵥ (stage S a₂ a₃ a₄ a₅ D own θ δ *ᵥ diagPart x δ) =
        ∑ ρ ∈ R, (f ρ (ρ - 2) + f ρ (ρ + 2)) := by
      have e2 : ∀ δ ∈ D, diagPart x δ ⬝ᵥ (stage S a₂ a₃ a₄ a₅ D own θ δ *ᵥ diagPart x δ) =
          f (δ + -2) δ + f (δ + 2) δ := fun δ _ => by
        rw [stage, add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
          dot_gram, dot_gram]
        rfl
      rw [sum_congr rfl e2, sum_add_distrib, shift _ (Or.inr rfl), shift _ (Or.inl rfl), sum_add_distrib, add_comm]
      simp only [sub_neg_eq_add]
    rw [e1, bBlock_norm_sq]
    refine sum_le_sum fun ρ hρ => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hρ
    rw [mem_Icc] at h1
    simp only [f, mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun r _ => own_row (hown ρ h1.1 h1.2 h2) (fun h => ?_) (fun h => ?_)
    · rw [part0 _ (Or.inl h), mulVec_zero, Pi.zero_apply]
    · rw [part0 _ (Or.inl h), mulVec_zero, Pi.zero_apply]
  refine ⟨main, fun lam hl hst => ?_⟩
  have h : SminSqGe (bBlock S a₂ a₃ a₄ a₅ ε) lam := fun x => by
    refine le_trans ?_ (main x)
    rw [sum_colour_eq hD, mul_sum]
    refine sum_le_sum fun δ hδ => ?_
    have h1 := (hst δ hδ).dotProduct_mulVec_nonneg (diagPart x δ)
    rw [star_trivial, sub_mulVec, dotProduct_sub, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul] at h1
    linarith
  exact ⟨h.injective hl, h⟩

end VolumeGap
