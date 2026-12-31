/-
Helper for Sections 2 and 3 of "The Three-Spin Limit of the Five-Valent Volume Operator": the operator
`X ⊗ 1 + 1 ⊗ Y` on the rectangle in the product eigenbasis.

* `rect_lower`: for mixed parities all its eigenvalues are odd, so it does not decrease the norm;
* `rect_flat`: for `B = C`, `n = 2B + 1 ≥ 4` and a vector `f ≠ 0` that vanishes in the row `ℓ = 0`, the
  image `r` satisfies `L₀ = ‖r‖² - t ‖f‖² > 0` and `‖r_{0,*}‖² ≤ 1.7 L₀`;
* `GridModel.sum_eq`: sums over the sites as sums over the rectangle.
-/
import ThreeSpin.RankMarch
import ThreeSpin.FlatColumn

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

section Rect

variable {N a : ℕ} {m : ℝ} {y : ℕ → ℝ} {ψ : Fin N → Fin N → ℝ} {χ : Fin (a + 1) → Fin (a + 1) → ℝ}

/-- The coefficients in the product eigenbasis. -/
noncomputable def coef (ψ : Fin N → Fin N → ℝ) (χ : Fin (a + 1) → Fin (a + 1) → ℝ) (f : ℕ → ℕ → ℝ)
    (l : Fin (a + 1)) (k : Fin N) : ℝ := ψ k ⬝ᵥ fun i : Fin N => hat χ f l i

lemma sum_row_sq (h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) (f : ℕ → ℕ → ℝ) (i : ℕ) :
    ∑ j ∈ range (a + 1), f i j ^ 2 = ∑ l, hat χ f l i ^ 2 := by
  rw [← Fin.sum_univ_eq_sum_range (fun j => f i j ^ 2)]
  exact parseval h3 fun j : Fin (a + 1) => f i j

lemma sum_rect_sq (hψ : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0)
    (h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) (f : ℕ → ℕ → ℝ) :
    ∑ i ∈ range N, ∑ j ∈ range (a + 1), f i j ^ 2 = ∑ l, ∑ k, coef ψ χ f l k ^ 2 := by
  simp_rw [sum_row_sq h3]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun i => hat χ f l i ^ 2)]
  exact parseval hψ fun i : Fin N => hat χ f l i

/-- The product eigenbasis diagonalizes the operator. -/
lemma coef_idxOp (hψ : ∀ k, stark N m *ᵥ ψ k = starkNode N k • ψ k)
    (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i j, N ≤ i ∨ a + 1 ≤ j → f i j = 0) (l : Fin (a + 1)) (k : Fin N) :
    coef ψ χ (idxOp N m y f) l k = (starkNode N k + starkNode (a + 1) l) * coef ψ χ f l k := by
  have hX : ∀ i, N ≤ i → hat χ f l i = 0 := fun i hi =>
    sum_eq_zero fun j _ => by rw [hf i j (Or.inl hi), mul_zero]
  have e : (fun i : Fin N => hat χ (idxOp N m y f) l i) =
      stark N m *ᵥ (fun i : Fin N => hat χ f l i) + starkNode (a + 1) l • fun i : Fin N => hat χ f l i := by
    funext i
    rw [hat_idxOp h1 fun i j hj => hf i j (Or.inr hj), Pi.add_apply, stark_mulVec hX]
    rfl
  have hH : (stark N m).IsHermitian := jacobi_isHermitian _ _
  unfold coef
  rw [e, dotProduct_add, dotProduct_mulVec_symm hH, hψ, smul_dotProduct,
    dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

/-- **Mixed parities**: the spectrum on the rectangle is odd. -/
theorem rect_lower (hm : 0 ≤ m) (hy : NodeChain a y) (hpar : (N + a) % 2 = 0) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i j, N ≤ i ∨ a + 1 ≤ j → f i j = 0) :
    ∑ i ∈ range N, ∑ j ∈ range (a + 1), f i j ^ 2 ≤
      ∑ i ∈ range N, ∑ j ∈ range (a + 1), idxOp N m y f i j ^ 2 := by
  obtain ⟨-, χ, h1, -, h3⟩ := hy
  obtain ⟨ψ, g1, -, g3⟩ := stark_exists_orthonormal N hm
  rw [sum_rect_sq g3 h3, sum_rect_sq g3 h3]
  refine sum_le_sum fun l _ => sum_le_sum fun k _ => ?_
  rw [coef_idxOp g1 h1 hf, mul_pow]
  have hk := k.2
  have e : starkNode N k + starkNode (a + 1) l = ((2 * k + 2 * l + 1 - N - a : ℤ) : ℝ) := by
    unfold starkNode; push_cast; ring
  have h : (1 : ℝ) ≤ ((2 * k + 2 * l + 1 - N - a : ℤ) : ℝ) ^ 2 := by
    have h0 : (2 * k + 2 * l + 1 - N - a : ℤ) ≠ 0 := by omega
    have := sq_pos_of_ne_zero h0
    exact_mod_cast (show (1 : ℤ) ≤ (2 * k + 2 * l + 1 - N - a) ^ 2 by omega)
  rw [e]
  exact le_mul_of_one_le_left (sq_nonneg _) h

/-- **Two equal spins**: the bounds of Lemma 3.1, summed over the columns. -/
theorem rect_flat (hN : 4 ≤ N) (hy : NodeChain a y) {f : ℕ → ℕ → ℝ}
    (hf : ∀ i j, N ≤ i ∨ a + 1 ≤ j → f i j = 0) (h0 : ∀ j, f 0 j = 0) (hne : ∃ i j, f i j ≠ 0) :
    0 < ∑ i ∈ range N, ∑ j ∈ range (a + 1), idxOp N 0 y f i j ^ 2 -
        51 / 100 * ∑ i ∈ range N, ∑ j ∈ range (a + 1), f i j ^ 2 ∧
      ∑ j ∈ range (a + 1), idxOp N 0 y f 0 j ^ 2 ≤
        17 / 10 * (∑ i ∈ range N, ∑ j ∈ range (a + 1), idxOp N 0 y f i j ^ 2 -
          51 / 100 * ∑ i ∈ range N, ∑ j ∈ range (a + 1), f i j ^ 2) := by
  obtain ⟨-, χ, h1, -, h3⟩ := hy
  obtain ⟨ψ, g1, g2, ⟨c, hc, hc0⟩, -⟩ := stark_eigenbasis (N := N) (by omega) (le_refl (0 : ℝ))
  have g3 : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0 := fun i j => by
    have e : (Matrix.of ψ) * (Matrix.of ψ)ᵀ = 1 := by
      ext k l; rw [Matrix.mul_apply, Matrix.one_apply]; exact g2 k l
    have e' := mul_eq_one_comm.1 e
    have := congrFun (congrFun e' i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at this
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- the first entries are `± 1/√N`
  have hc1 : ∀ k : Fin N, ψ k ⟨0, by omega⟩ ^ 2 = c := fun k => by
    rw [hc0 k]
    have hk := k.2
    have : starkDt N 0 k = starkDq N k := by
      unfold starkDt starkDq
      rw [← Real.Gamma_nat_eq_factorial, ← Real.Gamma_nat_eq_factorial]
      have : ((N - 1 - k : ℕ) : ℝ) = N - 1 - k := by
        rw [Nat.sub_sub, Nat.cast_sub (by omega)]; push_cast; ring
      rw [this]; congr 2 <;> ring
    rw [this, div_self (starkDq_pos N k).ne', mul_one]
  have hcN : N * c = 1 := by
    have := g3 ⟨0, by omega⟩ ⟨0, by omega⟩
    rw [ite_eq_left rfl] at this
    simp_rw [← sq, hc1] at this
    simpa using this
  -- one column
  have hcol : ∀ l : Fin (a + 1), (∃ k, coef ψ χ f l k ≠ 0) →
      0 < ∑ k, coef ψ χ (idxOp N 0 y f) l k ^ 2 - 51 / 100 * ∑ k, coef ψ χ f l k ^ 2 ∧
        hat χ (idxOp N 0 y f) l 0 ^ 2 ≤
          17 / 10 * (∑ k, coef ψ χ (idxOp N 0 y f) l k ^ 2 - 51 / 100 * ∑ k, coef ψ χ f l k ^ 2) := by
    rintro l ⟨k₁, hk₁⟩
    set A : ℕ → ℝ := fun k => if h : k < N then ψ ⟨k, h⟩ ⟨0, by omega⟩ * coef ψ χ f l ⟨k, h⟩ else 0 with hA
    have hAk : ∀ k : Fin N, A k = ψ k ⟨0, by omega⟩ * coef ψ χ f l k := fun k => dite_eq_left k.2
    set q₀ : ℤ := 2 * l + 1 - N - a with hq₀
    have hq : ∀ k : Fin N, ((q₀ + 2 * (k : ℕ) : ℤ) : ℝ) = starkNode N k + starkNode (a + 1) l := fun k => by
      rw [hq₀]; unfold starkNode; push_cast; ring
    have hfirst : ∀ g : ℕ → ℕ → ℝ, hat χ g l 0 = ∑ k, ψ k ⟨0, by omega⟩ * coef ψ χ g l k := fun g => by
      refine (expand_of_complete g3 (fun i : Fin N => hat χ g l i) ⟨0, by omega⟩).trans ?_
      exact sum_congr rfl fun k _ => mul_comm _ _
    have hs0 : ∑ k ∈ range N, A k = 0 := by
      rw [← Fin.sum_univ_eq_sum_range A]
      simp_rw [hAk]
      rw [← hfirst]
      exact sum_eq_zero fun j _ => by rw [h0, mul_zero]
    have hψ0 : ψ k₁ ⟨0, by omega⟩ ≠ 0 := fun h => by
      have := hc1 k₁
      rw [h] at this
      norm_num at this
      exact hc.ne this
    obtain ⟨k1, k2⟩ := column_general hN q₀ hs0
      ⟨k₁, mem_range.2 k₁.2, by rw [hAk]; exact mul_ne_zero hψ0 hk₁⟩
    have e1 : ∑ k ∈ range N, (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) * A k ^ 2 =
        c * (∑ k, coef ψ χ (idxOp N 0 y f) l k ^ 2 - 51 / 100 * ∑ k, coef ψ χ f l k ^ 2) := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => (((q₀ + 2 * k : ℤ) : ℝ) ^ 2 - 51 / 100) * A k ^ 2),
        mul_sum, ← sum_sub_distrib, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [hAk, hq, coef_idxOp g1 h1 hf, mul_pow, hc1]; ring
    have e2 : ∑ k ∈ range N, ((q₀ + 2 * k : ℤ) : ℝ) * A k = hat χ (idxOp N 0 y f) l 0 := by
      rw [← Fin.sum_univ_eq_sum_range (fun k => ((q₀ + 2 * k : ℤ) : ℝ) * A k), hfirst]
      refine sum_congr rfl fun k _ => ?_
      rw [hAk, hq, coef_idxOp g1 h1 hf]; ring
    rw [e1] at k1 k2
    rw [e2] at k2
    refine ⟨pos_of_mul_pos_right k1 hc.le, k2.trans (le_of_eq ?_)⟩
    linear_combination (17 / 10 * (∑ k, coef ψ χ (idxOp N 0 y f) l k ^ 2 -
      51 / 100 * ∑ k, coef ψ χ f l k ^ 2)) * hcN
  have hcol0 : ∀ l : Fin (a + 1), (¬∃ k, coef ψ χ f l k ≠ 0) →
      ∑ k, coef ψ χ (idxOp N 0 y f) l k ^ 2 - 51 / 100 * ∑ k, coef ψ χ f l k ^ 2 = 0 ∧
        hat χ (idxOp N 0 y f) l 0 = 0 := by
    intro l hl
    push Not at hl
    have hl' : ∀ k, coef ψ χ (idxOp N 0 y f) l k = 0 := fun k => by
      rw [coef_idxOp g1 h1 hf, hl, mul_zero]
    refine ⟨by simp [hl, hl'], ?_⟩
    refine (expand_of_complete g3 (fun i : Fin N => hat χ (idxOp N 0 y f) l i) ⟨0, by omega⟩).trans ?_
    exact sum_eq_zero fun k _ => mul_eq_zero_of_left (hl' k) _
  -- a column that does not vanish
  have hex : ∃ l, ∃ k, coef ψ χ f l k ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨i, j, hij⟩ := hne
    have hz := sum_rect_sq g3 h3 f
    simp only [hcon] at hz
    rw [sum_eq_zero (s := (univ : Finset (Fin (a + 1)))) fun l _ => by simp] at hz
    have hi : i < N := by by_contra h; exact hij (hf i j (Or.inl (by omega)))
    have hj : j < a + 1 := by by_contra h; exact hij (hf i j (Or.inr (by omega)))
    have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _).1 hz i
      (mem_range.2 hi)
    have h3 := (sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h2 j (mem_range.2 hj)
    exact hij (pow_eq_zero_iff two_ne_zero |>.1 h3)
  rw [sum_rect_sq g3 h3, sum_rect_sq g3 h3, sum_row_sq h3, mul_sum, ← sum_sub_distrib, mul_sum]
  constructor
  · obtain ⟨l, hl⟩ := hex
    refine sum_pos' (fun l _ => ?_) ⟨l, mem_univ l, (hcol l hl).1⟩
    by_cases h : ∃ k, coef ψ χ f l k ≠ 0
    · exact (hcol l h).1.le
    · exact (hcol0 l h).1.ge
  · refine sum_le_sum fun l _ => ?_
    by_cases h : ∃ k, coef ψ χ f l k ≠ 0
    · exact (hcol l h).2
    · obtain ⟨e1, e2⟩ := hcol0 l h
      rw [e1, e2]; norm_num

end Rect

/-- Sums over the sites as sums over the rectangle. -/
lemma GridModel.sum_eq {b c a : ℕ} {M : ℤ} {y : ℕ → ℝ} {A : Finset (ℤ × ℤ)} {T : Matrix A A ℝ}
    {pt : ℕ → ℕ → ℤ × ℤ} {D : ℤ × ℤ → ℝ} (G : GridModel b c a M y A T pt D) {F : A → ℝ}
    {h : ℕ → ℕ → ℝ} (h0 : ∀ i j, i < idxN b c → j < a + 1 → (i, j) ∉ idxSites b c a M → h i j = 0)
    (hF : ∀ i j (hp : pt i j ∈ A), F ⟨pt i j, hp⟩ = h i j) :
    ∑ p, F p = ∑ i ∈ range (idxN b c), ∑ j ∈ range (a + 1), h i j := by
  rw [← sum_product', ← sum_subset (filter_subset _ _ : idxSites b c a M ⊆ _) fun q hq hq' =>
    h0 q.1 q.2 (mem_range.1 (mem_product.1 hq).1) (mem_range.1 (mem_product.1 hq).2) hq']
  symm
  refine sum_bij (fun q hq => ⟨pt q.1 q.2, (G.mem _ _).2 hq⟩) (fun _ _ => mem_univ _)
    (fun q _ q' _ e => ?_) (fun p _ => ?_) fun q hq => (hF _ _ _).symm
  · obtain ⟨h1, h2⟩ := G.inj _ _ _ _ (congrArg Subtype.val e)
    exact Prod.ext h1 h2
  · obtain ⟨p, hp⟩ := p
    obtain ⟨i, j, rfl⟩ := G.surj p hp
    exact ⟨(i, j), (G.mem i j).1 hp, rfl⟩

end ThreeSpin
