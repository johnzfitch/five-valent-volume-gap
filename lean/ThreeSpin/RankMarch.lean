/-
Helper for Proposition 2.2: the marching equation (8). The kernel of a grid matrix on the sources is
given by its data in the first row `ℓ = m`: these are the vectors on the window `|g| < m`, `m + g` odd,
that are orthogonal to the eigenvectors of `Y` whose nodes are not nodes of `-X`.
-/
import ThreeSpin.RankIndex
import ThreeSpin.RankWindow

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- The support condition: `f` lives on the sources. -/
def IdxSrc (b c a : ℕ) (M : ℤ) (f : ℕ → ℕ → ℝ) : Prop :=
  ∀ i j, f i j ≠ 0 → (i, j) ∈ idxSites b c a M ∧ idxCol b c a M (i, j) = false

section March

variable {b c a : ℕ} {M : ℤ} {y : ℕ → ℝ} {f : ℕ → ℕ → ℝ} {χ : Fin (a + 1) → Fin (a + 1) → ℝ}

lemma IdxSrc.eq_zero (hf : IdxSrc b c a M f) {i j : ℕ} (h : idxN b c ≤ i ∨ a + 1 ≤ j) : f i j = 0 := by
  by_contra h0
  have := (mem_idxSites.1 (hf i j h0).1).1
  omega

/-- Every neighbour of a source is a target: on the whole rectangle the image of a vector on the
sources vanishes outside the targets. -/
lemma idxOp_eq_zero_of_not_target (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (hf : IdxSrc b c a M f) {i j : ℕ} (hi : i < idxN b c) (hj : j < a + 1)
    (h : ¬((i, j) ∈ idxSites b c a M ∧ idxCol b c a M (i, j) = true)) :
    idxOp (idxN b c) (idxM b c) y f i j = 0 := by
  have hz : ∀ i' j', (i' = i + 1 ∧ j' = j ∨ i = i' + 1 ∧ j' = j ∨ i' = i ∧ j' = j + 1 ∨
      i' = i ∧ j = j' + 1) → f i' j' = 0 := by
    intro i' j' hadj
    by_contra h0
    obtain ⟨h1, h2⟩ := hf i' j' h0
    rw [mem_idxSites] at h1
    apply h
    rw [mem_idxSites]
    simp only [idxCol, decide_eq_true_eq, decide_eq_false_iff_not] at h2 ⊢
    unfold idxL idxG at *
    have := abs_cases ((b : ℤ) - c)
    refine ⟨⟨⟨hi, hj⟩, ?_, ?_⟩, ?_⟩ <;> omega
  unfold idxOp chainOp
  beta_reduce
  rw [hz (i + 1) j (by omega), hz i (j + 1) (by omega)]
  have e1 : (if i = 0 then 0 else starkLink (idxN b c) (idxM b c) i * f (i - 1) j) = 0 := by
    split_ifs with h
    · rfl
    · rw [hz (i - 1) j (by omega), mul_zero]
  have e2 : (if j = 0 then 0 else y j * f i (j - 1)) = 0 := by
    split_ifs with h
    · rfl
    · rw [hz i (j - 1) (by omega), mul_zero]
  rw [e1, e2]; ring

/-- The transform in the second variable. -/
noncomputable def hat (χ : Fin (a + 1) → Fin (a + 1) → ℝ) (f : ℕ → ℕ → ℝ) (l : Fin (a + 1)) (i : ℕ) : ℝ :=
  ∑ j : Fin (a + 1), χ l j * f i j

/-- The transform diagonalizes `Y`. -/
lemma hat_idxOp {N : ℕ} {m : ℝ} (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (hf : ∀ i j, a + 1 ≤ j → f i j = 0) (l : Fin (a + 1)) (i : ℕ) :
    hat χ (idxOp N m y f) l i =
      chainOp (starkLink N m) (hat χ f l) i + starkNode (a + 1) l * hat χ f l i := by
  unfold hat idxOp
  simp_rw [mul_add]
  rw [sum_add_distrib]
  congr 1
  · have := chainOp_sum univ (starkLink N m) (fun (j : Fin (a + 1)) i => f i j) (χ l) i
    simp_rw [mul_comm (χ l _)]
    exact this.symm
  · have e : ∀ j : Fin (a + 1), chainOp y (f i) j = (jacobi (a + 1) y *ᵥ fun j : Fin (a + 1) => f i j) j :=
      fun j => (jacobi_mulVec_apply y (fun k hk => hf i k hk) j).symm
    simp_rw [e]
    have := dotProduct_mulVec_symm (jacobi_isHermitian (a + 1) y) (χ l) fun j : Fin (a + 1) => f i j
    rw [h1, smul_dotProduct] at this
    exact this

/-- A solution on the whole rectangle: each transform is an eigenvector of `X` at minus the node. -/
lemma hat_march (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (hf : ∀ i j, idxN b c ≤ i ∨ a + 1 ≤ j → f i j = 0)
    (h0 : ∀ i j, i < idxN b c → j < a + 1 → idxOp (idxN b c) (idxM b c) y f i j = 0)
    (l : Fin (a + 1)) (h : hat χ f l 0 = 0 ∨ nodeProd (idxN b c) (-starkNode (a + 1) l) ≠ 0) (i : ℕ) :
    hat χ f l i = 0 := by
  have hX : ∀ k, idxN b c ≤ k → hat χ f l k = 0 := fun k hk =>
    sum_eq_zero fun j _ => by rw [hf k j (Or.inl hk), mul_zero]
  have hev : jacobi (idxN b c) (starkLink (idxN b c) (idxM b c)) *ᵥ (fun i : Fin (idxN b c) => hat χ f l i) =
      (-starkNode (a + 1) l) • fun i : Fin (idxN b c) => hat χ f l i := by
    funext i
    have e1 : hat χ (idxOp (idxN b c) (idxM b c) y f) l i = 0 :=
      sum_eq_zero fun j _ => by rw [h0 i j i.2 j.2, mul_zero]
    rw [hat_idxOp h1 (fun i j hj => hf i j (Or.inr hj))] at e1
    rw [jacobi_mulVec_apply _ hX]
    change chainOp _ _ _ = _ * _
    linarith
  have hN : 1 ≤ idxN b c := Nat.succ_pos _
  have hv : (fun i : Fin (idxN b c) => hat χ f l i) = 0 := by
    by_contra hne
    rcases h with h | h
    · exact jacobi_eigenvector_zero_ne hN (starkLink_ne_zero (idxM_nonneg b c)) hev hne h
    · obtain ⟨k, hk, hk'⟩ := (stark_hasEigenvalue_iff (idxN b c) (idxM_nonneg b c)).1
        (hasEigenvalue_iff_mulVec.2 ⟨_, hne, hev⟩)
      exact h (prod_eq_zero (mem_range.2 hk) (by rw [hk', sub_self]))
  by_cases hi : i < idxN b c
  · exact congrFun hv ⟨i, hi⟩
  · exact hX i (not_lt.1 hi)

/-- The data in the first row: the window and the orthogonality conditions. -/
def RowData (b c a : ℕ) (M : ℤ) (χ : Fin (a + 1) → Fin (a + 1) → ℝ) (φ : Fin (a + 1) → ℝ) : Prop :=
  (∀ j : Fin (a + 1), ¬((0, (j : ℕ)) ∈ idxSites b c a M ∧ idxCol b c a M (0, (j : ℕ)) = false) → φ j = 0) ∧
    ∀ l : Fin (a + 1), nodeProd (idxN b c) (-starkNode (a + 1) l) ≠ 0 → χ l ⬝ᵥ φ = 0

/-- **The march**: admissible data in the first row extend to a solution on the sources. -/
theorem march_solution (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) {φ : Fin (a + 1) → ℝ}
    (hφ : RowData b c a M χ φ) :
    ∃ f : ℕ → ℕ → ℝ, IdxSrc b c a M f ∧ (∀ j : Fin (a + 1), f 0 j = φ j) ∧
      ∀ i j, i < idxN b c → j < a + 1 → idxOp (idxN b c) (idxM b c) y f i j = 0 := by
  set N := idxN b c with hN
  set m := idxM b c with hm
  have hm0 : 0 ≤ m := idxM_nonneg b c
  set Y : Fin (a + 1) → ℕ → ℝ := fun l j => if h : j < a + 1 then χ l ⟨j, h⟩ else 0 with hY
  have hY0 : ∀ l k, a + 1 ≤ k → Y l k = 0 := fun l k hk => dite_eq_right (by omega)
  have hYχ : ∀ l (j : Fin (a + 1)), Y l j = χ l j := fun l j => dite_eq_left j.2
  have hYop : ∀ l j, j < a + 1 → chainOp y (Y l) j = starkNode (a + 1) l * Y l j := by
    intro l j hj
    have := jacobi_mulVec_apply y (hY0 l) ⟨j, hj⟩
    change _ = chainOp y (Y l) j at this
    rw [← this, hYχ l ⟨j, hj⟩]
    simp_rw [hYχ]
    exact congrFun (h1 l) ⟨j, hj⟩
  set f : ℕ → ℕ → ℝ := fun i j =>
    ∑ l : Fin (a + 1), bottomPoly N m i (-starkNode (a + 1) l) * ((χ l ⬝ᵥ φ) * Y l j) with hf
  have f0 : ∀ i j, N ≤ i ∨ a + 1 ≤ j → f i j = 0 := by
    rintro i j (h | h)
    · exact sum_eq_zero fun l _ => by rw [bottomPoly, ite_eq_right (by omega), zero_mul]
    · exact sum_eq_zero fun l _ => by rw [hY0 l j h]; ring
  have f1 : ∀ j : Fin (a + 1), f 0 j = φ j := fun j => by
    have e : ∀ x, bottomPoly N m 0 x = 1 := fun x => by
      rw [bottomPoly, ite_eq_left (show 0 < N from Nat.succ_pos _)]; simp
    simp only [hf, e, one_mul, hYχ]
    exact (expand_of_complete h3 φ j).symm
  have f2 : ∀ i j, i < N → j < a + 1 → idxOp N m y f i j = 0 := by
    intro i j hi hj
    have e1 := chainOp_sum univ (starkLink N m)
      (fun (l : Fin (a + 1)) i => bottomPoly N m i (-starkNode (a + 1) l))
      (fun l => (χ l ⬝ᵥ φ) * Y l j) i
    have e2 : chainOp y (f i) j = ∑ l : Fin (a + 1), chainOp y (Y l) j *
        (bottomPoly N m i (-starkNode (a + 1) l) * (χ l ⬝ᵥ φ)) := by
      rw [← chainOp_sum]
      congr 1
      funext j
      exact sum_congr rfl fun l _ => by ring
    unfold idxOp
    rw [e2]
    change chainOp _ (fun i => ∑ l : Fin (a + 1), bottomPoly N m i (-starkNode (a + 1) l) *
      ((χ l ⬝ᵥ φ) * Y l j)) i + _ = 0
    rw [e1, ← sum_add_distrib]
    refine sum_eq_zero fun l _ => ?_
    rw [chainOp_bottomPoly hm0 hi, hYop l j hj]
    by_cases hl : nodeProd N (-starkNode (a + 1) l) = 0
    · rw [hl, zero_div, ite_self]; ring
    · rw [hφ.2 l hl]; ring
  refine ⟨f, ?_, f1, f2⟩
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro j hne
  have hiN : i < N := by by_contra h; exact hne (f0 i j (Or.inl (by omega)))
  have hja : j < a + 1 := by by_contra h; exact hne (f0 i j (Or.inr (by omega)))
  by_contra hcon
  rcases i with _ | i
  · exact hne ((f1 ⟨j, hja⟩).trans (hφ.1 ⟨j, hja⟩ hcon))
  have hz : ∀ i' j', (i' = i ∧ j' = j + 1 ∨ i' = i ∧ j = j' + 1 ∨ i = i' + 1 ∧ j' = j) → f i' j' = 0 := by
    intro i' j' hadj
    by_contra h0
    obtain ⟨g1, g2⟩ := ih i' (by omega) j' h0
    rw [mem_idxSites] at g1
    apply hcon
    rw [mem_idxSites]
    simp only [idxCol, decide_eq_false_iff_not] at g2 ⊢
    unfold idxL idxG at *
    have := abs_cases ((b : ℤ) - c)
    refine ⟨⟨⟨hiN, hja⟩, ?_, ?_⟩, ?_⟩ <;> omega
  have e := f2 i j (by omega) hja
  unfold idxOp chainOp at e
  beta_reduce at e
  have e1 : (if i = 0 then 0 else starkLink N m i * f (i - 1) j) = 0 := by
    split_ifs with h
    · rfl
    · rw [hz (i - 1) j (by omega), mul_zero]
  have e2 : (if j = 0 then 0 else y j * f i (j - 1)) = 0 := by
    split_ifs with h
    · rfl
    · rw [hz i (j - 1) (by omega), mul_zero]
  rw [e1, e2, hz i (j + 1) (by omega)] at e
  simp only [mul_zero, zero_add, add_zero, mul_eq_zero] at e
  exact hne (e.resolve_left (starkLink_ne_zero hm0 _ (by omega) hiN))

/-- The restriction of a solution to the first row satisfies `RowData`. -/
lemma rowData_of_solution (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (hf : IdxSrc b c a M f)
    (h0 : ∀ i j, i < idxN b c → j < a + 1 → idxOp (idxN b c) (idxM b c) y f i j = 0) :
    RowData b c a M χ fun j => f 0 j :=
  ⟨fun j hj => by by_contra h; exact hj (hf 0 j h),
    fun l hl => hat_march h1 (fun _ _ h => hf.eq_zero h) h0 l (Or.inr hl) 0⟩

/-- A solution is determined by its first row. -/
lemma solution_unique (h1 : ∀ k, jacobi (a + 1) y *ᵥ χ k = starkNode (a + 1) k • χ k)
    (h3 : ∀ i j, ∑ k, χ k i * χ k j = if i = j then 1 else 0) (hf : IdxSrc b c a M f)
    (h0 : ∀ i j, i < idxN b c → j < a + 1 → idxOp (idxN b c) (idxM b c) y f i j = 0)
    (hr : ∀ j : Fin (a + 1), f 0 j = 0) (i j : ℕ) : f i j = 0 := by
  by_cases hj : j < a + 1
  · have e := expand_of_complete h3 (fun j : Fin (a + 1) => f i j) ⟨j, hj⟩
    have h : ∀ l, (χ l ⬝ᵥ fun j : Fin (a + 1) => f i j) = 0 := fun l =>
      hat_march h1 (fun _ _ h => hf.eq_zero h) h0 l
        (Or.inl (sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hr j))) i
    simp only [h, zero_mul, sum_const_zero] at e
    exact e
  · exact hf.eq_zero (Or.inr (not_lt.1 hj))

end March

end ThreeSpin
