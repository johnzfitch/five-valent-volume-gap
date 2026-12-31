/-
Helper for `StarkSpectrum`: eigenvectors of a zero-diagonal Jacobi matrix with nonzero links.

* `jacobi_eigenvector_entry`: relative to the site `0` the entries of an eigenvector are the monic
  polynomials `monoPoly` at the eigenvalue, divided by the product of the links crossed.
* `jacobi_reverse`: reading a chain from its other end.
* `jacobi_exists_eigenvector`: a zero of the node polynomial gives an eigenvector.
* `jacobi_exists_orthonormal`: `N` distinct eigenvalues give an orthonormal eigenbasis.
* `jacobi_end_product`: the product of the two end entries of a unit eigenvector.
-/
import VolumeGap.StarkSpectrumPoly

namespace VolumeGap

open Matrix Finset Module.End Polynomial

/-- The product of the links `c 1, …, c i`. -/
noncomputable def linkProd (c : ℕ → ℝ) (i : ℕ) : ℝ := ∏ j ∈ range i, c (j + 1)

lemma linkProd_succ (c : ℕ → ℝ) (i : ℕ) : linkProd c (i + 1) = linkProd c i * c (i + 1) :=
  prod_range_succ _ _

@[simp] lemma linkProd_zero (c : ℕ → ℝ) : linkProd c 0 = 1 := prod_range_zero _

lemma linkProd_ne_zero {N : ℕ} {c : ℕ → ℝ} (hc : ∀ j, 1 ≤ j → j < N → c j ≠ 0) {i : ℕ}
    (hi : i < N) : linkProd c i ≠ 0 :=
  prod_ne_zero_iff.2 fun j hj => hc _ (by omega) (by have := mem_range.1 hj; omega)

/-- The entries of an eigenvector relative to the site `0`, without division. -/
theorem jacobi_eigenvector_entry {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ} {x : Fin N → ℝ} {μ : ℝ}
    (hx : jacobi N c *ᵥ x = μ • x) (i : Fin N) :
    x i * linkProd c i = x ⟨0, hN⟩ * (monoPoly (fun j => c j ^ 2) i).eval μ := by
  obtain ⟨X, hX, rfl⟩ := exists_extension x
  have hrow : ∀ i, i < N →
      (if i = 0 then 0 else c i * X (i - 1)) + c (i + 1) * X (i + 1) = μ * X i := fun i hi => by
    have := congrFun hx ⟨i, hi⟩
    rwa [jacobi_mulVec_apply c hX] at this
  obtain ⟨i, hi⟩ := i
  change X i * linkProd c i = X 0 * _
  induction i using Nat.twoStepInduction with
  | zero => simp
  | one =>
    have := hrow 0 hN
    simp [linkProd_succ] at this ⊢
    linarith
  | more i h0 h1 =>
    have r := hrow (i + 1) (by omega)
    have h0 := h0 (by omega)
    have h1 := h1 (by omega)
    rw [ite_eq_right (by omega), Nat.add_sub_cancel] at r
    rw [linkProd_succ] at h1 ⊢
    rw [linkProd_succ, eval_monoPoly_add_two]
    linear_combination linkProd c i * c (i + 1) * r + μ * h1 - c (i + 1) ^ 2 * h0

/-- The entry at the site `0` of an eigenvector is not zero. -/
lemma jacobi_eigenvector_zero_ne {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ}
    (hc : ∀ j, 1 ≤ j → j < N → c j ≠ 0) {x : Fin N → ℝ} {μ : ℝ}
    (hx : jacobi N c *ᵥ x = μ • x) (h0 : x ≠ 0) : x ⟨0, hN⟩ ≠ 0 := fun h => h0 <| by
  ext i
  have := jacobi_eigenvector_entry hN hx i
  rw [h, zero_mul] at this
  exact (mul_eq_zero.1 this).resolve_right (linkProd_ne_zero hc i.2)

/-- Reading a chain from its other end. -/
theorem jacobi_reverse {N : ℕ} {c : ℕ → ℝ} {x : Fin N → ℝ} {μ : ℝ}
    (hx : jacobi N c *ᵥ x = μ • x) :
    jacobi N (fun j => c (N - j)) *ᵥ (fun i => x i.rev) = μ • fun i => x i.rev := by
  ext i
  have h := congrFun hx i.rev
  simp only [mulVec, dotProduct, Pi.smul_apply] at h ⊢
  rw [← h, ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.revPerm_apply, Fin.rev_rev, jacobi, Fin.val_rev]
  congr 1
  have := i.2
  have := j.2
  split_ifs <;> first | omega | rfl | (congr 1; omega)

/-- A zero of the node polynomial gives an eigenvector. -/
theorem jacobi_exists_eigenvector {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ}
    (hc : ∀ j, 1 ≤ j → j < N → c j ≠ 0) {μ : ℝ}
    (hμ : (monoPoly (fun j => c j ^ 2) N).eval μ = 0) :
    ∃ x : Fin N → ℝ, x ≠ 0 ∧ jacobi N c *ᵥ x = μ • x := by
  set P : ℕ → ℝ := fun i => (monoPoly (fun j => c j ^ 2) i).eval μ with hP
  set X : ℕ → ℝ := fun i => if i < N then P i / linkProd c i else 0 with hXdef
  have hX : ∀ k, N ≤ k → X k = 0 := fun k hk => ite_eq_right (by omega)
  have hlt : ∀ k, k < N → X k = P k / linkProd c k := fun k hk => ite_eq_left hk
  refine ⟨fun j => X j, fun h => ?_, ?_⟩
  · have := congrFun h ⟨0, hN⟩
    simp [hXdef, hP, show 0 < N from hN] at this
  · ext ⟨i, hi⟩
    rw [jacobi_mulVec_apply c hX]
    change (if i = 0 then 0 else c i * X (i - 1)) + c (i + 1) * X (i + 1) = μ * X i
    have hnext : c (i + 1) * X (i + 1) = P (i + 1) / linkProd c i := by
      by_cases h : i + 1 < N
      · rw [hlt _ h, linkProd_succ]
        have := hc (i + 1) (by omega) h
        have := linkProd_ne_zero hc hi
        field_simp
      · have : i + 1 = N := by omega
        rw [hX _ (by omega), this, hP]
        simp [hμ]
    rw [hnext, hlt i hi]
    rcases i with _ | i
    · simp [hP]
    · have h1 := hc (i + 1) (by omega) hi
      have h2 := linkProd_ne_zero hc (show i < N by omega)
      have e : P (i + 2) = μ * P (i + 1) - c (i + 1) ^ 2 * P i := eval_monoPoly_add_two _ _ _
      rw [ite_eq_right (by omega), Nat.add_sub_cancel, hlt i (by omega), linkProd_succ, e]
      field_simp
      ring

/-- Eigenvectors of a symmetric matrix for distinct eigenvalues, one for each site, can be
normalised to an orthonormal basis; the last claim is completeness. -/
theorem exists_orthonormal_of_distinct {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ι → ℝ} (hμ : Function.Injective μ)
    (h : ∀ k, ∃ x : ι → ℝ, x ≠ 0 ∧ M *ᵥ x = μ k • x) :
    ∃ ψ : ι → ι → ℝ, (∀ k, M *ᵥ ψ k = μ k • ψ k) ∧
      (∀ k l, ψ k ⬝ᵥ ψ l = if k = l then 1 else 0) ∧
      ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0 := by
  choose x hx0 hx using h
  have hpos := fun k => dotProduct_self_pos (hx0 k)
  have horth : ∀ k l, k ≠ l → x k ⬝ᵥ x l = 0 := fun k l hkl => by
    have e := dotProduct_mulVec_symm hM (x k) (x l)
    rw [hx, hx, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e
    have : (μ l - μ k) * (x k ⬝ᵥ x l) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hkl (hμ h).symm)
  have hortho : ∀ k l, ((√(x k ⬝ᵥ x k))⁻¹ • x k) ⬝ᵥ ((√(x l ⬝ᵥ x l))⁻¹ • x l)
      = if k = l then 1 else 0 := fun k l => by
    rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    split_ifs with hkl
    · subst hkl
      have h1 := Real.sq_sqrt (hpos k).le
      have h2 := (Real.sqrt_pos.2 (hpos k)).ne'
      field_simp
      exact h1.symm
    · rw [horth k l hkl]; ring
  refine ⟨fun k => (√(x k ⬝ᵥ x k))⁻¹ • x k, fun k => ?_, hortho, fun i j => ?_⟩
  · rw [mulVec_smul, hx, smul_comm]
  · set A : Matrix ι ι ℝ := fun k i => ((√(x k ⬝ᵥ x k))⁻¹ • x k) i with hA
    have h1 : A * Aᵀ = 1 := by
      ext k l
      rw [Matrix.mul_apply, Matrix.one_apply]
      exact hortho k l
    have h2 : Aᵀ * A = 1 := mul_eq_one_comm.1 h1
    have h3 := congrFun (congrFun h2 i) j
    rwa [Matrix.mul_apply, Matrix.one_apply] at h3

/-- The expansion of a vector in a complete family. -/
lemma expand_of_complete {ι : Type*} [Fintype ι] [DecidableEq ι] {ψ : ι → ι → ℝ}
    (hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) (x : ι → ℝ) (i : ι) :
    x i = ∑ k, (ψ k ⬝ᵥ x) * ψ k i := by
  simp only [dotProduct, sum_mul]
  rw [sum_comm]
  have : ∀ j, ∑ k, ψ k j * x j * ψ k i = x j * if j = i then 1 else 0 := fun j => by
    rw [← hcomp j i, mul_sum]
    exact sum_congr rfl fun k _ => by ring
  simp [this]

/-- With a complete family of eigenvectors every eigenvalue is one of the family. -/
theorem eigenvalue_mem_of_complete {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {μ : ι → ℝ} {ψ : ι → ι → ℝ}
    (hψ : ∀ k, M *ᵥ ψ k = μ k • ψ k)
    (hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0)
    {ν : ℝ} (hν : HasEigenvalue (toLin' M) ν) : ∃ k, ν = μ k := by
  obtain ⟨x, hx0, hx⟩ := hasEigenvalue_iff_mulVec.1 hν
  by_contra hne
  push Not at hne
  have h0 : ∀ k, ψ k ⬝ᵥ x = 0 := fun k => by
    have e := dotProduct_mulVec_symm hM (ψ k) x
    rw [hx, hψ, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at e
    have : (ν - μ k) * (ψ k ⬝ᵥ x) = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hne k))
  exact hx0 (funext fun i => by rw [expand_of_complete hcomp x i]; simp [h0])

/-- The product of the end entries of a unit eigenvector, times the derivative of the node
polynomial, is the product of the links. -/
theorem jacobi_end_product {N : ℕ} (hN : 1 ≤ N) {c : ℕ → ℝ} {μ : Fin N → ℝ}
    {ψ : Fin N → Fin N → ℝ} (hψ : ∀ k, jacobi N c *ᵥ ψ k = μ k • ψ k)
    (hcomp : ∀ i j, ∑ k, ψ k i * ψ k j = if i = j then 1 else 0) (k : Fin N) :
    ψ k ⟨0, hN⟩ * ψ k ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩ * ∏ l ∈ univ.erase k, (μ k - μ l)
      = linkProd c (N - 1) := by
  have key : ∀ S : Finset (Fin N), S.card < N → ∃ Y : ℕ → ℝ, (∀ i, S.card < i → Y i = 0) ∧
      Y S.card = linkProd c S.card ∧
      ∀ l, (ψ l ⬝ᵥ fun i => Y i) = ψ l ⟨0, hN⟩ * ∏ s ∈ S, (μ l - μ s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨fun i => if i = 0 then 1 else 0, fun i hi => ite_eq_right (by simpa using hi.ne'),
        by simp, fun l => ?_⟩
      rw [dotProduct, sum_eq_single ⟨0, hN⟩ (fun i _ hi => ?_) (by simp)]
      · simp
      · have : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
        simp [this]
    | insert a S ha ih =>
      rw [card_insert_of_notMem ha]
      intro hS
      obtain ⟨Y, h0, h1, h2⟩ := ih (by omega)
      have hY : ∀ i, N ≤ i → Y i = 0 := fun i hi => h0 i (by omega)
      set Z : ℕ → ℝ := fun i =>
        ((if i = 0 then 0 else c i * Y (i - 1)) + c (i + 1) * Y (i + 1)) - μ a * Y i with hZ
      have hZfin : (fun i : Fin N => Z i)
          = (jacobi N c *ᵥ fun i => Y i) - μ a • fun i : Fin N => Y i := by
        ext i
        rw [Pi.sub_apply, jacobi_mulVec_apply c hY]
        rfl
      refine ⟨Z, fun i hi => ?_, ?_, fun l => ?_⟩
      · simp only [hZ]
        rw [ite_eq_right (by omega), h0 (i - 1) (by omega), h0 (i + 1) (by omega), h0 i (by omega)]
        ring
      · simp only [hZ]
        rw [ite_eq_right (by omega), Nat.add_sub_cancel, h0 (S.card + 1 + 1) (by omega),
          h0 (S.card + 1) (by omega), h1, linkProd_succ]
        ring
      · rw [hZfin, dotProduct_sub, dotProduct_mulVec_symm (jacobi_isHermitian N c), hψ,
          smul_dotProduct, dotProduct_smul, h2, prod_insert ha, smul_eq_mul, smul_eq_mul]
        ring
  have hcard : (univ.erase k).card = N - 1 := by
    rw [card_erase_of_mem (mem_univ k), card_univ, Fintype.card_fin]
  obtain ⟨Y, -, h1, h2⟩ := key (univ.erase k) (by omega)
  rw [hcard] at h1
  have e := expand_of_complete hcomp (fun i => Y i) ⟨N - 1, Nat.sub_one_lt_of_lt hN⟩
  rw [sum_eq_single k (fun l _ hl => ?_) (by simp), h2 k] at e
  · change Y (N - 1) = _ at e
    rw [← h1, e]
    ring
  · rw [h2 l, prod_eq_zero (mem_erase.2 ⟨hl, mem_univ l⟩) (sub_self _)]
    ring

end VolumeGap
