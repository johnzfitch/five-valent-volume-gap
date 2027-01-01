/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`), Section 5: the kernel of a symmetric matrix that joins two colours. The
kernels on the two colours differ by the numbers of sites, and their sum is a function of the characteristic polynomial.
-/
import HalfStrip.OperatorMatrix

namespace FreeEnd.Nullity

open Matrix Finset SquareRootGrowth.Diam

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {col : ι → Bool}

omit [DecidableEq ι] in
/-- Rank and nullity of the block from the colour `false` to the colour `true`. -/
theorem srcKer_add_rank (hcol : ∀ i j, col i = col j → M i j = 0) :
    Module.finrank ℝ (srcKer M col) +
      (M.submatrix (fun i : {i // col i = true} => (i : ι)) (fun j : {j // col j = false} => (j : ι))).rank =
        Fintype.card {j // col j = false} := by
  set A := M.submatrix (fun i : {i // col i = true} => (i : ι)) (fun j : {j // col j = false} => (j : ι)) with hA
  have hsum : ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → ∀ i, (M *ᵥ x) i = ∑ j : {j // col j = false}, M i j * x j := fun x hx i => by
    rw [← Finset.sum_subtype (univ.filter fun j => col j = false) (by simp) fun j => M i j * x j]
    refine (Finset.sum_filter_of_ne fun j _ hj => ?_).symm
    by_contra h
    exact hj (by rw [hx j (by simpa using h), mul_zero])
  let f : srcKer M col →ₗ[ℝ] LinearMap.ker A.mulVecLin :=
    { toFun := fun x => ⟨fun j => (x : ι → ℝ) j, by
        rw [LinearMap.mem_ker, mulVecLin_apply]
        funext i
        have h1 := congrFun x.2.2 i
        rw [hsum _ x.2.1] at h1
        exact h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      refine Subtype.ext (funext fun i => ?_)
      cases hi : col i with
      | true => rw [x.2.1 i hi, y.2.1 i hi]
      | false => exact congrFun (congrArg Subtype.val h) ⟨i, hi⟩
    · intro y
      have hy := LinearMap.mem_ker.1 y.2
      rw [mulVecLin_apply] at hy
      let x : ι → ℝ := fun i => if h : col i = false then (y : {j // col j = false} → ℝ) ⟨i, h⟩ else 0
      have hx : ∀ i, col i = true → x i = 0 := fun i hi => by simp [x, hi]
      have hxy : ∀ j : {j // col j = false}, x j = (y : {j // col j = false} → ℝ) j := fun j => by simp [x, j.2]
      refine ⟨⟨x, hx, funext fun i => ?_⟩, Subtype.ext (funext hxy)⟩
      rw [hsum x hx]
      cases hi : col i with
      | true =>
        have h1 := congrFun hy ⟨i, hi⟩
        simp only [hxy]
        exact h1
      | false => exact sum_eq_zero fun j _ => by rw [hcol i j (hi.trans j.2.symm), zero_mul]
  rw [(LinearEquiv.ofBijective f hf).finrank_eq, add_comm, Matrix.rank, LinearMap.finrank_range_add_finrank_ker,
    Module.finrank_fintype_fun_eq_card]

omit [DecidableEq ι] in
/-- The kernel is the sum of the kernels on the two colours. -/
theorem ker_eq_add (hcol : ∀ i j, col i = col j → M i j = 0) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = Module.finrank ℝ (srcKer M col) + Module.finrank ℝ (srcKer M fun i => !col i) := by
  have h1 : srcKer M col ⊓ srcKer M (fun i => !col i) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro x ⟨hx, hy⟩
    funext i
    cases hi : col i with
    | true => exact hx.1 i hi
    | false => exact hy.1 i (by simp [hi])
  have h2 : srcKer M col ⊔ srcKer M (fun i => !col i) = LinearMap.ker M.mulVecLin := by
    refine le_antisymm (sup_le (fun x hx => ?_) fun x hx => ?_) fun x hx => ?_
    · exact LinearMap.mem_ker.2 hx.2
    · exact LinearMap.mem_ker.2 hx.2
    have hx0 : M *ᵥ x = 0 := LinearMap.mem_ker.1 hx
    have key : ∀ b : Bool, M *ᵥ (fun i => if col i = b then x i else 0) = 0 := fun b => by
      funext i
      by_cases hi : col i = b
      · refine sum_eq_zero fun j _ => ?_
        dsimp only
        split_ifs with hj
        · rw [hcol i j (hi.trans hj.symm), zero_mul]
        · rw [mul_zero]
      · rw [← hx0]
        refine sum_congr rfl fun j _ => ?_
        dsimp only
        split_ifs with hj
        · rfl
        · have : col i = col j := by revert hi hj; cases col i <;> cases col j <;> cases b <;> simp
          rw [hcol i j this, zero_mul, zero_mul]
    refine Submodule.mem_sup.2 ⟨_, ⟨fun i hi => ?_, key false⟩, _, ⟨fun i hi => ?_, key true⟩, funext fun i => ?_⟩
    · simp [hi]
    · have : col i = false := by simpa using hi
      simp [this]
    · cases hi : col i <;> simp [hi]
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq (srcKer M col) (srcKer M fun i => !col i)
  rw [h1, h2, finrank_bot, add_zero] at h3
  exact h3

omit [DecidableEq ι] in
/-- **The count.** Twice the nullity on the colour `false` is the nullity of the matrix and the difference of the numbers of sites. -/
theorem two_srcKer (hM : M.IsHermitian) (hcol : ∀ i j, col i = col j → M i j = 0) :
    2 * Module.finrank ℝ (srcKer M col) + (univ.filter fun i => col i = true).card =
      Module.finrank ℝ (LinearMap.ker M.mulVecLin) + (univ.filter fun i => col i = false).card := by
  have h1 := srcKer_add_rank hcol
  have h2 := srcKer_add_rank (col := fun i => !col i) (M := M) fun i j h => hcol i j (by simpa using h)
  have h3 := ker_eq_add hcol
  rw [Fintype.card_subtype] at h1 h2
  have h4 : (M.submatrix (fun i : {i // (!col i) = true} => (i : ι)) (fun j : {j // (!col j) = false} => (j : ι))).rank =
      (M.submatrix (fun i : {i // col i = true} => (i : ι)) (fun j : {j // col j = false} => (j : ι))).rank := by
    rw [← Matrix.rank_transpose]
    let e : {i // (!col i) = true} ≃ {j // col j = false} := Equiv.subtypeEquivRight fun i => by simp
    let e' : {i // (!col i) = false} ≃ {j // col j = true} := Equiv.subtypeEquivRight fun i => by simp
    have h5 : (M.submatrix (fun i : {i // (!col i) = true} => (i : ι)) (fun j : {j // (!col j) = false} => (j : ι)))ᵀ =
        (M.submatrix (fun i : {i // col i = true} => (i : ι)) (fun j : {j // col j = false} => (j : ι))).submatrix e' e := by
      ext i j
      exact hM.apply (i : ι) (j : ι)
    rw [h5, Matrix.rank_submatrix]
  rw [h4] at h2
  simp only [Bool.not_eq_false'] at h2
  omega

/-- The nullity of a symmetric matrix is a function of the characteristic polynomial. -/
theorem ker_eq_roots (hM : M.IsHermitian) :
    Module.finrank ℝ (LinearMap.ker M.mulVecLin) = (M.charpoly.roots.filter fun t => t = 0).card := by
  classical
  have h1 := hM.roots_charpoly_eq_eigenvalues
  have h2 := hM.rank_eq_card_non_zero_eigs
  have h3 := LinearMap.finrank_range_add_finrank_ker M.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card] at h3
  rw [Matrix.rank, Fintype.card_subtype] at h2
  rw [h1, Multiset.filter_map, Multiset.card_map]
  have h4 := Finset.card_filter_add_card_filter_not (s := (univ : Finset ι)) fun i => hM.eigenvalues i = 0
  rw [card_univ] at h4
  have h5 : (Multiset.filter ((fun t : ℝ => t = 0) ∘ (RCLike.ofReal ∘ hM.eigenvalues)) univ.val).card =
      (univ.filter fun i => hM.eigenvalues i = 0).card := by
    rw [Finset.card_def, Finset.filter_val]
    congr 1
  rw [h5]
  simp only [ne_eq] at h2
  omega

end FreeEnd.Nullity
