/-
Helper for Section 7 of "The Sharp Slope on Every Fixed-Difference Ray" (Theorem 1.2): the reduction
of a bound on the eigenvalues of `genMatrix y b (b + 2m) a M` to a preimage on the rectangle, for a
finite second chain `y`. The proofs are those of `ThreeSpin/InverseRay.lean` and `InverseBasis.lean`.
-/
import SharpSlope.FiniteModel

namespace SharpSlope

open Matrix Finset Module.End UniformGap ThreeSpin UniformGap.FreeRowAux
open VolumeGap hiding ext0 cas

/-- There are no sites for the wrong parity. -/
lemma gen_parity {y : ℕ → ℝ} {b m a : ℕ} {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (genMatrix y b (b + 2 * m) a M)) μ) : (a + M) % 2 = 0 := by
  obtain ⟨x, hx, -⟩ := hasEigenvalue_iff_mulVec.1 hμ
  obtain ⟨p, -⟩ := Function.ne_iff.1 hx
  have := (mem_raySite.1 p.2).2.1
  omega

/-- The two chains. -/
noncomputable def genZ (y : ℕ → ℝ) (b m a : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ :=
  sumOp (stark (b + 1) m) (jacobi (a + 1) y) ψ

lemma genZ_apply (y : ℕ → ℝ) (b m a : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (i : Fin (b + 1))
    (j : Fin (a + 1)) : genZ y b m a ψ i j = idxOp (b + 1) m y (ext0 ψ) i j := by
  unfold genZ sumOp idxOp
  rw [Matrix.add_apply]
  congr 1
  · have := stark_mulVec (N := b + 1) (m := m) (X := fun i => ext0 ψ i j)
      (fun k hk => ext0_out ψ (by omega)) i
    rw [← this, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by beta_reduce; rw [ext0_apply]
  · have := jacobi_mulVec_apply (n := a + 1) y (X := ext0 ψ i)
      (fun k hk => ext0_out ψ (by omega)) j
    unfold chainOp
    rw [← this, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [ext0_apply, mul_comm]
    congr 1
    exact congrFun (congrFun (jacobi_isHermitian _ _).isSymm j) k

/-- The image in terms of the four neighbours. -/
lemma genZ_nbr (y : ℕ → ℝ) (b m a : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (i : Fin (b + 1))
    (j : Fin (a + 1)) : genZ y b m a ψ i j =
      ((if (i : ℕ) = 0 then 0 else starkLink (b + 1) m i * ext0 ψ (i - 1) j) +
        starkLink (b + 1) m (i + 1) * ext0 ψ (i + 1) j) +
      ((if (j : ℕ) = 0 then 0 else y j * ext0 ψ i (j - 1)) +
        y (j + 1) * ext0 ψ i (j + 1)) := by
  rw [genZ_apply]; rfl

section Support

variable {b m a : ℕ} {M : ℤ} {y : ℕ → ℝ}

/-- The image of a vector on the sources lives on the targets. -/
lemma genZ_eq_zero_of_src (hM : (a + M) % 2 = 0) {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h : OnSrc m M ψ) (i : Fin (b + 1)) (j : Fin (a + 1))
    (ht : ¬Tgt m a M i j) : genZ y b m a ψ i j = 0 := by
  rw [genZ_nbr]
  have key : ∀ i' j' : ℕ, (i' = i + 1 ∧ j' = j) ∨ (i = i' + 1 ∧ j' = j) ∨ (i' = i ∧ j' = j + 1) ∨
      (i' = i ∧ (j : ℕ) = j' + 1) → ext0 ψ i' j' = 0 := fun i' j' hh => by
    refine ext0_src h fun hs => ht ?_
    unfold Src Tgt rL idxG at *
    rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  rw [key (i + 1) j (by omega), key i (j + 1) (by omega)]
  split_ifs with h1 h2 h2
  · ring
  · rw [key i (j - 1) (by omega)]; ring
  · rw [key (i - 1) j (by omega)]; ring
  · rw [key (i - 1) j (by omega), key i (j - 1) (by omega)]; ring

/-- **Cutting a solution down to the sources.** If `ψ` has the image of a vector on the sources and
vanishes at the exterior sites of source colour in the first row, then its part on the source colour
is a vector on the sources with the same image. -/
theorem gen_solution (hM : (a + M) % 2 = 0) {ψ₀ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h₀ : OnSrc m M ψ₀) (h : genZ y b m a ψ = genZ y b m a ψ₀)
    (h1 : ∀ j : Fin (a + 1), odd' m a M 0 j → ¬Src m a M 0 j → ψ 0 j = 0) :
    ∃ φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M φ ∧
      genZ y b m a φ = genZ y b m a ψ₀ ∧ ∀ i j, φ i j ^ 2 ≤ ψ i j ^ 2 := by
  set φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ :=
    Matrix.of fun i j => if odd' m a M i j then ψ i j else 0 with hφ
  have e1 : ∀ i j : ℕ, odd' m a M i j → ext0 φ i j = ext0 ψ i j := fun i j ho => by
    unfold ext0
    split_ifs
    · rw [hφ, of_apply, ite_eq_left ho]
    · rfl
  have e0 : ∀ i j : ℕ, ¬odd' m a M i j → ext0 φ i j = 0 := fun i j ho => by
    unfold ext0
    split_ifs
    · rw [hφ, of_apply, ite_eq_right ho]
    · rfl
  have hZ : genZ y b m a φ = genZ y b m a ψ₀ := by
    ext i j
    by_cases ho : odd' m a M i j
    · rw [genZ_eq_zero_of_src hM h₀ i j (fun ht => by unfold odd' at ho; have := ht.2.2; omega),
        genZ_nbr]
      have key : ∀ i' j' : ℕ, (i' = i + 1 ∧ j' = j) ∨ (i = i' + 1 ∧ j' = j) ∨
          (i' = i ∧ j' = j + 1) ∨ (i' = i ∧ (j : ℕ) = j' + 1) → ext0 φ i' j' = 0 := fun i' j' hh => by
        refine e0 _ _ fun hs => ?_
        unfold odd' rL idxG at *
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [key (i + 1) j (by omega), key i (j + 1) (by omega)]
      split_ifs with h1 h2 h2
      · ring
      · rw [key i (j - 1) (by omega)]; ring
      · rw [key (i - 1) j (by omega)]; ring
      · rw [key (i - 1) j (by omega), key i (j - 1) (by omega)]; ring
    · rw [← h, genZ_nbr, genZ_nbr]
      have key : ∀ i' j' : ℕ, (i' = i + 1 ∧ j' = j) ∨ (i = i' + 1 ∧ j' = j) ∨
          (i' = i ∧ j' = j + 1) ∨ (i' = i ∧ (j : ℕ) = j' + 1) → ext0 φ i' j' = ext0 ψ i' j' :=
        fun i' j' hh => by
        refine e1 _ _ ?_
        unfold odd' rL idxG at *
        rcases hh with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
      rw [key (i + 1) j (by omega), key i (j + 1) (by omega)]
      split_ifs with h1 h2 h2
      · ring
      · rw [key i (j - 1) (by omega)]
      · rw [key (i - 1) j (by omega)]
      · rw [key (i - 1) j (by omega), key i (j - 1) (by omega)]
  refine ⟨φ, ?_, hZ, fun i j => ?_⟩
  · -- the difference with `ψ₀` is a kernel vector
    have hrow : ∀ i j, ext0 (φ - ψ₀) i j = ext0 φ i j - ext0 ψ₀ i j := fun i j => by
      unfold ext0; split_ifs <;> simp
    have hker : ∀ i j, genZ y b m a (φ - ψ₀) i j = 0 := fun i j => by
      have := congrFun (congrFun hZ i) j
      rw [genZ_nbr, genZ_nbr] at this
      rw [genZ_nbr]
      simp only [hrow]
      split_ifs at this ⊢ <;> linear_combination this
    have hc : ∀ i j : ℕ, ¬odd' m a M i j → ext0 (φ - ψ₀) i j = 0 := fun i j ho => by
      rw [hrow, e0 i j ho, ext0_src h₀ fun hs => ho hs.2.2, sub_zero]
    have main : ∀ i : ℕ, (∀ i' ≤ i, ∀ j, ¬Src m a M i' j → ext0 (φ - ψ₀) i' j = 0) := by
      intro i
      induction i with
      | zero =>
        intro i' hi' j hs
        obtain rfl : i' = 0 := by omega
        by_cases ho : odd' m a M 0 j
        · rw [hrow, e1 _ _ ho, ext0_src h₀ hs, sub_zero]
          unfold ext0
          split_ifs with hj
          · exact h1 ⟨j, hj.2⟩ ho hs
          · rfl
        · exact hc _ _ ho
      | succ i ih =>
        intro i' hi' j hs
        rcases Nat.lt_or_ge i' (i + 1) with hlt | hge
        · exact ih i' (by omega) j hs
        obtain rfl : i' = i + 1 := by omega
        by_cases ho : odd' m a M (i + 1) j
        swap
        · exact hc _ _ ho
        by_cases hin : i + 1 < b + 1 ∧ j < a + 1
        swap
        · exact ext0_out _ hin
        have hk := hker ⟨i, by omega⟩ ⟨j, hin.2⟩
        rw [genZ_nbr] at hk
        dsimp only at hk
        have hns : ∀ j', (j' = j + 1 ∨ j = j' + 1) → ext0 (φ - ψ₀) i j' = 0 := fun j' hj' => by
          refine ih i le_rfl _ fun hs' => hs ?_
          unfold Src odd' rL idxG at *
          rcases hj' with h | h <;> refine ⟨?_, ?_, ?_⟩ <;> omega
        have hns' : ∀ i'', i = i'' + 1 → ext0 (φ - ψ₀) i'' j = 0 := fun i'' hi'' => by
          refine ih i'' (by omega) _ fun hs' => hs ?_
          unfold Src odd' rL idxG at *
          refine ⟨?_, ?_, ?_⟩ <;> omega
        rw [hns (j + 1) (Or.inl rfl)] at hk
        have hl := starkLink_ne_zero (N := b + 1) (m := m) (Nat.cast_nonneg m) (i + 1) (by omega) hin.1
        have : starkLink (b + 1) m (i + 1) * ext0 (φ - ψ₀) (i + 1) j = 0 := by
          split_ifs at hk with h1 h2 h2
          · linarith
          · rw [hns (j - 1) (by omega)] at hk; linarith
          · rw [hns' (i - 1) (by omega)] at hk; linarith
          · rw [hns' (i - 1) (by omega), hns (j - 1) (by omega)] at hk; linarith
        exact (mul_eq_zero.1 this).resolve_left hl
    intro i j hs
    have := main i i le_rfl j hs
    rw [hrow, ext0_src h₀ hs, sub_zero, ext0_apply] at this
    exact this
  · rw [hφ, of_apply]
    split_ifs
    · exact le_rfl
    · rw [zero_pow two_ne_zero]; exact sq_nonneg _

end Support

/-! ### The matrix on the sites -/

section Inverse

variable {b m a : ℕ} {M : ℤ} {y : ℕ → ℝ}

lemma gen_mulVec (hM : (a + M) % 2 = 0) (w : raySite b (b + 2 * m) a M → ℝ) (i : Fin (b + 1))
    (j : Fin (a + 1)) (h : rPt m a M i j ∈ raySite b (b + 2 * m) a M) :
    (genMatrix y b (b + 2 * m) a M *ᵥ w) ⟨rPt m a M i j, h⟩ =
      √(invWt m a M i j) * genZ y b m a (lift w) i j := by
  have hG := genModel y (b := b) (c := b + 2 * m) (a := a) (M := M) (by omega) (by push_cast; omega)
  have hop := hG.op w i j (by rw [rayPt_eq]; exact h)
  simp only [rayPt_eq] at hop
  rw [hop, genZ_apply]
  have hN : idxN b (b + 2 * m) = b + 1 := by unfold idxN; rw [min_eq_left (by omega)]
  have hm : idxM b (b + 2 * m) = m := by
    unfold idxM; push_cast
    rw [show (b : ℝ) - (b + 2 * m) = -(2 * m) by ring, abs_neg, abs_of_nonneg (by positivity)]
    ring
  rw [hN, hm]
  congr 2
  funext i j
  unfold ext0 lift
  by_cases hs : rPt m a M i j ∈ raySite b (b + 2 * m) a M
  · rw [dite_eq_left hs, dite_eq_left ((rPt_mem hM i j).1 hs).1, of_apply, dite_eq_left hs]; rfl
  · rw [dite_eq_right hs]
    split_ifs
    · rw [of_apply, dite_eq_right hs]
    · rfl

/-- **The reduction to a preimage.** -/
theorem gen_inverse {κ : ℝ} {μ : ℝ}
    (H : ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ₀ →
      ∃ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ ∧ genZ y b m a ψ = genZ y b m a ψ₀ ∧
        ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), ψ i j ^ 2 / invWt m a M i j ≤
          κ * ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * genZ y b m a ψ₀ i j ^ 2)
    (hμ : HasEigenvalue (toLin' (genMatrix y b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    1 ≤ κ * μ ^ 2 := by
  have hM := gen_parity hμ
  set T := genMatrix y b (b + 2 * m) a M with hT
  have hTs : T.IsHermitian := genMatrix_isHermitian _ _ _ _ _
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (M := T)
    (col := fun p : raySite b (b + 2 * m) a M => decide ((p.1.1 + p.1.2) / 2 % 2 = 0))
    (fun p q h => genMatrix_eq_zero_of_col p q h) hμ h0
  have hsrc : OnSrc m M (lift x) := fun i j hs => by
    unfold lift
    rw [of_apply]
    split_ifs with h
    · rw [hx _ (by
        rw [decide_eq_true_iff]
        have := (rPt_mem hM i j).1 h
        by_contra hc
        exact hs ⟨this.2.1, this.2.2, by unfold rPt at hc; dsimp only at hc; omega⟩), mul_zero]
    · rfl
  obtain ⟨ψ, h1, h2, h3⟩ := H _ hsrc
  -- the vector on the sites with `D x' = ψ`
  set f : ℤ × ℤ → ℝ := fun p => ext0 ψ ((p.1 - 2 * m) / 2).toNat ((p.2 + a + M) / 2).toNat with hf
  have hfp : ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), f (rPt m a M i j) = ψ i j := fun i j => by
    rw [← ext0_apply ψ, hf]
    unfold rPt rL idxG
    dsimp only
    congr 1 <;> omega
  set x' : raySite b (b + 2 * m) a M → ℝ := fun p => f p / √(raySq p) with hx'
  have hl : lift x' = ψ := by
    ext i j
    unfold lift
    rw [of_apply]
    split_ifs with h
    · have := Real.sqrt_pos.2 (wt_pos h)
      rw [hx']
      dsimp only
      rw [hfp]
      exact mul_div_cancel₀ _ this.ne'
    · refine (h1 i j fun hs => h ((rPt_mem hM i j).2 ⟨⟨i.2, j.2⟩, hs.1, hs.2.1⟩)).symm
  have hTx : T *ᵥ x' = T *ᵥ x := by
    funext p
    obtain ⟨i, j, h⟩ := rayPt_surj p.2
    rw [rayPt_eq] at h
    have hp : p = ⟨rPt m a M i j, h ▸ p.2⟩ := Subtype.ext h.symm
    have hij := ((rPt_mem hM i j).1 (h ▸ p.2)).1
    rw [hp, gen_mulVec hM x' ⟨i, hij.1⟩ ⟨j, hij.2⟩, gen_mulVec hM x ⟨i, hij.1⟩ ⟨j, hij.2⟩, hl, h2]
  have hX := dotProduct_self_pos hx0
  have e1 : T *ᵥ x ⬝ᵥ T *ᵥ x = μ ^ 2 * (x ⬝ᵥ x) := by
    rw [← dotProduct_mulVec_symm hTs, hxx, dotProduct_smul, smul_eq_mul]
  have e2 : x ⬝ᵥ x = x ⬝ᵥ x' := by
    have : μ ^ 2 * (x ⬝ᵥ x) = μ ^ 2 * (x ⬝ᵥ x') := by
      rw [← e1]
      nth_rw 2 [← hTx]
      rw [dotProduct_mulVec_symm hTs, hxx, smul_dotProduct, smul_eq_mul]
    exact mul_left_cancel₀ (pow_ne_zero 2 h0) this
  have e3 : x ⬝ᵥ x ≤ x' ⬝ᵥ x' := by
    have : 0 ≤ (x - x') ⬝ᵥ (x - x') := by rw [← sum_sq_eq_dotProduct]; positivity
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm x' x] at this
    linarith
  have e4 : x' ⬝ᵥ x' ≤ ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), ψ i j ^ 2 / invWt m a M i j := by
    rw [← sum_sq_eq_dotProduct, sum_sites hM]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    split_ifs with h
    · rw [hx']
      dsimp only
      rw [hfp, div_pow, Real.sq_sqrt (raySq_pos h).le]; exact le_rfl
    · rw [h1 i j fun hs => h ((rPt_mem hM i j).2 ⟨⟨i.2, j.2⟩, hs.1, hs.2.1⟩)]; simp
  have e5 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * genZ y b m a (lift x) i j ^ 2 = T *ᵥ x ⬝ᵥ T *ᵥ x := by
    rw [← sum_sq_eq_dotProduct, sum_sites hM]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [gen_mulVec hM x i j h, mul_pow, Real.sq_sqrt (wt_pos h).le]
    · rw [genZ_eq_zero_of_src hM hsrc i j fun hs =>
        h ((rPt_mem hM i j).2 ⟨⟨i.2, j.2⟩, hs.1, hs.2.1⟩)]; simp
  rw [e5, e1] at h3
  refine le_of_mul_le_mul_right ?_ hX
  have := e3.trans (e4.trans h3)
  linarith

end Inverse




section Bound

variable {b m a : ℕ} {M : ℤ} {y : ℕ → ℝ}

lemma gen_sizeP_le (hM : (a + M) % 2 = 0) {ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h : OnSrc m M ψ₀) : sizeP m * sqn (genZ y b m a ψ₀) ≤
      ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * genZ y b m a ψ₀ i j ^ 2 := by
  unfold sqn
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  by_cases ht : Tgt m a M i j
  · exact mul_le_mul_of_nonneg_right ((sizeP_mono (by omega)).trans (wt_tgt_ge hM ht)) (sq_nonneg _)
  · rw [genZ_eq_zero_of_src hM h i j ht]; simp

theorem gen_bound {K s μ : ℝ} (hK : 0 ≤ K) (hs : 0 < s)
    (H : ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ₀ →
      ∃ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ ∧ genZ y b m a ψ = genZ y b m a ψ₀ ∧
        (∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ψ i j ≠ 0 → s ≤ invWt m a M i j) ∧
        sqn ψ ≤ K * sqn (genZ y b m a ψ₀))
    (hμ : HasEigenvalue (toLin' (genMatrix y b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    sizeP m * s ≤ K * μ ^ 2 := by
  have hM := gen_parity hμ
  have hP := sizeP_pos m
  have := gen_inverse (κ := K / (sizeP m * s)) (fun ψ₀ h => by
    obtain ⟨ψ, h1, h2, h3, h4⟩ := H ψ₀ h
    refine ⟨ψ, h1, h2, (sum_div_wt_le hs h3).trans ?_⟩
    calc 1 / s * sqn ψ ≤ 1 / s * (K * sqn (genZ y b m a ψ₀)) := by gcongr
      _ = K / (sizeP m * s) * (sizeP m * sqn (genZ y b m a ψ₀)) := by field_simp
      _ ≤ _ := by gcongr; exact gen_sizeP_le hM h) hμ h0
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)] at this
  linarith

end Bound

end SharpSlope
