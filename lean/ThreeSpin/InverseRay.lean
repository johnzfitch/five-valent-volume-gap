/-
Helper for Sections 4 to 6 of "The Three-Spin Limit of the Five-Valent Volume Operator": the
reduction of a bound on the eigenvalues of `rayMatrix b (b + 2m) a M` to a preimage on the rectangle.

* `Src`, `Tgt`: the sources and targets in the indices `i < b + 1`, `j < a + 1` of the rectangle;
* `invWt m a M i j = D²`, the size of a site;
* `ray_inverse`: if every `ψ₀` on the sources has a `ψ` on the sources with the same image and
  `∑ ψ² / D² ≤ κ ∑ D² r²`, then `1 ≤ κ μ²` for each eigenvalue `μ ≠ 0`;
* `sumOp_eq_zero_of_src`: the image of a vector on the sources lives on the targets;
* `ray_solution`: a solution which vanishes on the exterior of the first row can be cut down to the
  sources.
-/
import ThreeSpin.InverseTensor
import ThreeSpin.RankIndex

namespace ThreeSpin

open Matrix Finset Module.End VolumeGap UniformGap UniformGap.FreeRowAux

/-- `2ℓ`. -/
def rL (m i : ℕ) : ℤ := 2 * m + 2 * i

/-- A source in indices. -/
def Src (m a : ℕ) (M : ℤ) (i j : ℕ) : Prop :=
  idxG a M j ≤ rL m i ∧ -idxG a M j ≤ rL m i ∧ (rL m i + idxG a M j) / 2 % 2 = 1

/-- A target in indices. -/
def Tgt (m a : ℕ) (M : ℤ) (i j : ℕ) : Prop :=
  idxG a M j ≤ rL m i ∧ -idxG a M j ≤ rL m i ∧ (rL m i + idxG a M j) / 2 % 2 = 0

/-- A vector on the sources. -/
def OnSrc {b a : ℕ} (m : ℕ) (M : ℤ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) : Prop :=
  ∀ (i : Fin (b + 1)) (j : Fin (a + 1)), ¬Src m a M i j → ψ i j = 0

/-- `D²` in indices. -/
noncomputable def invWt (m a : ℕ) (M : ℤ) (i j : ℕ) : ℝ := raySq (rL m i, idxG a M j)

/-- The two chains. -/
noncomputable def rayZ' (b m a : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) :
    Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ :=
  sumOp (stark (b + 1) m) (jacobi (a + 1) (spinLink a)) ψ

/-- The extension by zero. -/
noncomputable def ext0 {N K : ℕ} (ψ : Matrix (Fin N) (Fin K) ℝ) (i j : ℕ) : ℝ :=
  if h : i < N ∧ j < K then ψ ⟨i, h.1⟩ ⟨j, h.2⟩ else 0

lemma ext0_apply {N K : ℕ} (ψ : Matrix (Fin N) (Fin K) ℝ) (i : Fin N) (j : Fin K) :
    ext0 ψ i j = ψ i j := by unfold ext0; rw [dite_eq_left ⟨i.2, j.2⟩]

lemma ext0_out {N K : ℕ} (ψ : Matrix (Fin N) (Fin K) ℝ) {i j : ℕ} (h : ¬(i < N ∧ j < K)) :
    ext0 ψ i j = 0 := dite_eq_right h

lemma rayZ'_apply (b m a : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (i : Fin (b + 1))
    (j : Fin (a + 1)) : rayZ' b m a ψ i j = idxOp (b + 1) m (spinLink a) (ext0 ψ) i j := by
  unfold rayZ' sumOp idxOp
  rw [Matrix.add_apply]
  congr 1
  · have := stark_mulVec (N := b + 1) (m := m) (X := fun i => ext0 ψ i j)
      (fun k hk => ext0_out ψ (by omega)) i
    rw [← this, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by beta_reduce; rw [ext0_apply]
  · have := jacobi_mulVec_apply (n := a + 1) (spinLink a) (X := ext0 ψ i)
      (fun k hk => ext0_out ψ (by omega)) j
    unfold chainOp
    rw [← this, Matrix.mul_apply]
    refine sum_congr rfl fun k _ => ?_
    beta_reduce
    rw [ext0_apply, mul_comm]
    congr 1
    exact congrFun (congrFun (jacobi_isHermitian _ _).isSymm j) k

/-- The image in terms of the four neighbours. -/
lemma rayZ'_nbr (b m a : ℕ) (ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ) (i : Fin (b + 1))
    (j : Fin (a + 1)) : rayZ' b m a ψ i j =
      ((if (i : ℕ) = 0 then 0 else starkLink (b + 1) m i * ext0 ψ (i - 1) j) +
        starkLink (b + 1) m (i + 1) * ext0 ψ (i + 1) j) +
      ((if (j : ℕ) = 0 then 0 else spinLink a j * ext0 ψ i (j - 1)) +
        spinLink a (j + 1) * ext0 ψ i (j + 1)) := by
  rw [rayZ'_apply]; rfl

section Support

variable {b m a : ℕ} {M : ℤ}

lemma ext0_src {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h : OnSrc m M ψ) {i j : ℕ} (hs : ¬Src m a M i j) : ext0 ψ i j = 0 := by
  unfold ext0
  split_ifs with h1
  · exact h _ _ hs
  · rfl

/-- The image of a vector on the sources lives on the targets. -/
lemma rayZ'_eq_zero_of_src (hM : (a + M) % 2 = 0) {ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h : OnSrc m M ψ) (i : Fin (b + 1)) (j : Fin (a + 1))
    (ht : ¬Tgt m a M i j) : rayZ' b m a ψ i j = 0 := by
  rw [rayZ'_nbr]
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

/-- The colour of the sources in indices. -/
def odd' (m a : ℕ) (M : ℤ) (i j : ℕ) : Prop := (rL m i + idxG a M j) / 2 % 2 = 1

instance (m a : ℕ) (M : ℤ) (i j : ℕ) : Decidable (odd' m a M i j) := by unfold odd'; infer_instance

/-- **Cutting a solution down to the sources.** If `ψ` has the image of a vector on the sources and
vanishes at the exterior sites of source colour in the first row, then its part on the source colour
is a vector on the sources with the same image. -/
theorem ray_solution (hM : (a + M) % 2 = 0) {ψ₀ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ}
    (h₀ : OnSrc m M ψ₀) (h : rayZ' b m a ψ = rayZ' b m a ψ₀)
    (h1 : ∀ j : Fin (a + 1), odd' m a M 0 j → ¬Src m a M 0 j → ψ 0 j = 0) :
    ∃ φ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M φ ∧
      rayZ' b m a φ = rayZ' b m a ψ₀ ∧ ∀ i j, φ i j ^ 2 ≤ ψ i j ^ 2 := by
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
  have hZ : rayZ' b m a φ = rayZ' b m a ψ₀ := by
    ext i j
    by_cases ho : odd' m a M i j
    · rw [rayZ'_eq_zero_of_src hM h₀ i j (fun ht => by unfold odd' at ho; have := ht.2.2; omega),
        rayZ'_nbr]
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
    · rw [← h, rayZ'_nbr, rayZ'_nbr]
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
    have hker : ∀ i j, rayZ' b m a (φ - ψ₀) i j = 0 := fun i j => by
      have := congrFun (congrFun hZ i) j
      rw [rayZ'_nbr, rayZ'_nbr] at this
      rw [rayZ'_nbr]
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
        rw [rayZ'_nbr] at hk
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

/-- A site of the rectangle in indices. -/
def rPt (m a : ℕ) (M : ℤ) (i j : ℕ) : ℤ × ℤ := (rL m i, idxG a M j)

lemma rayPt_eq (b m a : ℕ) (M : ℤ) (i j : ℕ) : rayPt b (b + 2 * m) a M i j = rPt m a M i j := by
  unfold rayPt rPt idxL rL
  have h := abs_cases ((b : ℤ) - (b + 2 * m : ℕ))
  exact Prod.ext (by dsimp only; push_cast at *; omega) rfl

/-- There are no sites for the wrong parity. -/
lemma ray_parity {b m a : ℕ} {M : ℤ} {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) : (a + M) % 2 = 0 := by
  obtain ⟨x, hx, -⟩ := hasEigenvalue_iff_mulVec.1 hμ
  obtain ⟨p, -⟩ := Function.ne_iff.1 hx
  have := (mem_raySite.1 p.2).2.1
  omega

section Inverse

variable {b m a : ℕ} {M : ℤ}

lemma rPt_mem (hM : (a + M) % 2 = 0) (i j : ℕ) : rPt m a M i j ∈ raySite b (b + 2 * m) a M ↔
    (i < b + 1 ∧ j < a + 1) ∧ idxG a M j ≤ rL m i ∧ -idxG a M j ≤ rL m i := by
  rw [← rayPt_eq b, rayPt_mem (by omega) (by push_cast; omega), mem_idxSites]
  have h := abs_cases ((b : ℤ) - (b + 2 * m : ℕ))
  unfold idxN idxL rL
  rw [min_eq_left (by omega)]
  push_cast at *
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, ?_, ?_⟩ <;> omega

/-- The vector `D w` on the rectangle. -/
noncomputable def lift (w : raySite b (b + 2 * m) a M → ℝ) : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ :=
  Matrix.of fun i j => if h : rPt m a M i j ∈ raySite b (b + 2 * m) a M then
    √(invWt m a M i j) * w ⟨rPt m a M i j, h⟩ else 0

lemma ray_mulVec (hM : (a + M) % 2 = 0) (w : raySite b (b + 2 * m) a M → ℝ) (i : Fin (b + 1))
    (j : Fin (a + 1)) (h : rPt m a M i j ∈ raySite b (b + 2 * m) a M) :
    (rayMatrix b (b + 2 * m) a M *ᵥ w) ⟨rPt m a M i j, h⟩ =
      √(invWt m a M i j) * rayZ' b m a (lift w) i j := by
  have hG := rayModel (b := b) (c := b + 2 * m) (a := a) (M := M) (by omega) (by push_cast; omega)
  have hop := hG.op w i j (by rw [rayPt_eq]; exact h)
  simp only [rayPt_eq] at hop
  rw [hop, rayZ'_apply]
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

lemma sum_sites (hM : (a + M) % 2 = 0) (F : raySite b (b + 2 * m) a M → ℝ) :
    ∑ p, F p = ∑ i : Fin (b + 1), ∑ j : Fin (a + 1),
      if h : rPt m a M i j ∈ raySite b (b + 2 * m) a M then F ⟨_, h⟩ else 0 := by
  have hs : ∀ p : raySite b (b + 2 * m) a M, ∃ q : Fin (b + 1) × Fin (a + 1),
      rPt m a M q.1 q.2 = p := fun p => by
    obtain ⟨i, j, h⟩ := rayPt_surj p.2
    rw [rayPt_eq] at h
    have := (rPt_mem hM i j).1 (h ▸ p.2)
    exact ⟨(⟨i, this.1.1⟩, ⟨j, this.1.2⟩), h⟩
  choose e he using hs
  rw [← Fintype.sum_prod_type' (f := fun (i : Fin (b + 1)) (j : Fin (a + 1)) =>
    if h : rPt m a M i j ∈ raySite b (b + 2 * m) a M then F ⟨_, h⟩ else 0)]
  refine Fintype.sum_of_injective e (fun p q h => Subtype.ext (by rw [← he p, ← he q, h])) _ _
    (fun q hq => dite_eq_right fun h => hq ⟨⟨_, h⟩, ?_⟩) fun p => ?_
  · have := he ⟨_, h⟩
    generalize e ⟨_, h⟩ = u at this ⊢
    dsimp only at this
    unfold rPt rL idxG at this
    rw [Prod.mk.injEq] at this
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · have : rPt m a M (e p).1 (e p).2 ∈ raySite b (b + 2 * m) a M := by rw [he]; exact p.2
    rw [dite_eq_left this]
    exact congrArg F (Subtype.ext (he p).symm)

lemma wt_pos {i j : ℕ}
    (h : rPt m a M i j ∈ raySite b (b + 2 * m) a M) : 0 < invWt m a M i j := raySq_pos h

/-- **The reduction to a preimage.** -/
theorem ray_inverse {κ : ℝ} {μ : ℝ}
    (H : ∀ ψ₀ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ₀ →
      ∃ ψ : Matrix (Fin (b + 1)) (Fin (a + 1)) ℝ, OnSrc m M ψ ∧ rayZ' b m a ψ = rayZ' b m a ψ₀ ∧
        ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), ψ i j ^ 2 / invWt m a M i j ≤
          κ * ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * rayZ' b m a ψ₀ i j ^ 2)
    (hμ : HasEigenvalue (toLin' (rayMatrix b (b + 2 * m) a M)) μ) (h0 : μ ≠ 0) :
    1 ≤ κ * μ ^ 2 := by
  have hM := ray_parity hμ
  set T := rayMatrix b (b + 2 * m) a M with hT
  have hTs : T.IsHermitian := rayMatrix_isHermitian _ _ _ _
  obtain ⟨x, hx0, hx, hxx⟩ := exists_class_vector (M := T)
    (col := fun p : raySite b (b + 2 * m) a M => decide ((p.1.1 + p.1.2) / 2 % 2 = 0))
    (fun p q h => linkKernel_eq_zero_of_colour 0 (by
      simp only [decide_eq_decide] at h; simp only [sub_zero]; omega)) hμ h0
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
    rw [hp, ray_mulVec hM x' ⟨i, hij.1⟩ ⟨j, hij.2⟩, ray_mulVec hM x ⟨i, hij.1⟩ ⟨j, hij.2⟩, hl, h2]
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
  have e5 : ∑ i : Fin (b + 1), ∑ j : Fin (a + 1), invWt m a M i j * rayZ' b m a (lift x) i j ^ 2 = T *ᵥ x ⬝ᵥ T *ᵥ x := by
    rw [← sum_sq_eq_dotProduct, sum_sites hM]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    split_ifs with h
    · rw [ray_mulVec hM x i j h, mul_pow, Real.sq_sqrt (wt_pos h).le]
    · rw [rayZ'_eq_zero_of_src hM hsrc i j fun hs =>
        h ((rPt_mem hM i j).2 ⟨⟨i.2, j.2⟩, hs.1, hs.2.1⟩)]; simp
  rw [e5, e1] at h3
  refine le_of_mul_le_mul_right ?_ hX
  have := e3.trans (e4.trans h3)
  linarith

end Inverse

end ThreeSpin
