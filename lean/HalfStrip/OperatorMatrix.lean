/-
Linear algebra for the levels of a symmetric matrix that joins two colours: `n` levels up to `C` are the same as a subspace of dimension
`dim ker + n` on one colour on which `‖M x‖ ≤ C ‖x‖`.
-/
import SquareRootGrowth.DiamCount

namespace HalfStrip.Op

open Matrix Finset SquareRootGrowth SquareRootGrowth.Diam VolumeGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- The vectors that vanish on the colour `true`. -/
def srcVec (col : ι → Bool) : Submodule ℝ (ι → ℝ) where
  carrier := {x | ∀ i, col i = true → x i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
  smul_mem' := fun r x hx i hi => by simp [hx i hi]

omit [Fintype ι] [DecidableEq ι] in
lemma mem_srcVec {col : ι → Bool} {x : ι → ℝ} : x ∈ srcVec col ↔ ∀ i, col i = true → x i = 0 := Iff.rfl

omit [DecidableEq ι] in
lemma mem_srcKer {col : ι → Bool} {x : ι → ℝ} : x ∈ srcKer M col ↔ x ∈ srcVec col ∧ M *ᵥ x = 0 := Iff.rfl

/-- From a subspace to levels. -/
theorem le_levelCount_of_subspace (hM : M.IsHermitian) {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) {W : Submodule ℝ (ι → ℝ)} (hW : W ≤ srcVec col) (hd : Module.finrank ℝ W = Module.finrank ℝ (srcKer M col) + n)
    (hb : ∀ x ∈ W, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ C ^ 2 * (x ⬝ᵥ x)) : n ≤ levelCount M C := by
  set q := Module.finrank ℝ (srcKer M col)
  let b := Module.finBasis ℝ (srcKer M col)
  let L : (ι → ℝ) →ₗ[ℝ] (Fin q → ℝ) := LinearMap.pi fun k => dotProductBilin ℝ ℝ (b k : ι → ℝ)
  have hL : ∀ x k, L x k = (b k : ι → ℝ) ⬝ᵥ x := fun x k => rfl
  let e := Module.finBasisOfFinrankEq ℝ W (hd.trans (add_comm q n))
  refine le_levelCount_ker hM hcol L (fun x h1 h2 h3 => ?_) hC (fun m => (e m : ι → ℝ)) (fun m => hW (e m).2) fun c hc => ?_
  · have h4 : ((⟨x, h1, h2⟩ : srcKer M col) : ι → ℝ) ⬝ᵥ x = 0 := by
      rw [← b.sum_repr ⟨x, h1, h2⟩]
      simp only [Submodule.coe_sum, Submodule.coe_smul, sum_dotProduct, smul_dotProduct]
      exact sum_eq_zero fun k _ => by rw [← hL, h3]; simp
    exact dotProduct_self_eq_zero.1 h4
  · have h1 : (∑ m, c m • (e m : ι → ℝ)) = ((∑ m, c m • e m : W) : ι → ℝ) := by simp
    rw [h1]
    refine ⟨fun h => hc ?_, hb _ (Subtype.mem _)⟩
    have h2 : ∑ m, c m • e m = 0 := Subtype.ext h
    exact funext (Fintype.linearIndependent_iff.1 e.linearIndependent c h2)

/-- From levels to a subspace. -/
theorem exists_subspace_of_le_levelCount {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) (hM : M.IsHermitian) {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (hn : n ≤ levelCount M C) : ∃ W ≤ srcVec col, Module.finrank ℝ (srcKer M col) + n ≤ Module.finrank ℝ W ∧
      ∀ x ∈ W, M *ᵥ x ⬝ᵥ M *ᵥ x ≤ C ^ 2 * (x ⬝ᵥ x) := by
  classical
  unfold levelCount at hn
  rw [dite_eq_left hM] at hn
  obtain ⟨v, hv, hP, ho⟩ := eigenbasis hM
  set P := univ.filter fun i => 0 < hM.eigenvalues i ∧ hM.eigenvalues i ≤ C with hPdef
  have hn' : n ≤ P.card := by convert hn
  have hfe : ∀ k, M *ᵥ flip col (v k) = (-hM.eigenvalues k) • flip col (v k) := fun k => by
    rw [mulVec_flip hcol, hv]
    funext i; unfold SquareRootGrowth.flip; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  let s : ι → ι → ℝ := fun k => v k + flip col (v k)
  let t : ι → ι → ℝ := fun k => v k - flip col (v k)
  have hs : ∀ k, s k ∈ srcVec col := fun k i hi => by simp [s, SquareRootGrowth.flip, hi]
  have hMs : ∀ k, M *ᵥ s k = hM.eigenvalues k • t k := fun k => by
    simp only [s, t]; rw [mulVec_add, hfe, hv, smul_sub, neg_smul, sub_eq_add_neg]
  have hvf : ∀ j ∈ P, ∀ k ∈ P, v j ⬝ᵥ flip col (v k) = 0 := fun j hj k hk =>
    eigen_orth hM (hv j) (hfe k) (by have := (mem_filter.1 hj).2.1; have := (mem_filter.1 hk).2.1; linarith)
  -- the vectors without large eigenvalues
  let W : Submodule ℝ (ι → ℝ) := srcVec col ⊓ ⨅ k : {k // C < |hM.eigenvalues k|}, LinearMap.ker (dotProductBilin ℝ ℝ (v k) : (ι → ℝ) →ₗ[ℝ] ℝ)
  have hWm : ∀ x, x ∈ W ↔ x ∈ srcVec col ∧ ∀ k, C < |hM.eigenvalues k| → v k ⬝ᵥ x = 0 := fun x => by
    simp only [W, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, Subtype.forall]; rfl
  refine ⟨W, inf_le_left, ?_, fun x hx => ?_⟩
  · have h1 : ∀ y ∈ srcKer M col, y ∈ W := fun y hy => (hWm y).2 ⟨hy.1, fun k hk => by
      have h2 := eigen_orth hM (hv k) (show M *ᵥ y = (0 : ℝ) • y by rw [hy.2, zero_smul])
        (fun h => by rw [h, abs_zero] at hk; linarith)
      exact h2⟩
    have h2 : ∀ k ∈ P, s k ∈ W := fun k hk => (hWm _).2 ⟨hs k, fun j hj => by
      obtain ⟨-, h3, h4⟩ := mem_filter.1 hk
      have a1 : hM.eigenvalues j ≠ hM.eigenvalues k := fun h => by rw [h, abs_of_pos h3] at hj; linarith
      have a2 : hM.eigenvalues j ≠ -hM.eigenvalues k := fun h => by rw [h, abs_neg, abs_of_pos h3] at hj; linarith
      simp only [s]
      rw [dotProduct_add, eigen_orth hM (hv j) (hv k) a1, eigen_orth hM (hv j) (hfe k) a2, add_zero]⟩
    let g : (srcKer M col × (P → ℝ)) →ₗ[ℝ] W :=
      LinearMap.coprod (Submodule.inclusion h1) (Fintype.linearCombination ℝ fun k : P => (⟨s k, h2 k k.2⟩ : W))
    have hg : ∀ z, (g z : ι → ℝ) = z.1 + ∑ k : P, z.2 k • s k := fun z => by
      simp [g, Fintype.linearCombination_apply]
    have hinj : Function.Injective g := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      rintro ⟨y, c⟩ hz
      have h3 : (y : ι → ℝ) + ∑ k : P, c k • s k = 0 := by rw [← hg ⟨y, c⟩, LinearMap.mem_ker.1 hz]; rfl
      have h4 : M *ᵥ (∑ k : P, c k • s k) = 0 := by
        have := congrArg (M *ᵥ ·) h3
        simpa [mulVec_add, y.2.2] using this
      have hc : c = 0 := by
        funext j
        have h5 : v j ⬝ᵥ M *ᵥ (∑ k : P, c k • s k) = c j * hM.eigenvalues j := by
          rw [Matrix.mulVec_sum, dotProduct_sum, sum_eq_single j]
          · rw [mulVec_smul, hMs, dotProduct_smul, dotProduct_smul]
            simp only [t]
            rw [dotProduct_sub, hvf j j.2 j j.2, ho]; simp
          · intro k _ hk
            rw [mulVec_smul, hMs, dotProduct_smul, dotProduct_smul]
            simp only [t]
            rw [dotProduct_sub, hvf j j.2 k k.2, ho, ite_eq_right fun h => hk (Subtype.ext h.symm)]; simp
          · exact fun h => absurd (mem_univ _) h
        rw [h4, dotProduct_zero] at h5
        exact (mul_eq_zero.1 h5.symm).resolve_right (mem_filter.1 j.2).2.1.ne'
      subst hc
      have h6 : (y : ι → ℝ) = 0 := by simpa using h3
      exact Prod.ext (Subtype.ext h6) rfl
    have h7 := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_prod, Module.finrank_fintype_fun_eq_card, Fintype.card_coe] at h7
    omega
  · have hx' := ((hWm x).1 hx).2
    have h1 : M *ᵥ x ⬝ᵥ M *ᵥ x = ∑ k, hM.eigenvalues k ^ 2 * (v k ⬝ᵥ x) ^ 2 := by
      rw [hP]
      refine sum_congr rfl fun k _ => ?_
      rw [dotProduct_mulVec_symm hM, hv, smul_dotProduct, smul_eq_mul]; ring
    have h2 : x ⬝ᵥ x = ∑ k, (v k ⬝ᵥ x) ^ 2 := by rw [hP]; exact sum_congr rfl fun k _ => by ring
    rw [h1, h2, mul_sum]
    refine sum_le_sum fun k _ => ?_
    by_cases hk : C < |hM.eigenvalues k|
    · rw [hx' k hk]; simp
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hk) 2

/-- A gap of the matrix bounds the levels. -/
theorem exists_level_le {x : ℝ} {i : ℕ} (hi : i < levelCount M x) {g : ℝ} (hg : VolumeGap.GapAtLeast M g) : g ≤ x := by
  classical
  unfold levelCount at hi
  split_ifs at hi with hM
  swap
  · omega
  obtain ⟨k, hk⟩ := card_pos.1 (Nat.zero_lt_of_lt hi)
  obtain ⟨-, h1, h2⟩ := mem_filter.1 hk
  obtain ⟨v, hv, -, ho⟩ := eigenbasis hM
  have hk' := hg _ ((VolumeGap.hasEigenvalue_iff_mulVec).2 ⟨v k, fun h => by simpa [h] using ho k k, hv k⟩) h1.ne'
  rw [abs_of_pos h1] at hk'
  exact hk'.trans h2

end HalfStrip.Op
