/-
"Square-root growth for four outer spins of bounded diameter", linear algebra: the number of positive levels of a
symmetric matrix that joins two colours, when the first colour has a kernel; the levels do not depend on the order
of the outer spins.
-/
import SquareRootGrowth.GrowthCount
import VolumeGap.Permute

namespace SquareRootGrowth.Diam

open Matrix Finset VolumeGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- The kernel of `M` on the vectors of the colour `false`. -/
def srcKer (M : Matrix ι ι ℝ) (col : ι → Bool) : Submodule ℝ (ι → ℝ) where
  carrier := {x | (∀ i, col i = true → x i = 0) ∧ M *ᵥ x = 0}
  zero_mem' := ⟨fun _ _ => rfl, mulVec_zero _⟩
  add_mem' := fun {x y} hx hy => ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], by rw [mulVec_add, hx.2, hy.2, add_zero]⟩
  smul_mem' := fun r x hx => ⟨fun i hi => by simp [hx.1 i hi], by rw [mulVec_smul, hx.2, smul_zero]⟩

/-- **Levels from below, with a kernel.** `n + q` independent test vectors on the colour `false`, on whose span
`‖M x‖ ≤ C ‖x‖`, give `n` positive levels up to `C`, when `q` linear conditions make `M` injective on that colour. -/
theorem le_levelCount_ker (hM : M.IsHermitian) {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0)
    {q : ℕ} (L : (ι → ℝ) →ₗ[ℝ] (Fin q → ℝ))
    (hinj : ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → M *ᵥ x = 0 → L x = 0 → x = 0) {n : ℕ} {C : ℝ}
    (hC : 0 ≤ C) (X : Fin (n + q) → ι → ℝ) (hX : ∀ m i, col i = true → X m i = 0)
    (h : ∀ c : Fin (n + q) → ℝ, c ≠ 0 → (∑ m, c m • X m) ≠ 0 ∧
      M *ᵥ (∑ m, c m • X m) ⬝ᵥ M *ᵥ (∑ m, c m • X m) ≤ C ^ 2 * ((∑ m, c m • X m) ⬝ᵥ ∑ m, c m • X m)) :
    n ≤ levelCount M C := by
  classical
  unfold levelCount
  rw [dite_eq_left hM]
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv, hP, -⟩ := eigenbasis hM
  set P := univ.filter fun i => 0 < hM.eigenvalues i ∧ hM.eigenvalues i ≤ C with hPdef
  have hlt' : P.card < n := by convert hlt
  have hK : Module.finrank ℝ (srcKer M col) ≤ q := by
    have h1 : Function.Injective (L.comp (srcKer M col).subtype) := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      exact fun x hx => Subtype.ext (hinj x x.2.1 x.2.2 hx)
    simpa using LinearMap.finrank_le_finrank_of_injective h1
  let f : (Fin (n + q) → ℝ) →ₗ[ℝ] (P → ℝ) × (srcKer M col →ₗ[ℝ] ℝ) :=
    { toFun := fun c => (fun k => v k ⬝ᵥ ∑ m, c m • X m,
        { toFun := fun y => (y : ι → ℝ) ⬝ᵥ ∑ m, c m • X m
          map_add' := fun y z => by simp [add_dotProduct]
          map_smul' := fun r y => by simp [smul_dotProduct] })
      map_add' := fun c d => by
        ext k
        · simp only [Pi.add_apply, add_smul, sum_add_distrib, dotProduct_add, Prod.fst_add]
        · simp only [Pi.add_apply, add_smul, sum_add_distrib, dotProduct_add, Prod.snd_add, LinearMap.coe_mk,
            AddHom.coe_mk, LinearMap.add_apply]
      map_smul' := fun r c => by
        ext k
        · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, dotProduct_smul, RingHom.id_apply, Prod.smul_fst]
        · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, dotProduct_smul, RingHom.id_apply,
            Prod.smul_snd, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply] }
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod, Subspace.dual_finrank_eq]
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, Fintype.card_fin]
    omega)
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  obtain ⟨hx0, hx⟩ := h c hc0
  set x := ∑ m, c m • X m with hxdef
  have hxs : ∀ i, col i = true → x i = 0 := fun i hi => by
    rw [hxdef, Finset.sum_apply]
    exact sum_eq_zero fun m _ => by rw [Pi.smul_apply, hX m i hi, smul_zero]
  have hfc : f c = 0 := hc
  have hp : ∀ k, 0 < hM.eigenvalues k → hM.eigenvalues k ≤ C → v k ⬝ᵥ x = 0 := fun k h1 h2 =>
    congrFun (congrArg Prod.fst hfc) ⟨k, by rw [hPdef, mem_filter]; exact ⟨mem_univ _, h1, h2⟩⟩
  have hz : ∀ y ∈ srcKer M col, y ⬝ᵥ x = 0 := fun y hy =>
    LinearMap.congr_fun (congrArg Prod.snd hfc) ⟨y, hy⟩
  have hall : ∀ k, |hM.eigenvalues k| ≤ C → v k ⬝ᵥ x = 0 := by
    intro k hk
    have hfx : flip col (v k) ⬝ᵥ x = v k ⬝ᵥ x := by
      refine sum_congr rfl fun i _ => ?_
      unfold flip
      split_ifs with hi
      · rw [hxs i hi]; ring
      · rfl
    have hfe : M *ᵥ flip col (v k) = (-hM.eigenvalues k) • flip col (v k) := by
      rw [mulVec_flip hcol, hv]
      funext i; unfold flip; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
    rcases lt_trichotomy (hM.eigenvalues k) 0 with hs | hs | hs
    · rw [← hfx, hP]
      refine sum_eq_zero fun j _ => ?_
      by_cases hj : hM.eigenvalues j = -hM.eigenvalues k
      · rw [hp j (by linarith) (by rw [hj]; exact (neg_le_abs _).trans hk), mul_zero]
      · rw [eigen_orth hM (hv j) hfe hj, zero_mul]
    · have h1 : M *ᵥ (v k + flip col (v k)) = 0 := by rw [mulVec_add, hfe, hv, hs]; simp
      have h3 := hz _ ⟨fun i hi => by simp [flip, hi], h1⟩
      rw [add_dotProduct, hfx] at h3
      linarith
    · exact hp k hs ((le_abs_self _).trans hk)
  have h1 : M *ᵥ x ⬝ᵥ M *ᵥ x = ∑ k, hM.eigenvalues k ^ 2 * (v k ⬝ᵥ x) ^ 2 := by
    rw [hP]
    refine sum_congr rfl fun k _ => ?_
    rw [dotProduct_mulVec_symm hM, hv, smul_dotProduct, smul_eq_mul]; ring
  have h2 : x ⬝ᵥ x = ∑ k, (v k ⬝ᵥ x) ^ 2 := by rw [hP]; exact sum_congr rfl fun k _ => by ring
  have h3 := dotProduct_self_pos hx0
  obtain ⟨k, -, hk⟩ : ∃ k ∈ univ, 0 < (v k ⬝ᵥ x) ^ 2 := by
    by_contra hcon
    push Not at hcon
    rw [h2] at h3
    exact absurd h3 (not_lt.2 (sum_nonpos hcon))
  rw [h1, h2, mul_sum] at hx
  refine absurd hx (not_le.2 (sum_lt_sum (fun j _ => ?_) ⟨k, mem_univ _, ?_⟩))
  · by_cases hj : |hM.eigenvalues j| ≤ C
    · rw [hall j hj]; simp
    · exact mul_le_mul_of_nonneg_right (by
        rw [← sq_abs (hM.eigenvalues j)]; exact pow_le_pow_left₀ hC (not_le.1 hj).le 2) (sq_nonneg _)
  · have hj : ¬ |hM.eigenvalues k| ≤ C := fun h => by rw [hall k h] at hk; simp at hk
    refine mul_lt_mul_of_pos_right ?_ hk
    rw [← sq_abs (hM.eigenvalues k)]
    exact pow_lt_pow_left₀ (not_le.1 hj) hC two_ne_zero

/-- The number of levels is a function of the characteristic polynomial. -/
lemma levelCount_eq_roots (hM : M.IsHermitian) (x : ℝ) :
    levelCount M x = (M.charpoly.roots.filter fun t => 0 < t ∧ t ≤ x).card := by
  classical
  have h := hM.roots_charpoly_eq_eigenvalues
  unfold levelCount
  rw [dite_eq_left hM, h, Multiset.filter_map, Multiset.card_map]
  rfl

/-- The levels do not depend on the order of the four outer spins. -/
theorem levelCount_perm (S : ℕ) (a : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)) (x : ℝ) :
    levelCount (gridMatrix 2 2 S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3))) x =
      levelCount (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) x := by
  rw [levelCount_eq_roots gridMatrix_isHermitian, levelCount_eq_roots gridMatrix_isHermitian,
    charpoly_perm_aux 2 S σ a]

lemma ne_zero_of_levelCount {x : ℝ} (h : 0 < levelCount M x) : M ≠ 0 := by
  rintro rfl
  rw [levelCount_eq_roots isHermitian_zero, Matrix.charpoly_zero] at h
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.1 h
  obtain ⟨h1, h2, -⟩ := Multiset.mem_filter.1 ht
  have h3 : t ^ Fintype.card ι = 0 := by simpa using (Polynomial.mem_roots'.1 h1).2
  exact h2.ne' ((pow_eq_zero_iff fun h0 => by simp [h0] at h3).1 h3)

end SquareRootGrowth.Diam
