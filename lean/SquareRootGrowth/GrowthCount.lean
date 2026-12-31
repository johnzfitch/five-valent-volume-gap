/-
"Square-root growth on the half-step family", linear algebra: the number of positive levels of a symmetric matrix
that joins two colours, from below by test vectors on one colour and from above by linear conditions.
-/
import SquareRootGrowth.Defs

namespace SquareRootGrowth

open Matrix Finset VolumeGap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}

/-- The spectral theorem in coordinates, for the eigenvalues of Mathlib. -/
lemma eigenbasis (hM : M.IsHermitian) :
    ∃ v : ι → ι → ℝ, (∀ k, M *ᵥ v k = hM.eigenvalues k • v k) ∧
      (∀ x y : ι → ℝ, x ⬝ᵥ y = ∑ k, (v k ⬝ᵥ x) * (v k ⬝ᵥ y)) ∧
      ∀ j k, v j ⬝ᵥ v k = if j = k then 1 else 0 := by
  refine ⟨fun k => ⇑(hM.eigenvectorBasis k), hM.mulVec_eigenvectorBasis, fun x y => ?_, fun j k => ?_⟩
  · have h := hM.eigenvectorBasis.sum_inner_mul_inner (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm, ← h]
    exact sum_congr rfl fun k _ => by rw [dotProduct_comm y]
  · have h := orthonormal_iff_ite.1 hM.eigenvectorBasis.orthonormal j k
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [dotProduct_comm]; exact h

/-- The change of sign on the colour `true`. -/
def flip (col : ι → Bool) (x : ι → ℝ) : ι → ℝ := fun i => if col i = true then -x i else x i

lemma mulVec_flip {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) (x : ι → ℝ) :
    M *ᵥ flip col x = -flip col (M *ᵥ x) := by
  funext i
  simp only [mulVec, dotProduct, flip, Pi.neg_apply]
  rw [show -(if col i = true then -∑ j, M i j * x j else ∑ j, M i j * x j) =
    ∑ j, M i j * (if col i = true then x j else -x j) by split_ifs <;> simp]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : col i = col j
  · rw [hcol i j h]; ring
  · cases h1 : col i <;> cases h2 : col j <;> simp_all

lemma eigen_orth (hM : M.IsHermitian) {x y : ι → ℝ} {s t : ℝ} (hx : M *ᵥ x = s • x)
    (hy : M *ᵥ y = t • y) (h : s ≠ t) : x ⬝ᵥ y = 0 := by
  have h1 := dotProduct_mulVec_symm hM x y
  rw [hx, hy, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at h1
  have h2 : (t - s) * (x ⬝ᵥ y) = 0 := by linarith
  exact (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 h.symm)

/-- **Levels from below.** `n` independent test vectors on the colour `false`, on whose span `‖M x‖ ≤ C ‖x‖`,
give `n` positive levels up to `C`, when `M` is injective on that colour. -/
theorem le_levelCount (hM : M.IsHermitian) {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0)
    (hinj : ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → M *ᵥ x = 0 → x = 0) {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (X : Fin n → ι → ℝ) (hX : ∀ m i, col i = true → X m i = 0)
    (h : ∀ c : Fin n → ℝ, c ≠ 0 → (∑ m, c m • X m) ≠ 0 ∧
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
  let f : (Fin n → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun c k => v k ⬝ᵥ ∑ m, c m • X m
      map_add' := fun c d => by
        funext k; simp only [Pi.add_apply, add_smul, sum_add_distrib, dotProduct_add]
      map_smul' := fun r c => by
        funext k
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← smul_sum, dotProduct_smul, RingHom.id_apply] }
  have hker : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt')
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  obtain ⟨hx0, hx⟩ := h c hc0
  set x := ∑ m, c m • X m with hxdef
  have hxs : ∀ i, col i = true → x i = 0 := fun i hi => by
    rw [hxdef, Finset.sum_apply]
    exact sum_eq_zero fun m _ => by simp [hX m i hi]
  have hp : ∀ k, 0 < hM.eigenvalues k → hM.eigenvalues k ≤ C → v k ⬝ᵥ x = 0 := fun k h1 h2 =>
    congrFun (LinearMap.mem_ker.1 hc) ⟨k, mem_filter.2 ⟨mem_univ _, h1, h2⟩⟩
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
      have h2 := hinj _ (fun i hi => by simp [flip, hi]) h1
      have h3 : (v k + flip col (v k)) ⬝ᵥ x = 0 := by rw [h2, zero_dotProduct]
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

/-- **Levels from above.** If `‖M x‖ > C ‖x‖` for the vectors `x ≠ 0` on the colour `false` that satisfy `N` linear
conditions, then at most `N` positive levels are up to `C`. -/
theorem levelCount_le {col : ι → Bool} (hcol : ∀ i j, col i = col j → M i j = 0) {N : ℕ} {C : ℝ}
    (L : (ι → ℝ) →ₗ[ℝ] (Fin N → ℝ))
    (h : ∀ x : ι → ℝ, (∀ i, col i = true → x i = 0) → x ≠ 0 → L x = 0 →
      C ^ 2 * (x ⬝ᵥ x) < M *ᵥ x ⬝ᵥ M *ᵥ x) : levelCount M C ≤ N := by
  classical
  unfold levelCount
  split_ifs with hM
  swap
  · exact Nat.zero_le _
  by_contra hlt
  push Not at hlt
  obtain ⟨v, hv, -, ho⟩ := eigenbasis hM
  set P := univ.filter fun i => 0 < hM.eigenvalues i ∧ hM.eigenvalues i ≤ C with hPdef
  have hlt' : N < P.card := by convert hlt
  have hfe : ∀ k, M *ᵥ flip col (v k) = (-hM.eigenvalues k) • flip col (v k) := fun k => by
    rw [mulVec_flip hcol, hv]
    funext i; unfold flip; simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring
  have hff : ∀ x y : ι → ℝ, flip col x ⬝ᵥ flip col y = x ⬝ᵥ y := fun x y => by
    refine sum_congr rfl fun i _ => ?_
    unfold flip; split_ifs <;> ring
  -- the parts on the two colours
  let s : ι → ι → ℝ := fun k => v k + flip col (v k)
  let t : ι → ι → ℝ := fun k => v k - flip col (v k)
  have hMs : ∀ k, M *ᵥ s k = hM.eigenvalues k • t k := fun k => by
    simp only [s, t]; rw [mulVec_add, hfe, hv, smul_sub, neg_smul, sub_eq_add_neg]
  have hvf : ∀ j ∈ P, ∀ k ∈ P, v j ⬝ᵥ flip col (v k) = 0 := fun j hj k hk =>
    eigen_orth hM (hv j) (hfe k) (by have := (mem_filter.1 hj).2.1; have := (mem_filter.1 hk).2.1; linarith)
  have hss : ∀ j ∈ P, ∀ k ∈ P, s j ⬝ᵥ s k = if j = k then 2 else 0 := fun j hj k hk => by
    simp only [s]
    rw [add_dotProduct, dotProduct_add, dotProduct_add, hff, hvf j hj k hk, dotProduct_comm (flip col _),
      hvf k hk j hj, ho]
    split_ifs <;> norm_num
  have htt : ∀ j ∈ P, ∀ k ∈ P, t j ⬝ᵥ t k = if j = k then 2 else 0 := fun j hj k hk => by
    simp only [t]
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hff, hvf j hj k hk, dotProduct_comm (flip col _),
      hvf k hk j hj, ho]
    split_ifs <;> norm_num
  let g : (P → ℝ) →ₗ[ℝ] (ι → ℝ) := ∑ k : P, (LinearMap.proj k : (P → ℝ) →ₗ[ℝ] ℝ).smulRight (s k)
  have hg : ∀ c, g c = ∑ k : P, c k • s k := fun c => by simp [g]
  have hker : LinearMap.ker (L ∘ₗ g) ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hlt')
  obtain ⟨c, hc, hc0⟩ := (Submodule.ne_bot_iff _).1 hker
  have hsum : ∀ (e : P → ℝ) (r : ι → ι → ℝ), (∀ j ∈ P, ∀ k ∈ P, r j ⬝ᵥ r k = if j = k then 2 else 0) →
      (∑ k : P, e k • r k) ⬝ᵥ (∑ k : P, e k • r k) = ∑ k : P, 2 * e k ^ 2 := fun e r hr => by
    rw [sum_dotProduct]
    refine sum_congr rfl fun j _ => ?_
    rw [dotProduct_sum, sum_eq_single j]
    · rw [smul_dotProduct, dotProduct_smul, hr j j.2 j j.2, ite_eq_left rfl]; simp only [smul_eq_mul]; ring
    · intro k _ hk
      rw [smul_dotProduct, dotProduct_smul, hr j j.2 k k.2, ite_eq_right fun h => hk (Subtype.ext h.symm)]; simp
    · exact fun h => absurd (mem_univ _) h
  have hxx := hsum c s hss
  have hMx : M *ᵥ (∑ k : P, c k • s k) = ∑ k : P, (c k * hM.eigenvalues k) • t k := by
    rw [Matrix.mulVec_sum]
    exact sum_congr rfl fun k _ => by rw [mulVec_smul, hMs, smul_smul]
  have hx0 : g c ≠ 0 := fun h0 => by
    rw [← hg, h0, zero_dotProduct] at hxx
    refine hc0 (funext fun k => ?_)
    have := (sum_eq_zero_iff_of_nonneg fun k _ => by positivity).1 hxx.symm k (mem_univ _)
    simpa using this
  have := h (g c) (fun i hi => ?_) hx0 hc
  · rw [hg, hMx, hxx, hsum _ t htt, mul_sum] at this
    refine absurd this (not_lt.2 (sum_le_sum fun k _ => ?_))
    have h1 := (mem_filter.1 k.2).2
    have h2 : hM.eigenvalues k ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ h1.1.le h1.2 2
    nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (c k))]
  · rw [hg, Finset.sum_apply]
    exact sum_eq_zero fun k _ => by simp [s, flip, hi]

end SquareRootGrowth
