/-
Helper for Section 7 of "The Cost of Lower Degrees in the Five-Spin Problem" (Theorem 1.1): interpolation.
In place of the three-lines inequality: the norm of `p H p` (`p` a positive diagonal) is the square root of
an eigenvalue of `p² Hᵀ p² H`, hence at most the square root of the norm of the latter.
-/
import Mathlib

namespace LowerDegrees

open Matrix Finset

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- A matrix and its transpose have the same bound. -/
theorem spin_transpose (M : Matrix ι κ ℝ) {c : ℝ}
    (h : ∀ f : κ → ℝ, ∑ i, (M *ᵥ f) i ^ 2 ≤ c ^ 2 * ∑ j, f j ^ 2) (g : ι → ℝ) :
    ∑ j, (Mᵀ *ᵥ g) j ^ 2 ≤ c ^ 2 * ∑ i, g i ^ 2 := by
  set u := Mᵀ *ᵥ g with hu
  set X := ∑ j, u j ^ 2 with hX
  have hX0 : 0 ≤ X := by positivity
  have hG0 : 0 ≤ ∑ i, g i ^ 2 := by positivity
  have e : X = ∑ i, g i * (M *ᵥ u) i := by
    have h1 : u ⬝ᵥ u = g ⬝ᵥ (M *ᵥ u) := by
      rw [dotProduct_mulVec g M u, ← mulVec_transpose]
    calc X = u ⬝ᵥ u := by simp only [hX, dotProduct, sq]
      _ = _ := h1
  have cs := sum_mul_sq_le_sq_mul_sq univ g (M *ᵥ u)
  rw [← e] at cs
  have h2 := h u
  have key : X * X ≤ X * (c ^ 2 * ∑ i, g i ^ 2) := by
    calc X * X = X ^ 2 := by ring
      _ ≤ _ := cs
      _ ≤ (∑ i, g i ^ 2) * (c ^ 2 * X) := mul_le_mul_of_nonneg_left h2 hG0
      _ = _ := by ring
  rcases hX0.eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · exact le_of_mul_le_mul_left key h0

theorem spin_interp [DecidableEq ι] (H : Matrix ι ι ℝ) {p : ι → ℝ} (hp : ∀ i, 0 < p i) {l : ℝ} (hl : 0 ≤ l)
    (h : ∀ f : ι → ℝ, ∑ i, (p i ^ 2 * (Hᵀ *ᵥ fun k => p k ^ 2 * (H *ᵥ f) k) i) ^ 2 ≤ l ^ 2 * ∑ i, f i ^ 2)
    (f : ι → ℝ) : ∑ i, (p i * (H *ᵥ fun k => p k * f k) i) ^ 2 ≤ l * ∑ i, f i ^ 2 := by
  have hd : ∀ v : ι → ℝ, diagonal p *ᵥ v = fun k => p k * v k := fun v => by
    funext k; rw [mulVec_diagonal]
  set T : Matrix ι ι ℝ := diagonal p * H * diagonal p with hT
  have hTv : ∀ v, T *ᵥ v = fun i => p i * (H *ᵥ fun k => p k * v k) i := fun v => by
    rw [hT, ← mulVec_mulVec, ← mulVec_mulVec, hd, hd]
  have hTt : ∀ v, Tᵀ *ᵥ v = fun i => p i * (Hᵀ *ᵥ fun k => p k * v k) i := fun v => by
    rw [hT, transpose_mul, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, hd, hd]
  set A : Matrix ι ι ℝ := l • (1 : Matrix ι ι ℝ) - Tᵀ * T with hA
  have hAh : A.IsHermitian := by
    have : (Tᵀ * T).IsHermitian := by
      rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
    refine IsHermitian.sub ?_ this
    rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, transpose_smul, transpose_one]
  have hpos : A.PosSemidef := by
    rw [hAh.posSemidef_iff_eigenvalues_nonneg]
    intro i
    change 0 ≤ hAh.eigenvalues i
    set e := hAh.eigenvalues i
    set v : ι → ℝ := ⇑(hAh.eigenvectorBasis i) with hv
    have h1 : A *ᵥ v = e • v := hAh.mulVec_eigenvectorBasis i
    have hv0 : v ≠ 0 := fun h0 => by
      have := hAh.eigenvectorBasis.orthonormal.ne_zero i
      exact this (by ext k; exact congrFun h0 k)
    have h2 : Tᵀ *ᵥ (T *ᵥ v) = (l - e) • v := by
      rw [hA, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec] at h1
      rw [sub_smul, ← h1]; abel
    -- the vector `u = p v`
    set u : ι → ℝ := fun k => p k * v k with hu
    have h3 : ∀ i, p i ^ 2 * (Hᵀ *ᵥ fun k => p k ^ 2 * (H *ᵥ u) k) i = (l - e) * u i := fun i => by
      have := congrFun h2 i
      rw [hTt, hTv] at this
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [hu]
      dsimp only
      calc _ = p i * (p i * (Hᵀ *ᵥ fun k => p k * (p k * (H *ᵥ fun k => p k * v k) k)) i) := by
            have : (fun k => p k ^ 2 * (H *ᵥ fun k => p k * v k) k) =
              fun k => p k * (p k * (H *ᵥ fun k => p k * v k) k) := by funext k; ring
            rw [this]; ring
        _ = _ := by rw [this]; ring
    have h4 := h u
    simp only [h3, mul_pow] at h4
    rw [← mul_sum] at h4
    have hup : 0 < ∑ i, u i ^ 2 := by
      obtain ⟨k, hk⟩ := Function.ne_iff.1 hv0
      refine sum_pos' (fun _ _ => sq_nonneg _) ⟨k, mem_univ k, ?_⟩
      exact pow_pos_of_ne_zero (mul_ne_zero (hp k).ne' hk)
    have h5 := le_of_mul_le_mul_right h4 hup
    have h6 := abs_le_of_sq_le_sq h5 hl
    linarith [(abs_le.1 h6).2]
  have h7 := hpos.dotProduct_mulVec_nonneg f
  rw [hA, sub_mulVec, smul_mulVec, one_mulVec, ← mulVec_mulVec, dotProduct_sub, star_trivial,
    dotProduct_smul, dotProduct_mulVec, vecMul_transpose, hTv] at h7
  simp only [dotProduct, smul_eq_mul, ← sq] at h7
  linarith
where
  pow_pos_of_ne_zero {x : ℝ} (h : x ≠ 0) : 0 < x ^ 2 := by positivity

/-- **The interpolation used for (7.10).** The three bounds give the one with `W^{-1/8}` on both sides. -/
theorem spin_interp_three [DecidableEq ι] (H : Matrix ι ι ℝ) {W : ι → ℝ} (hW : ∀ i, 0 < W i) {A β : ℝ}
    (hA : 0 ≤ A) (hβ : 0 ≤ β) (h0 : ∀ f : ι → ℝ, ∑ i, (H *ᵥ f) i ^ 2 ≤ A ^ 2 * ∑ i, f i ^ 2)
    (h1 : ∀ f : ι → ℝ, ∑ i, (H *ᵥ f) i ^ 2 / W i ≤ β ^ 2 * ∑ i, f i ^ 2)
    (h2 : ∀ f : ι → ℝ, ∑ i, (H *ᵥ f) i ^ 2 ≤ β ^ 2 * ∑ i, W i * f i ^ 2) (f : ι → ℝ) :
    ∑ i, (H *ᵥ f) i ^ 2 / √√(W i) ≤ A * β * ∑ i, √√(W i) * f i ^ 2 := by
  have hd : ∀ (q v : ι → ℝ), diagonal q *ᵥ v = fun k => q k * v k := fun q v => by
    funext k; rw [mulVec_diagonal]
  set p : ι → ℝ := fun i => 1 / √√(W i) with hp
  have hp0 : ∀ i, 0 < p i := fun i => by
    have := hW i; rw [hp]; dsimp only; positivity
  have hp4 : ∀ i, (p i ^ 2) ^ 2 * W i = 1 := fun i => by
    have := hW i
    rw [hp]; dsimp only
    rw [div_pow, one_pow, Real.sq_sqrt (Real.sqrt_nonneg _), div_pow, one_pow, Real.sq_sqrt this.le]
    field_simp
  -- the first step
  have s1 : ∀ f : ι → ℝ, ∑ i, (p i * (H *ᵥ fun k => p k * f k) i) ^ 2 ≤ β ^ 2 * ∑ i, f i ^ 2 := by
    refine spin_interp H hp0 (sq_nonneg β) fun f => ?_
    have t := spin_transpose (H * diagonal fun i => p i ^ 2) (fun f => by
      rw [← mulVec_mulVec, hd]
      refine (h2 _).trans (le_of_eq ?_)
      congr 1
      refine sum_congr rfl fun i _ => ?_
      linear_combination f i ^ 2 * hp4 i) (fun k => p k ^ 2 * (H *ᵥ f) k)
    rw [transpose_mul, diagonal_transpose, ← mulVec_mulVec, hd] at t
    refine t.trans ?_
    calc _ ≤ β ^ 2 * (β ^ 2 * ∑ i, f i ^ 2) := by
          refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (h1 f)) (sq_nonneg _)
          refine sum_congr rfl fun i _ => ?_
          rw [eq_div_iff (hW i).ne']
          linear_combination (H *ᵥ f) i ^ 2 * hp4 i
      _ = _ := by ring
  -- the second step
  set q : ι → ℝ := fun i => √(p i) with hq
  have hq0 : ∀ i, 0 < q i := fun i => Real.sqrt_pos.2 (hp0 i)
  have hq2 : ∀ i, q i ^ 2 = p i := fun i => Real.sq_sqrt (hp0 i).le
  have s2 : ∀ f : ι → ℝ, ∑ i, (q i * (H *ᵥ fun k => q k * f k) i) ^ 2 ≤ A * β * ∑ i, f i ^ 2 := by
    refine spin_interp H hq0 (mul_nonneg hA hβ) fun f => ?_
    have t := spin_transpose (diagonal p * H * diagonal p) (fun f => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hd, hd]; exact s1 f) (H *ᵥ f)
    rw [transpose_mul, transpose_mul, diagonal_transpose, ← Matrix.mul_assoc, ← mulVec_mulVec,
      ← mulVec_mulVec, hd, hd] at t
    simp only [hq2]
    refine t.trans ((mul_le_mul_of_nonneg_left (h0 f) (sq_nonneg _)).trans (le_of_eq (by ring)))
  have := s2 fun i => f i / q i
  have e : (fun k => q k * (f k / q k)) = f := by
    funext k; have := hq0 k; field_simp
  rw [e] at this
  refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_pow, hq2, hp]; ring
  · congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [div_pow, hq2, hp]; field_simp

end LowerDegrees
