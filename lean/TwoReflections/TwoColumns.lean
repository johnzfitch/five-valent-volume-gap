/-
"Two Reflections at Fixed Common Spin" (`uniform_gap/growth/patterns/every-common-spin/reflections.tex`), Appendix A:
the least level at the outer spins `1/2, 1, 1, J + 1/2` and `1/2, 1, 1, J - 1/2`, for every common spin `J = S / 2`.
-/
import TwoReflections.TwoColumnsPlus
import TwoReflections.TwoColumnsStar
import VolumeGap.SharpSlopeFamily
import VolumeGap.OperatorGrid

namespace TwoReflections

open VolumeGap

/-! ### FROZEN definition -/

/-- The formula of Appendix A for the square of the least positive level of `8T`. -/
noncomputable def twoColumnSq (d : ℝ) : ℝ :=
  40 * d ^ 2 - 32 * d - 152 - 8 * |3 * d + 5| * √((d - 2) ^ 2 + (d - 3) ^ 2)

/-! ### From the nonzero spectrum to the least level -/

open Matrix Finset Module.End in
/-- If the squares of the nonzero eigenvalues are `lo` and `hi` with `0 < lo ≤ hi`, then `qmin ^ 2 = lo`. -/
lemma qmin_sq_of_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ} {lo hi : ℝ} (h0 : 0 < lo)
    (hle : lo ≤ hi) (h : ∀ μ : ℝ, μ ≠ 0 → (HasEigenvalue (toLin' M) μ ↔ μ ^ 2 = lo ∨ μ ^ 2 = hi)) :
    M ≠ 0 ∧ qmin M ^ 2 = lo := by
  have hs : 0 < √lo := Real.sqrt_pos.2 h0
  have hev : HasEigenvalue (toLin' M) (√lo) := (h _ hs.ne').2 (Or.inl (Real.sq_sqrt h0.le))
  constructor
  · rintro rfl
    obtain ⟨x, hx, hx2⟩ := hasEigenvalue_iff_mulVec.1 hev
    rw [zero_mulVec] at hx2
    exact (smul_ne_zero hs.ne' hx) hx2.symm
  · have : qmin M = √lo := by
      refine IsLeast.csInf_eq ⟨⟨√lo, hev, hs.ne', (abs_of_pos hs).symm⟩, ?_⟩
      rintro _ ⟨μ, hμ, hμ0, rfl⟩
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      rcases (h μ hμ0).1 hμ with e | e <;> rw [e]
      exact hle
    rw [this, Real.sq_sqrt h0.le]

/-! ### FROZEN statements -/

/-- **Appendix A**: for the outer pairs `(1, 1)` and `(1/2, J + 1/2)` the least positive level `q` of `8T` has
`q² = twoColumnSq (-(2J + 1))`, for every `J ≥ 1/2`. -/
theorem least_level_plus (S : ℕ) (hS : 1 ≤ S) :
    gridMatrix 2 2 S 2 2 1 (S + 1) ≠ 0 ∧ qmin (gridMatrix 2 2 S 2 2 1 (S + 1)) ^ 2 = twoColumnSq (-(S + 1)) := by
  obtain ⟨r, rfl⟩ : ∃ r, S = r + 1 := ⟨S - 1, by omega⟩
  have hr : (0 : ℝ) ≤ r := r.cast_nonneg
  have hd : twoColumnSq (-(((r + 1 : ℕ) : ℝ) + 1)) =
      40 * (r + 2) ^ 2 + 32 * (r + 2) - 152 - 8 * (3 * r + 1) * √((r + 4) ^ 2 + (r + 5) ^ 2) := by
    unfold twoColumnSq
    push_cast
    rw [show 3 * -((r : ℝ) + 1 + 1) + 5 = -(3 * r + 1) by ring, abs_neg, abs_of_nonneg (by positivity),
      show (-((r : ℝ) + 1 + 1) - 2) ^ 2 + (-((r : ℝ) + 1 + 1) - 3) ^ 2 = (r + 4) ^ 2 + (r + 5) ^ 2 by ring]
    ring
  have hw := Real.sq_sqrt (show (0 : ℝ) ≤ (r + 4) ^ 2 + (r + 5) ^ 2 by positivity)
  have hw0 := Real.sqrt_nonneg (((r : ℝ) + 4) ^ 2 + (r + 5) ^ 2)
  rw [hd]
  generalize √(((r : ℝ) + 4) ^ 2 + (r + 5) ^ 2) = w at hw hw0 ⊢
  have hk : 0 ≤ 8 * (3 * r + 1) * w := by positivity
  refine qmin_sq_of_spectrum (hi := 40 * (r + 2) ^ 2 + 32 * (r + 2) - 152 + 8 * (3 * r + 1) * w) ?_ (by linarith)
    fun μ hμ => ?_
  · have h1 : 0 < 40 * ((r : ℝ) + 2) ^ 2 + 32 * (r + 2) - 152 := by nlinarith
    have h2 : (8 * (3 * r + 1) * w) ^ 2 < (40 * ((r : ℝ) + 2) ^ 2 + 32 * (r + 2) - 152) ^ 2 := by
      rw [mul_pow, hw]
      nlinarith [pow_nonneg hr 2, pow_nonneg hr 3, pow_nonneg hr 4]
    linarith [lt_of_pow_lt_pow_left₀ 2 h1.le h2]
  · rw [show r + 1 + 1 = r + 2 by ring, plus_family r hμ, ← sub_eq_zero (b := _ - _), ← sub_eq_zero (b := _ + _),
      ← mul_eq_zero]
    refine Eq.congr_left ?_
    linear_combination 64 * (3 * (r : ℝ) + 1) ^ 2 * hw

/-- **Appendix A**: the same formula with `d = 2J + 1` for the outer spins `1/2, 1, 1, J - 1/2`, for every `J ≥ 3/2`.
The text does not exclude `J = 1`, see `least_level_exception`. -/
theorem least_level_minus (S : ℕ) (hS : 3 ≤ S) :
    gridMatrix 2 2 S 2 2 1 (S - 1) ≠ 0 ∧ qmin (gridMatrix 2 2 S 2 2 1 (S - 1)) ^ 2 = twoColumnSq (S + 1) := by
  have hS3 : (3 : ℝ) ≤ S := by exact_mod_cast hS
  have hd : ∀ σ : ℝ, 64 * slopeRoot σ (S / 2) = 40 * ((S : ℝ) + 1) ^ 2 - 32 * (S + 1) - 152 +
      σ * (8 * |3 * ((S : ℝ) + 1) + 5| * √(((S : ℝ) + 1 - 2) ^ 2 + ((S : ℝ) + 1 - 3) ^ 2)) := fun σ => by
    unfold slopeRoot
    rw [abs_of_pos (by positivity), show ((S : ℝ) + 1 - 2) ^ 2 + ((S : ℝ) + 1 - 3) ^ 2 =
      8 * ((S : ℝ) / 2) ^ 2 - 12 * (S / 2) + 5 by ring]
    ring
  have h1 : twoColumnSq (S + 1) = 64 * slopeRoot (-1) (S / 2) := by rw [hd]; unfold twoColumnSq; ring
  rw [h1]
  refine qmin_sq_of_spectrum (hi := 64 * slopeRoot 1 (S / 2)) ?_ ?_ fun μ hμ => ?_
  · have h2 := (slopeRoot_bounds (s := (S : ℝ) / 2) (by linarith)).1
    have h3 := slopeNu_facts.1
    have : 0 < (slopeNu * (S / 2)) ^ 2 := by positivity
    linarith
  · rw [hd, hd]
    have : 0 ≤ 8 * |3 * ((S : ℝ) + 1) + 5| * √(((S : ℝ) + 1 - 2) ^ 2 + ((S : ℝ) + 1 - 3) ^ 2) := by positivity
    linarith
  · obtain ⟨π, p0, p1, p2, p3⟩ : ∃ π : Equiv.Perm (Fin 4), π 0 = 1 ∧ π 1 = 2 ∧ π 2 = 0 ∧ π 3 = 3 := by
      decide +kernel
    have h2 := gridMatrix_perm 2 S ![1, 2, 2, S - 1] π μ
    rw [p0, p1, p2, p3] at h2
    refine (show _ ↔ _ from h2).trans ((slope_family hS).trans ?_)
    rw [div_pow]
    constructor
    · rintro (h | h | h)
      · exact absurd h hμ
      · right; linarith
      · left; linarith
    · rintro (h | h)
      · right; right; linarith
      · right; left; linarith

/-- The exception `J = 1` with the outer spins `1/2, 1, 1, 1/2`: the formula gives the level zero there, and the least
positive level has `q² = 224`. -/
theorem least_level_exception :
    twoColumnSq 3 = 0 ∧ qmin (gridMatrix 2 2 2 2 2 1 1) ^ 2 = 224 := by
  constructor
  · unfold twoColumnSq
    rw [show ((3 : ℝ) - 2) ^ 2 + (3 - 3) ^ 2 = 1 by norm_num, Real.sqrt_one]
    norm_num
  · exact (qmin_sq_of_spectrum (by norm_num) le_rfl fun μ hμ => (star_family hμ).trans (or_self_iff).symm).2

end TwoReflections
