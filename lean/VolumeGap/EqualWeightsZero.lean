/-
A spin zero on an outer leg: why the theorems of `EqualWeights.lean` ask for positive legs. The paper has positive
spins on all edges. At the spins `(S; 1, 1, 0, S)` (doubled) the operator `8T` has the eigenvalue
`2 √(S (S + 2)) < 2 S + 2`, which is below `8 ν₀ (S/2) - 97 = 2.4614… S - 97` for `S ≥ 220`, and below `4.5579607`
for `S = 1`. So with a spin zero both the gap `4.5579607` and the linear law of Theorem 7.4 fail.
-/
import VolumeGap.Grid
import VolumeGap.SharpSlopeFamily

namespace VolumeGap

open Matrix Finset Module.End

/-- The eigenvalue `2 √(S (S + 2))` at the spins `(S; 1, 1, 0, S)`. -/
theorem hasEigenvalue_zero_leg {S : ℕ} (hS : 1 ≤ S) :
    HasEigenvalue (toLin' (gridMatrix 2 2 S 1 1 0 S)) (2 * √((S : ℝ) * (S + 2))) := by
  have m0 : ((0 : ℤ), (S : ℤ)) ∈ gridSite S 1 1 0 S := by rw [mem_gridSite]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> push_cast <;> omega
  have m1 : ((2 : ℤ), (S : ℤ)) ∈ gridSite S 1 1 0 S := by rw [mem_gridSite]; refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> dsimp only <;> push_cast <;> omega
  have hall : ∀ p : gridSite S 1 1 0 S, p = ⟨_, m0⟩ ∨ p = ⟨_, m1⟩ := by
    rintro ⟨⟨x, y⟩, hp⟩
    rw [mem_gridSite] at hp
    push_cast at hp
    simp only [Subtype.mk.injEq, Prod.mk.injEq]
    omega
  have hne : (⟨_, m0⟩ : gridSite S 1 1 0 S) ≠ ⟨_, m1⟩ := by simp
  have huniv : (univ : Finset (gridSite S 1 1 0 S)) = {⟨_, m0⟩, ⟨_, m1⟩} := by
    ext p; simpa using hall p
  have hw : gridX S 1 1 (2, S) = √((S : ℝ) * (S + 2)) := by
    unfold gridX pairLinkSq gridF gridG
    rw [← Real.sqrt_mul (by norm_num)]
    congr 1; push_cast; ring
  refine hasEigenvalue_iff_mulVec.2 ⟨fun _ => 1, fun h => one_ne_zero (congrFun h ⟨_, m0⟩), ?_⟩
  ext p
  simp only [mulVec, dotProduct, huniv, sum_pair hne, mul_one, Pi.smul_apply, smul_eq_mul]
  rcases hall p with rfl | rfl <;> simp [gridMatrix, gridEntry, linkKernel, hw]

/-- The gap at `(S; 1, 1, 0, S)` is less than `2 S + 2`. -/
theorem not_gap_zero_leg {S : ℕ} (hS : 1 ≤ S) {g : ℝ} (hg : 2 * (S : ℝ) + 2 ≤ g) :
    ¬ GapAtLeast (gridMatrix 2 2 S 1 1 0 S) g := fun h => by
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have h0 : 0 < √((S : ℝ) * (S + 2)) := Real.sqrt_pos.2 (by positivity)
  have h1 := h _ (hasEigenvalue_zero_leg hS) (by positivity)
  rw [abs_of_pos (by positivity)] at h1
  have h2 : √((S : ℝ) * (S + 2)) < S + 1 := (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
  linarith

/-- The gap at `(1; 1, 1, 0, 1)` is `2 √3`, less than `4.5579607`. -/
theorem not_gap_one_zero_leg : ¬ GapAtLeast (gridMatrix 2 2 1 1 1 0 1) 4.5579607 := fun h => by
  exact not_gap_zero_leg (S := 1) le_rfl (g := 4.5579607) (by norm_num) h

lemma slopeNu_lower : (0.615 : ℝ) ≤ slopeNu := by
  unfold slopeNu
  have h : √2 ≤ (1.4143 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- The linear laws of `bounded_legs_small` and `bounded_legs_gap` fail with a spin zero. -/
theorem not_linear_zero_leg {S : ℕ} {C : ℝ} (hS : 1 ≤ S) (hC : C + 2 ≤ 0.46 * S) :
    ¬ GapAtLeast (gridMatrix 2 2 S 1 1 0 S) (8 * slopeNu * ((S : ℝ) / 2) - C) :=
  not_gap_zero_leg hS (by
    have := mul_le_mul_of_nonneg_right slopeNu_lower (Nat.cast_nonneg (α := ℝ) S)
    linarith)

end VolumeGap
