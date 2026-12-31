/-
"The Volume Gap at Five-Valent Vertices", Appendix B: the numerical part of the window theorem, at
the rational level `θ = 13/14`, `θ² = 169/196 > c_*²`.

After the reduction of `StarkWindowsCriterion` the parameter `m` is gone, and what is left is one
inequality between rational numbers for each `N`. For odd `N = 2J + 1` it is `oddCrit`: the kernel
checks `2 ≤ J ≤ 74`, and for `J ≥ 74` both sides are monotone up to a telescoping tail. For even
`N = 2K + 2` it is `evenCrit`.
-/
import VolumeGap.HeronStarkEnds

namespace VolumeGap

open Finset

/-! ### Odd dimension: definitions over a field -/

section Defs

variable (F : Type*) [Field F]

/-- `|U_J|`: the normalised cross resolvent, `N = 2J + 1`. -/
def oddU : ℕ → F
  | 0 => 1 / (1 - 169 / 196)
  | J + 1 => oddU J * ((2 * J + 2) ^ 2 * (2 * J + 3) / ((2 * J + 1) * ((2 * J + 3) ^ 2 - 169 / 196)))

/-- The coefficient of the two eigenvalues `±2(j + 1)`. -/
def oddC (j : ℕ) : F := 1 / ((2 * j + 1) ^ 2 - 169 / 196) + 1 / ((2 * j + 3) ^ 2 - 169 / 196)

/-- `S_J = ∑ ρ`. -/
def oddS : ℕ → F
  | 0 => 1 / (1 - 169 / 196)
  | J + 1 => oddS J + oddC F J

/-- The squared binomial ratio and the partial sum of `∑ ρ b²`. -/
def oddB (J : ℕ) : ℕ → F × F
  | 0 => (1, 1 / (1 - 169 / 196))
  | j + 1 =>
    let t := (oddB J j).1 * ((J - j) / (J + j + 1)) ^ 2
    (t, (oddB J j).2 + oddC F j * t)

end Defs

lemma oddU_cast (J : ℕ) : ((oddU ℚ J : ℚ) : ℝ) = oddU ℝ J := by
  induction J with
  | zero => simp [oddU]
  | succ J ih => simp only [oddU]; push_cast; rw [ih]

lemma oddC_cast (j : ℕ) : ((oddC ℚ j : ℚ) : ℝ) = oddC ℝ j := by simp only [oddC]; push_cast; rfl

lemma oddS_cast (J : ℕ) : ((oddS ℚ J : ℚ) : ℝ) = oddS ℝ J := by
  induction J with
  | zero => simp [oddS]
  | succ J ih => simp only [oddS]; push_cast; rw [ih, oddC_cast]

lemma oddB_cast (J j : ℕ) : (((oddB ℚ J j).1 : ℚ) : ℝ) = (oddB ℝ J j).1 ∧
    (((oddB ℚ J j).2 : ℚ) : ℝ) = (oddB ℝ J j).2 := by
  induction j with
  | zero => simp [oddB]
  | succ j ih => simp only [oddB]; push_cast; rw [ih.1, ih.2, oddC_cast]; exact ⟨rfl, rfl⟩

/-- The kernel check for `2 ≤ J ≤ 74`. -/
lemma oddCrit_kernel : ∀ J ∈ Finset.Icc 2 74,
    169 / 196 * (oddS ℚ J * (oddB ℚ J J).2) ≤ oddU ℚ J ^ 2 := by
  decide +kernel

lemma oddTail_kernel : 169 / 196 * (oddS ℚ 74 + (1 / (4 * 74) + 1 / (4 * 75))) ^ 2 ≤
    oddU ℚ 74 ^ 2 := by
  decide +kernel

/-! ### Odd dimension: the tail -/

lemma oddC_pos (j : ℕ) : 0 < oddC ℝ j := by
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h1 : (0 : ℝ) < (2 * j + 1) ^ 2 - 169 / 196 := by nlinarith
  have h2 : (0 : ℝ) < (2 * j + 3) ^ 2 - 169 / 196 := by nlinarith
  unfold oddC; positivity

lemma oddS_pos (J : ℕ) : 0 < oddS ℝ J := by
  induction J with
  | zero => norm_num [oddS]
  | succ J ih => exact add_pos ih (oddC_pos J)

lemma oddU_pos (J : ℕ) : 0 < oddU ℝ J := by
  induction J with
  | zero => norm_num [oddU]
  | succ J ih =>
    have hj : (0 : ℝ) ≤ J := Nat.cast_nonneg J
    have h2 : (0 : ℝ) < (2 * J + 3) ^ 2 - 169 / 196 := by nlinarith
    simp only [oddU]
    positivity

lemma oddU_mono (J : ℕ) : oddU ℝ J ≤ oddU ℝ (J + 1) := by
  have hj : (0 : ℝ) ≤ J := Nat.cast_nonneg J
  have h2 : (0 : ℝ) < (2 * J + 3) ^ 2 - 169 / 196 := by nlinarith
  simp only [oddU]
  refine le_mul_of_one_le_right (oddU_pos J).le ?_
  rw [one_le_div (by positivity)]
  nlinarith

lemma oddS_tail (J : ℕ) (hJ : 74 ≤ J) :
    oddS ℝ J + (1 / (4 * J) + 1 / (4 * (J + 1))) ≤ oddS ℝ 74 + (1 / (4 * 74) + 1 / (4 * 75)) := by
  induction J, hJ using Nat.le_induction with
  | base => norm_num
  | succ J hJ ih =>
    refine le_trans ?_ ih
    have hj : (0 : ℝ) < J := by exact_mod_cast (by omega : 0 < J)
    have h1 : 1 / ((2 * (J : ℝ) + 1) ^ 2 - 169 / 196) ≤ 1 / (4 * J) - 1 / (4 * (J + 1)) := by
      rw [show 1 / (4 * (J : ℝ)) - 1 / (4 * (J + 1)) = 1 / (4 * J * (J + 1)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 1 / ((2 * (J : ℝ) + 3) ^ 2 - 169 / 196) ≤
        1 / (4 * (J + 1)) - 1 / (4 * (J + 1 + 1)) := by
      rw [show 1 / (4 * ((J : ℝ) + 1)) - 1 / (4 * (J + 1 + 1)) = 1 / (4 * (J + 1) * (J + 2)) by
        field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    simp only [oddS, oddC]
    push_cast
    linarith

lemma oddB_bounds (J j : ℕ) (hj : j ≤ J) : 0 ≤ (oddB ℝ J j).1 ∧ (oddB ℝ J j).1 ≤ 1 ∧
    (oddB ℝ J j).2 ≤ oddS ℝ j := by
  induction j with
  | zero => simp [oddB, oddS]
  | succ j ih =>
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hj' : (j : ℝ) + 1 ≤ J := by exact_mod_cast hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have r1 : 0 ≤ ((J : ℝ) - j) / (J + j + 1) := div_nonneg (by linarith) (by linarith)
    have r2 : ((J : ℝ) - j) / (J + j + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    have r3 : (((J : ℝ) - j) / (J + j + 1)) ^ 2 ≤ 1 := pow_le_one₀ r1 r2
    have e : (oddB ℝ J j).1 * (((J : ℝ) - j) / (J + j + 1)) ^ 2 ≤ 1 :=
      (mul_le_of_le_one_right h1 r3).trans h2
    simp only [oddB, oddS]
    refine ⟨mul_nonneg h1 (sq_nonneg _), e, add_le_add h3 ?_⟩
    exact mul_le_of_le_one_right (oddC_pos j).le e

/-- **The numerical inequality for odd `N = 2J + 1 ≥ 5`.** -/
theorem oddCrit (J : ℕ) (hJ : 2 ≤ J) :
    169 / 196 * (oddS ℝ J * (oddB ℝ J J).2) ≤ oddU ℝ J ^ 2 := by
  rcases le_total J 74 with h | h
  · have := (Rat.cast_le (K := ℝ)).2 (oddCrit_kernel J (mem_Icc.2 ⟨hJ, h⟩))
    push_cast at this
    rwa [oddS_cast, (oddB_cast J J).2, oddU_cast] at this
  · have h1 : oddS ℝ J ≤ oddS ℝ 74 + (1 / (4 * 74) + 1 / (4 * 75)) := by
      refine le_trans ?_ (oddS_tail J h)
      have : (0 : ℝ) ≤ 1 / (4 * J) + 1 / (4 * (J + 1)) := by positivity
      linarith
    have h2 : oddU ℝ 74 ≤ oddU ℝ J := monotone_nat_of_le_succ oddU_mono h
    have h3 : 169 / 196 * (oddS ℝ 74 + (1 / (4 * 74) + 1 / (4 * 75))) ^ 2 ≤ oddU ℝ 74 ^ 2 := by
      have := (Rat.cast_le (K := ℝ)).2 oddTail_kernel
      push_cast at this
      rwa [oddS_cast, oddU_cast] at this
    have hS := oddS_pos J
    have h4 : oddS ℝ J * (oddB ℝ J J).2 ≤ oddS ℝ J ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (oddB_bounds J J le_rfl).2.2 hS.le
    calc _ ≤ 169 / 196 * oddS ℝ J ^ 2 := by linarith
      _ ≤ 169 / 196 * (oddS ℝ 74 + (1 / (4 * 74) + 1 / (4 * 75))) ^ 2 := by
        have := pow_le_pow_left₀ hS.le h1 2
        linarith
      _ ≤ _ := h3.trans (pow_le_pow_left₀ (oddU_pos 74).le h2 2)

/-! ### Even dimension -/

/-- `|V_K|`: the normalised cross resolvent, `N = 2K + 2`. -/
noncomputable def evenV : ℕ → ℝ
  | 0 => 2 / (4 - 169 / 196)
  | K + 1 => evenV K * ((2 * K + 2) * (2 * K + 4) / ((2 * K + 4) ^ 2 - 169 / 196))

/-- `-∑ ρ`. -/
noncomputable def evenR : ℕ → ℝ
  | 0 => 196 / 169 - 1 / (4 - 169 / 196)
  | K + 1 => evenR K - (1 / ((2 * K + 2) ^ 2 - 169 / 196) + 1 / ((2 * K + 4) ^ 2 - 169 / 196))

lemma evenV_pos (K : ℕ) : 0 < evenV K := by
  induction K with
  | zero => norm_num [evenV]
  | succ K ih =>
    have hj : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have h2 : (0 : ℝ) < (2 * K + 4) ^ 2 - 169 / 196 := by nlinarith
    simp only [evenV]
    positivity

lemma evenV_anti (K : ℕ) : evenV (K + 1) ≤ evenV K := by
  have hj : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have h2 : (0 : ℝ) < (2 * K + 4) ^ 2 - 169 / 196 := by nlinarith
  simp only [evenV]
  refine mul_le_of_le_one_right (evenV_pos K).le ?_
  rw [div_le_one h2]
  nlinarith

lemma evenR_tail (K : ℕ) (hK : 3 ≤ K) :
    381 / 2000 + (1 / (2 * (2 * K + 1)) + 1 / (2 * (2 * K + 3))) ≤ evenR K := by
  induction K, hK using Nat.le_induction with
  | base => norm_num [evenR]
  | succ K hK ih =>
    have hj : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have h1 : 1 / ((2 * (K : ℝ) + 2) ^ 2 - 169 / 196) ≤
        1 / (2 * (2 * K + 1)) - 1 / (2 * (2 * K + 3)) := by
      rw [show 1 / (2 * (2 * (K : ℝ) + 1)) - 1 / (2 * (2 * K + 3)) =
        1 / ((2 * K + 1) * (2 * K + 3)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    have h2 : 1 / ((2 * (K : ℝ) + 4) ^ 2 - 169 / 196) ≤
        1 / (2 * (2 * K + 3)) - 1 / (2 * (2 * K + 5)) := by
      rw [show 1 / (2 * (2 * (K : ℝ) + 3)) - 1 / (2 * (2 * K + 5)) =
        1 / ((2 * K + 3) * (2 * K + 5)) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
    simp only [evenR]
    push_cast
    rw [show 2 * ((K : ℝ) + 1) + 1 = 2 * K + 3 by ring, show 2 * ((K : ℝ) + 1) + 3 = 2 * K + 5 by ring]
    linarith

/-- **The numerical inequality for even `N = 2K + 2`.** -/
theorem evenCrit (K : ℕ) : 0 ≤ evenR K ∧ evenV K ^ 2 ≤ 169 / 196 * evenR K ^ 2 := by
  rcases Nat.lt_or_ge K 3 with h | h
  · interval_cases K <;> norm_num [evenR, evenV]
  · have h1 := evenR_tail K h
    have h2 : (0 : ℝ) ≤ 1 / (2 * (2 * K + 1)) + 1 / (2 * (2 * K + 3)) := by positivity
    have h3 : (381 / 2000 : ℝ) ≤ evenR K := by linarith
    refine ⟨by linarith, ?_⟩
    have h4 : evenV K ≤ evenV 3 := antitone_nat_of_succ_le evenV_anti h
    have h5 : evenV 3 ^ 2 ≤ 169 / 196 * (381 / 2000) ^ 2 := by norm_num [evenV]
    have h6 := pow_le_pow_left₀ (evenV_pos K).le h4 2
    have h7 := pow_le_pow_left₀ (by norm_num) h3 2
    linarith

end VolumeGap
