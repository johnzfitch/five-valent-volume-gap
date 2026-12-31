/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: one quadratic factor in terms of the
scalars `β_j = M_{j+1}(s)/(s M_j(s))`. With `γ_j = (t² β_j(t) - s² β_j(s))/(t² - s²)`, `s < t`, the ratios
of the weight times `t² - y²` are `β'_j(s) = β_j(s) γ_{j+1}/γ_j`. This replaces the comparison of the
polynomial values in the paper.
-/
import Mathlib

namespace LowerDegrees

/-- `β` is the sequence of ratios at `s` for the squared links `u`. -/
structure EndsRatio (s : ℝ) (u β : ℕ → ℝ) : Prop where
  zero : β 0 = 1
  pos : ∀ j, 0 < β j
  le_one : ∀ j, β j ≤ 1
  link : ∀ j, u j = s ^ 2 * β j * (1 - β (j + 1))

noncomputable def endsGam (s t : ℝ) (βs βt : ℕ → ℝ) (j : ℕ) : ℝ :=
  (t ^ 2 * βt j - s ^ 2 * βs j) / (t ^ 2 - s ^ 2)

section
variable {s t : ℝ} {u u' βs βt β' : ℕ → ℝ} {a : ℕ}

theorem ends_gam_mul (hs : 0 < s) (hst : s < t) (j : ℕ) :
    endsGam s t βs βt j * (t ^ 2 - s ^ 2) = t ^ 2 * βt j - s ^ 2 * βs j :=
  div_mul_cancel₀ _ (by nlinarith)

theorem ends_gam_zero (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt) :
    endsGam s t βs βt 0 = 1 := by
  unfold endsGam
  rw [h1.zero, h2.zero, mul_one, mul_one]
  exact div_self (by nlinarith)

/-- `β_j(t) γ_{j+1} = β_j(t) β_{j+1}(s) + (1 - β_{j+1}(s)) γ_j`. -/
theorem ends_gam_succ (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt) (j : ℕ) :
    βt j * endsGam s t βs βt (j + 1) =
      βt j * βs (j + 1) + (1 - βs (j + 1)) * endsGam s t βs βt j := by
  have e : 0 < t ^ 2 - s ^ 2 := by nlinarith
  refine mul_right_cancel₀ e.ne' ?_
  have l1 := h1.link j
  have l2 := h2.link j
  have g0 := ends_gam_mul (βs := βs) (βt := βt) hs hst j
  have g1 := ends_gam_mul (βs := βs) (βt := βt) hs hst (j + 1)
  linear_combination βt j * g1 - (1 - βs (j + 1)) * g0 - l1 + l2

theorem ends_gam_pos (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt) (j : ℕ) :
    0 < endsGam s t βs βt j := by
  induction j with
  | zero => rw [ends_gam_zero hs hst h1 h2]; exact one_pos
  | succ j ih =>
    have := ends_gam_succ hs hst h1 h2 j
    have p := h2.pos j
    have : 0 < βt j * endsGam s t βs βt (j + 1) := by
      rw [this]
      exact add_pos_of_pos_of_nonneg (mul_pos p (h1.pos _)) (mul_nonneg (by linarith [h1.le_one (j + 1)]) ih.le)
    exact pos_of_mul_pos_right this p.le

theorem ends_mono (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt) (j : ℕ) :
    βs j ≤ βt j := by
  cases j with
  | zero => rw [h1.zero, h2.zero]
  | succ j =>
    have g := ends_gam_succ hs hst h1 h2 j
    have g1 := ends_gam_mul (βs := βs) (βt := βt) hs hst (j + 1)
    have p := ends_gam_pos hs hst h1 h2 j
    have q := h2.pos j
    have r := h1.le_one (j + 1)
    have : 0 ≤ βt j * (endsGam s t βs βt (j + 1) - βs (j + 1)) := by
      rw [mul_sub, g]; have := mul_nonneg (sub_nonneg.2 r) p.le; linarith
    have h3 := nonneg_of_mul_nonneg_right this q
    have e : 0 < t ^ 2 - s ^ 2 := by nlinarith
    have h4 := mul_nonneg h3 e.le
    have h5 : 0 ≤ t ^ 2 * (βt (j + 1) - βs (j + 1)) := by linarith
    linarith [nonneg_of_mul_nonneg_right h5 (by nlinarith : 0 < t ^ 2)]

/-- The second form of the recursion. -/
theorem ends_gam_succ' (hs : 0 < s) (hst : s < t) (_h1 : EndsRatio s u βs) (_h2 : EndsRatio t u βt) (j : ℕ) :
    βs j * endsGam s t βs βt (j + 1) =
      (1 - βt (j + 1)) * endsGam s t βs βt j + βs j * βt (j + 1) := by
  have e : 0 < t ^ 2 - s ^ 2 := by nlinarith
  refine mul_right_cancel₀ e.ne' ?_
  have l1 := _h1.link j
  have l2 := _h2.link j
  have g0 := ends_gam_mul (βs := βs) (βt := βt) hs hst j
  have g1 := ends_gam_mul (βs := βs) (βt := βt) hs hst (j + 1)
  linear_combination βs j * g1 - (1 - βt (j + 1)) * g0 - l1 + l2

/-- **The new ratios**, for the degrees up to `a`. -/
theorem ends_new (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt)
    (h3 : EndsRatio s u' β') (hu : ∀ j < a, u' j * βt j = u j * βt (j + 2)) :
    ∀ j ≤ a, β' j * endsGam s t βs βt j = βs j * endsGam s t βs βt (j + 1) := by
  intro j
  induction j with
  | zero =>
    intro _
    have g := ends_gam_succ hs hst h1 h2 0
    rw [ends_gam_zero hs hst h1 h2, h2.zero] at g
    rw [h3.zero, h1.zero, ends_gam_zero hs hst h1 h2]
    linarith
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have l := hu j (by omega)
    have gp := ends_gam_pos hs hst h1 h2 j
    rw [h3.link j, h1.link j] at l
    have a1 := ends_gam_succ hs hst h1 h2 j
    have a2 := ends_gam_succ' hs hst h1 h2 (j + 1)
    have p1 := h1.pos j
    have p2 := h2.pos j
    have p3 := h3.pos j
    -- `β'_j (1 - β'_{j+1}) β_j(t) = β_j(s) (1 - β_{j+1}(s)) β_{j+2}(t)`
    have l' : β' j * (1 - β' (j + 1)) * βt j = βs j * (1 - βs (j + 1)) * βt (j + 2) := by
      refine mul_left_cancel₀ (by positivity : s ^ 2 ≠ 0) ?_
      linear_combination l
    have l2 : endsGam s t βs βt (j + 1) * (1 - β' (j + 1)) * βt j =
        (1 - βs (j + 1)) * βt (j + 2) * endsGam s t βs βt j := by
      refine mul_left_cancel₀ p1.ne' ?_
      linear_combination endsGam s t βs βt j * l' - (1 - β' (j + 1)) * βt j * i1
    rw [show j + 1 + 1 = j + 2 by ring] at *
    refine mul_right_cancel₀ p2.ne' ?_
    linear_combination -l2 - βt j * a2 + βt (j + 2) * a1

/-- `1 - β'_{j+1}` in terms of the old ratios. -/
theorem ends_new_compl (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt)
    (h3 : EndsRatio s u' β') (hu : ∀ j < a, u' j * βt j = u j * βt (j + 2)) {j : ℕ} (hj : j < a) :
    endsGam s t βs βt (j + 1) * (1 - β' (j + 1)) * βt j =
        (1 - βs (j + 1)) * βt (j + 2) * endsGam s t βs βt j := by
  have a1 := ends_gam_succ hs hst h1 h2 j
  have a2 := ends_gam_succ' hs hst h1 h2 (j + 1)
  have n := ends_new hs hst h1 h2 h3 hu (j + 1) hj
  linear_combination -βt j * n - βt j * a2 + βt (j + 2) * a1

/-- The quotients `(1 - β)/β`. -/
theorem ends_new_quot (hs : 0 < s) (hst : s < t) (h1 : EndsRatio s u βs) (h2 : EndsRatio t u βt)
    (h3 : EndsRatio s u' β') (hu : ∀ j < a, u' j * βt j = u j * βt (j + 2)) {j : ℕ} (hj : j < a) :
    (1 - β' (j + 1)) / β' (j + 1) = (1 - βs (j + 1)) / βs (j + 1) *
      ((βt (j + 1) * βt (j + 2) / (endsGam s t βs βt (j + 1) * endsGam s t βs βt (j + 2))) /
        (βt j * βt (j + 1) / (endsGam s t βs βt j * endsGam s t βs βt (j + 1)))) := by
  have c := ends_new_compl hs hst h1 h2 h3 hu hj
  have n := ends_new hs hst h1 h2 h3 hu (j + 1) hj
  have g0 := ends_gam_pos hs hst h1 h2 j
  have g1 := ends_gam_pos hs hst h1 h2 (j + 1)
  have g2 := ends_gam_pos hs hst h1 h2 (j + 2)
  have p0 := h2.pos j
  have p1 := h2.pos (j + 1)
  have p2 := h2.pos (j + 2)
  have q := h1.pos (j + 1)
  have q' := h3.pos (j + 1)
  have e1 : β' (j + 1) = βs (j + 1) * endsGam s t βs βt (j + 2) / endsGam s t βs βt (j + 1) := by
    rw [eq_div_iff g1.ne']; exact n
  have e2 : 1 - β' (j + 1) = (1 - βs (j + 1)) * βt (j + 2) * endsGam s t βs βt j /
      (endsGam s t βs βt (j + 1) * βt j) := by
    rw [eq_div_iff (by positivity)]; linear_combination c
  rw [e2, e1]
  field_simp

end

end LowerDegrees
