/-
"Two Reflections at Fixed Common Spin", the left problem for `J = r`: the first-order system along the diagonals of the grid.

`site t j` is the site on the diagonal `j` with `ℓ + t` about `2 t + J`, and `qv` is the value there, divided by the binomial profile and multiplied by
`N^κ`. `qv_east` and `qv_north` give the step `t → t + 1`.
-/
import TwoReflections.LeftStep
import TwoReflections.LeftEdge

namespace TwoReflections.Left

/-- The site on the diagonal `j`. -/
def si (t j : ℕ) : ℤ := t + (j + 1) / 2
def sk (S t j : ℕ) : ℤ := t + (S / 2 : ℕ) - (j / 2 : ℕ)

/-- The row of the centre of the step at `t`, for the centre on the diagonal `j`. -/
noncomputable def ro (S t j : ℕ) : ℝ := 2 * t + S / 2 + 1 + ((j + 1) % 2 : ℕ)

/-- The normalised value. -/
noncomputable def qv (S : ℕ) (κ : ℤ) (g : Fun) (t j : ℕ) : ℂ := ((rowN S (si t j) (sk S t j) : ℝ) : ℂ) ^ κ * g (si t j) (sk S t j) / (S.choose j : ℝ)

/-- The two properties of the solutions for `J = r` that give the first-order system. -/
structure Sol (S : ℕ) (m dn : ℤ) (x : ℂ) (g : Fun) : Prop where
  left : IsLeft S m dn S x g
  low : ∀ i k, OnGrid S m dn i k → lower' (off S) (S / 2) m (dn / 2) g i k = 0

variable {S : ℕ} {m dn : ℤ}

/-- The site of the centre. -/
def ci (t j : ℕ) : ℤ := si (t + (j + 1) % 2) j
def ck (S t j : ℕ) : ℤ := sk S (t + (j + 1) % 2) j

lemma far_grid {t j : ℕ} (ht : (|m| + |dn| + S + 2 : ℤ) ≤ t) (hj : j ≤ S) : OnGrid S m dn (si t j) (sk S t j) := by
  have h1 := abs_nonneg m
  have h2 := abs_nonneg dn
  unfold OnGrid si sk
  refine ⟨by omega, by omega, abs_le.2 ⟨by omega, by omega⟩, by omega⟩

lemma half_cast (S : ℕ) : ((S / 2 : ℕ) : ℝ) + ((S % 2 : ℕ) : ℝ) / 2 = (S : ℝ) / 2 := by
  have : ((S % 2 + 2 * (S / 2) : ℕ) : ℝ) = S := by rw [Nat.mod_add_div]
  push_cast at this ⊢
  linarith

/-- The rows of the centre and its coordinates. -/
lemma center_coord (t j : ℕ) : ((ci t j : ℤ) : ℂ) = ((ro S t j + ((j : ℝ) - S / 2)) / 2 : ℝ) ∧ off S + (ck S t j : ℂ) = ((ro S t j - ((j : ℝ) - S / 2)) / 2 : ℝ) := by
  have h := half_cast S
  have e1 : ((ci t j : ℤ) : ℝ) = (ro S t j + ((j : ℝ) - S / 2)) / 2 := by
    have h1 : 2 * ci t j = 2 * t + 1 + ((j + 1) % 2 : ℕ) + j := by unfold ci si; push_cast; omega
    have : ((2 * ci t j : ℤ) : ℝ) = ((2 * t + 1 + ((j + 1) % 2 : ℕ) + j : ℤ) : ℝ) := by rw [h1]
    push_cast at this
    have : (2 * (ci t j : ℝ)) = 2 * t + 1 + ((j + 1) % 2 : ℕ) + j := by push_cast; exact this
    unfold ro; push_cast at this h ⊢; linarith
  have e2 : ((S % 2 : ℕ) : ℝ) / 2 + (ck S t j : ℝ) = (ro S t j - ((j : ℝ) - S / 2)) / 2 := by
    have h1 : 2 * ck S t j = 2 * t + 1 + ((j + 1) % 2 : ℕ) + 2 * (S / 2 : ℕ) - j := by unfold ck sk; push_cast; omega
    have := congrArg (Int.cast (R := ℝ)) h1
    push_cast at this
    have : (2 * (ck S t j : ℝ)) = 2 * t + 1 + ((j + 1) % 2 : ℕ) + 2 * (S / 2 : ℕ) - j := by push_cast; exact this
    unfold ro; push_cast at this h ⊢; linarith
  refine ⟨by rw [← e1]; push_cast; rfl, by rw [← e2, off]; push_cast; rfl⟩

lemma rowN_center (t j : ℕ) : rowN S (ci t j) (ck S t j) = (ro S t j + 1) / 2 := by
  have h := half_cast S
  have h1 : ci t j + ck S t j = 2 * t + 1 + ((j + 1) % 2 : ℕ) + (S / 2 : ℕ) := by unfold ci ck si sk; push_cast; omega
  have := congrArg (Int.cast (R := ℝ)) h1
  simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat, Int.cast_one] at this
  unfold rowN ro; linarith

/-- The first-order equations of a solution at a centre far from the corner. -/
lemma Sol.first {x : ℂ} {g : Fun} (hS : 0 < S) (h : Sol S m dn x g) {i k : ℤ} (hk : 0 ≤ 2 * k + S % 2) (hon : OnGrid S m dn i k) :
    East (S / 2) m (dn / 2) x i (off S + k) (g (i + 1) k) (g (i - 1) k) (g i (k - 1)) (g i k) ∧
      North (S / 2) m (dn / 2) x i (off S + k) (g i (k + 1)) (g (i - 1) k) (g i (k - 1)) (g i k) := by
  have t0 : 2 * (off S + k) + 1 ≠ 0 := by
    rw [snd_eq (S := S) (k := k) rfl]
    intro h0
    have : ((2 * k + S % 2 + 1 : ℤ) : ℂ) = 0 := by push_cast at h0 ⊢; linear_combination h0
    have := Int.cast_eq_zero.1 this
    omega
  have hS2 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hS.ne'
  have E := east_source t0 (h.left.eqM i k hon) (h.low i k hon)
  have N := north_source t0 (h.left.eqM i k hon) (h.low i k hon)
  constructor
  · refine mul_left_cancel₀ hS2 ?_
    linear_combination E
  · refine mul_left_cancel₀ hS2 ?_
    linear_combination N

/-- The binomial coefficient, zero below the first diagonal. -/
def cho (S j : ℕ) : ℕ := if j = 0 then 0 else S.choose (j - 1)

lemma cho_two {j : ℕ} (hj : j + 1 ≤ S) : ((S : ℝ) - j) * (S - j + 1) * cho S j = j * (j + 1) * S.choose (j + 1) := by
  have h1 : ((S.choose (j + 1) : ℕ) : ℝ) * (j + 1) = S.choose j * (S - j) := by
    have := Nat.choose_succ_right_eq S j
    have e : ((S - j : ℕ) : ℝ) = S - j := by push_cast [Nat.cast_sub (by omega : j ≤ S)]; rfl
    rw [← e]; exact_mod_cast this
  rcases j with _ | j
  · simp [cho]
  have h2 : ((S.choose (j + 1) : ℕ) : ℝ) * (j + 1) = S.choose j * (S - j) := by
    have := Nat.choose_succ_right_eq S j
    have e : ((S - j : ℕ) : ℝ) = S - j := by push_cast [Nat.cast_sub (by omega : j ≤ S)]; rfl
    rw [← e]; exact_mod_cast this
  simp only [cho, Nat.add_sub_cancel, Nat.succ_ne_zero, ite_false]
  push_cast at h1 ⊢
  linear_combination -(j + 1 : ℝ) * h1 - ((S : ℝ) - j - 1) * h2

/-- The five sites of a step. -/
lemma sites (t j : ℕ) : si (t + 1) (j + 1) = ci t j + 1 ∧ sk S (t + 1) (j + 1) = ck S t j ∧ si t (j + 1) = ci t j ∧ sk S t (j + 1) = ck S t j - 1 := by
  unfold si sk ci ck si sk; push_cast; omega

lemma sites_prev {t j : ℕ} (hj : 1 ≤ j) : si (t + 1) (j - 1) = ci t j ∧ sk S (t + 1) (j - 1) = ck S t j + 1 ∧ si t (j - 1) = ci t j - 1 ∧ sk S t (j - 1) = ck S t j := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  unfold si sk ci ck si sk; push_cast; omega

lemma ro_pos (S t j : ℕ) : (t : ℝ) ≤ ro S t j ∧ 1 ≤ ro S t j := by
  unfold ro
  have h1 : (0 : ℝ) ≤ t := t.cast_nonneg
  have h2 : (0 : ℝ) ≤ S := S.cast_nonneg
  have h3 : (0 : ℝ) ≤ ((j + 1) % 2 : ℕ) := Nat.cast_nonneg _
  constructor <;> linarith

lemma rowN_add (i k : ℤ) (a b : ℤ) : rowN S (i + a) (k + b) = rowN S i k + (a + b) / 2 := by unfold rowN; push_cast; ring

/-- **The step to the east of a centre on the diagonal `j`.** -/
theorem qv_east (hS : 0 < S) (κ : ℤ) (hκ : 2 * κ = S + 4 + 2 * m + dn) (P : ℝ) (j : ℕ) (hj : j + 1 ≤ S) : ∃ (C : ℝ) (t₀ : ℕ), 0 ≤ C ∧ ∀ t, t₀ ≤ t →
    ∀ (x : ℂ) (g : Fun), ‖x‖ ≤ P → Sol S m dn x g →
    ‖qv S κ g (t + 1) (j + 1) - qv S κ g t (j + 1) + ((j / ro S t j : ℝ) : ℂ) * (qv S κ g t (j + 1) - qv S κ g t (j - 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤
      C / ro S t j ^ 2 * (‖qv S κ g t (j + 1)‖ + ‖qv S κ g t (j - 1)‖ + ‖qv S κ g (t + (j + 1) % 2) j‖) := by
  have hκ' : (κ : ℝ) = (S : ℝ) / 2 + 2 + m + (dn : ℝ) / 2 := by
    have := congrArg (Int.cast (R := ℝ)) hκ
    push_cast at this; linarith
  obtain ⟨C, u₀, hC, hu₀, H⟩ := east_step (S / 2) ((j : ℝ) - S / 2) m (dn / 2) P κ hκ' (by ring_nf; positivity)
  refine ⟨C, max ⌈u₀⌉₊ (|m| + |dn| + S + 2).toNat, hC, fun t ht x g hx hg => ?_⟩
  have ht1 : u₀ ≤ ro S t j := ((Nat.le_ceil u₀).trans (by exact_mod_cast (le_max_left _ _).trans ht)).trans (ro_pos S t j).1
  have ht2 : (|m| + |dn| + S + 2 : ℤ) ≤ t := by have := (le_max_right _ _).trans ht; omega
  have hon : OnGrid S m dn (ci t j) (ck S t j) := far_grid (by push_cast; omega) (by omega)
  have hk : 0 ≤ 2 * ck S t j + S % 2 := (abs_nonneg _).trans hon.2.1
  obtain ⟨E, -⟩ := hg.first hS hk hon
  obtain ⟨c1, c2⟩ := center_coord (S := S) t j
  obtain ⟨r1, r2, r3, r4⟩ := sites (S := S) t j
  have r0 := rowN_center (S := S) t j
  have w0 : cho S j = 0 → g (ci t j - 1) (ck S t j) = 0 := fun h => by
    have hj0 : j = 0 := by
      by_contra h0
      rw [cho, ite_eq_right h0] at h
      exact (Nat.choose_pos (by omega)).ne' h
    subst hj0
    refine hg.left.support _ _ fun hh => ?_
    have := (abs_le.1 hh.2.2.1).1
    unfold ci ck si sk at this
    push_cast at this
    omega
  have hb1 := cho_two hj
  have hb2 : ((S.choose (j + 1) : ℕ) : ℝ) * (j + 1) = S.choose j * (S - j) := by
    have := Nat.choose_succ_right_eq S j
    have e : ((S - j : ℕ) : ℝ) = S - j := by push_cast [Nat.cast_sub (by omega : j ≤ S)]; rfl
    rw [← e]; exact_mod_cast this
  rw [c1, c2] at E
  have K := H (ro S t j) ht1 x (g (ci t j + 1) (ck S t j)) (g (ci t j - 1) (ck S t j)) (g (ci t j) (ck S t j - 1)) (g (ci t j) (ck S t j))
    (S.choose (j + 1)) (cho S j) (S.choose j) hx (by exact_mod_cast (Nat.choose_pos hj).ne') (by exact_mod_cast (Nat.choose_pos (by omega : j ≤ S)).ne')
    (fun h => w0 (by exact_mod_cast h)) (by linear_combination hb1) (by linear_combination -hb2) (by push_cast at E ⊢; exact E)
  have q1 : qv S κ g (t + 1) (j + 1) = (((ro S t j + 2) / 2 : ℝ) : ℂ) ^ κ * g (ci t j + 1) (ck S t j) / ((S.choose (j + 1) : ℕ) : ℝ) := by
    have := rowN_add (S := S) (ci t j) (ck S t j) 1 0
    rw [add_zero] at this
    rw [qv, r1, r2, this, r0, show (ro S t j + 1) / 2 + (((1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 2 = (ro S t j + 2) / 2 by push_cast; ring]
  have q2 : qv S κ g t (j + 1) = ((ro S t j / 2 : ℝ) : ℂ) ^ κ * g (ci t j) (ck S t j - 1) / ((S.choose (j + 1) : ℕ) : ℝ) := by
    have := rowN_add (S := S) (ci t j) (ck S t j) 0 (-1)
    rw [add_zero, ← sub_eq_add_neg] at this
    rw [qv, r3, r4, this, r0, show (ro S t j + 1) / 2 + (((0 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ)) / 2 = ro S t j / 2 by push_cast; ring]
  have q3 : qv S κ g (t + (j + 1) % 2) j = (((ro S t j + 1) / 2 : ℝ) : ℂ) ^ κ * g (ci t j) (ck S t j) / ((S.choose j : ℕ) : ℝ) := by
    rw [qv, ← ci, ← ck, r0]
  rcases Nat.eq_zero_or_pos j with h0 | h0
  · have hc : cho S j = 0 := by rw [cho, ite_eq_left h0]
    rw [w0 hc, mul_zero, zero_div, norm_zero, ← q1, ← q2, ← q3] at K
    have e : (S : ℝ) / 2 + (j - S / 2) = 0 := by rw [h0]; push_cast; ring
    rw [e] at K
    have e' : ((j / ro S t j : ℝ) : ℂ) = 0 := by rw [h0]; simp
    rw [e']
    simp only [zero_div, Complex.ofReal_zero, zero_mul, add_zero] at K ⊢
    refine K.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    linarith [norm_nonneg (qv S κ g t (j - 1))]
  · obtain ⟨p1, p2, p3, p4⟩ := sites_prev (S := S) (t := t) h0
    have q4 : qv S κ g t (j - 1) = ((ro S t j / 2 : ℝ) : ℂ) ^ κ * g (ci t j - 1) (ck S t j) / ((cho S j : ℕ) : ℝ) := by
      have := rowN_add (S := S) (ci t j) (ck S t j) (-1) 0
      rw [add_zero, ← sub_eq_add_neg] at this
      rw [qv, p3, p4, this, r0, cho, ite_eq_right h0.ne', show (ro S t j + 1) / 2 + (((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 2 = ro S t j / 2 by push_cast; ring]
    rw [← q1, ← q2, ← q3, ← q4, show (S : ℝ) / 2 + (j - S / 2) = j by ring] at K
    exact K

/-- **The step to the north of a centre on the diagonal `j`.** -/
theorem qv_north (hS : 0 < S) (κ : ℤ) (hκ : 2 * κ = S + 4 + 2 * m + dn) (P : ℝ) (j : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ S) : ∃ (C : ℝ) (t₀ : ℕ), 0 ≤ C ∧
    ∀ t, t₀ ≤ t → ∀ (x : ℂ) (g : Fun), ‖x‖ ≤ P → Sol S m dn x g →
    ‖qv S κ g (t + 1) (j - 1) - qv S κ g t (j - 1) + (((S - j) / ro S t j : ℝ) : ℂ) * (qv S κ g t (j - 1) - qv S κ g t (j + 1)) +
      ((2 / ro S t j : ℝ) : ℂ) * x * qv S κ g (t + (j + 1) % 2) j‖ ≤
      C / ro S t j ^ 2 * (‖qv S κ g t (j - 1)‖ + ‖qv S κ g t (j + 1)‖ + ‖qv S κ g (t + (j + 1) % 2) j‖) := by
  have hκ' : (κ : ℝ) = (S : ℝ) / 2 + 2 + (dn : ℝ) / 2 + m := by
    have := congrArg (Int.cast (R := ℝ)) hκ
    push_cast at this; linarith
  have hjS : (j : ℝ) ≤ S := by exact_mod_cast hj
  obtain ⟨C, u₀, hC, hu₀, H⟩ := east_step (S / 2) (S / 2 - (j : ℝ)) (dn / 2) m P κ hκ' (by linarith)
  refine ⟨C, max ⌈u₀⌉₊ (|m| + |dn| + S + 2).toNat, hC, fun t ht x g hx hg => ?_⟩
  have ht1 : u₀ ≤ ro S t j := ((Nat.le_ceil u₀).trans (by exact_mod_cast (le_max_left _ _).trans ht)).trans (ro_pos S t j).1
  have ht2 : (|m| + |dn| + S + 2 : ℤ) ≤ t := by have := (le_max_right _ _).trans ht; omega
  have hon : OnGrid S m dn (ci t j) (ck S t j) := far_grid (by push_cast; omega) (by omega)
  have hk : 0 ≤ 2 * ck S t j + S % 2 := (abs_nonneg _).trans hon.2.1
  obtain ⟨-, E⟩ := hg.first hS hk hon
  obtain ⟨c1, c2⟩ := center_coord (S := S) t j
  obtain ⟨r1, r2, r3, r4⟩ := sites (S := S) t j
  obtain ⟨p1, p2, p3, p4⟩ := sites_prev (S := S) (t := t) hj0
  have r0 := rowN_center (S := S) t j
  have w0 : S.choose (j + 1) = 0 → g (ci t j) (ck S t j - 1) = 0 := fun h => by
    have hj1 : j = S := by
      by_contra h0
      exact (Nat.choose_pos (by omega : j + 1 ≤ S)).ne' h
    subst hj1
    refine hg.left.support _ _ fun hh => ?_
    have := (abs_le.1 hh.2.2.1).2
    unfold ci ck si sk at this
    push_cast at this
    omega
  have hb2 : (j : ℝ) * S.choose j = (S - j + 1) * S.choose (j - 1) := by
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have := Nat.choose_succ_right_eq S i
    have e : ((S - i : ℕ) : ℝ) = S - i := by push_cast [Nat.cast_sub (by omega : i ≤ S)]; rfl
    have h2 : ((S.choose (i + 1) : ℕ) : ℝ) * (i + 1) = S.choose i * (S - i) := by rw [← e]; exact_mod_cast this
    simp only [Nat.add_sub_cancel]
    push_cast
    linear_combination h2
  have hb1 : ((S : ℝ) - j) * (S - j + 1) * S.choose (j - 1) = j * (j + 1) * S.choose (j + 1) := by
    rcases hj.lt_or_eq with h | h
    · have := cho_two (S := S) (j := j) h
      rwa [cho, ite_eq_right (by omega)] at this
    · subst h; simp
  have E' := north_east E
  rw [c1, c2] at E'
  have K := H (ro S t j) ht1 x (g (ci t j) (ck S t j + 1)) (g (ci t j) (ck S t j - 1)) (g (ci t j - 1) (ck S t j)) (g (ci t j) (ck S t j))
    (S.choose (j - 1)) (S.choose (j + 1)) (S.choose j) hx (by exact_mod_cast (Nat.choose_pos (by omega : j - 1 ≤ S)).ne') (by exact_mod_cast (Nat.choose_pos hj).ne')
    (fun h => w0 (by exact_mod_cast h)) (by linear_combination -hb1) (by linear_combination hb2)
    (by rw [show (ro S t j + (S / 2 - j)) / 2 = (ro S t j - (j - S / 2)) / 2 by ring, show (ro S t j - (S / 2 - j)) / 2 = (ro S t j + (j - S / 2)) / 2 by ring]
        push_cast at E' ⊢; exact E')
  have q1 : qv S κ g (t + 1) (j - 1) = (((ro S t j + 2) / 2 : ℝ) : ℂ) ^ κ * g (ci t j) (ck S t j + 1) / ((S.choose (j - 1) : ℕ) : ℝ) := by
    have := rowN_add (S := S) (ci t j) (ck S t j) 0 1
    rw [add_zero] at this
    rw [qv, p1, p2, this, r0, show (ro S t j + 1) / 2 + (((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)) / 2 = (ro S t j + 2) / 2 by push_cast; ring]
  have q2 : qv S κ g t (j + 1) = ((ro S t j / 2 : ℝ) : ℂ) ^ κ * g (ci t j) (ck S t j - 1) / ((S.choose (j + 1) : ℕ) : ℝ) := by
    have := rowN_add (S := S) (ci t j) (ck S t j) 0 (-1)
    rw [add_zero, ← sub_eq_add_neg] at this
    rw [qv, r3, r4, this, r0, show (ro S t j + 1) / 2 + (((0 : ℤ) : ℝ) + ((-1 : ℤ) : ℝ)) / 2 = ro S t j / 2 by push_cast; ring]
  have q3 : qv S κ g (t + (j + 1) % 2) j = (((ro S t j + 1) / 2 : ℝ) : ℂ) ^ κ * g (ci t j) (ck S t j) / ((S.choose j : ℕ) : ℝ) := by
    rw [qv, ← ci, ← ck, r0]
  have q4 : qv S κ g t (j - 1) = ((ro S t j / 2 : ℝ) : ℂ) ^ κ * g (ci t j - 1) (ck S t j) / ((S.choose (j - 1) : ℕ) : ℝ) := by
    have := rowN_add (S := S) (ci t j) (ck S t j) (-1) 0
    rw [add_zero, ← sub_eq_add_neg] at this
    rw [qv, p3, p4, this, r0, show (ro S t j + 1) / 2 + (((-1 : ℤ) : ℝ) + ((0 : ℤ) : ℝ)) / 2 = ro S t j / 2 by push_cast; ring]
  rw [← q1, ← q2, ← q3, ← q4, show (S : ℝ) / 2 + (S / 2 - j) = S - j by ring] at K
  exact K

end TwoReflections.Left
