/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the inequality of the weights for the second chain.
-/
import VolumeGap.EqualWeightsWeights

namespace VolumeGap

/-- The coefficient of `κ`: `g (A² + A + 2c - 1) - 6/5 (A² + 2cA + 2c - 1)`, `g = 1/4 + d c + d`. -/
noncomputable def coreK (d c A : ℝ) : ℝ :=
  (1 / 4 + d * c + d) * (A ^ 2 + A + 2 * c - 1) - 6 / 5 * (A ^ 2 + 2 * c * A + 2 * c - 1)

section Core

variable {r d c m κ A : ℝ}

/-- `m` at its largest value. -/
lemma second_top (hr : 36 ≤ r) (hd : d * r = 1) (hc : 3 ≤ c) (hA : A = r ^ 2 - c) (hA1 : 1 ≤ A) :
    A * coreG r c + 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) ≤ A * (r ^ 2 + c) * (c / 6 + d * (c - 3) * c) := by
  have hd0 := d_pos hr hd
  have hd1 := d_le hr hd
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  have hc0 : 0 < c := by linarith
  have hn : 36 * r ≤ r ^ 2 := by nlinarith
  have hrc : 0 ≤ r * c := by positivity
  have hcc : 0 ≤ (c - 3) * c := mul_nonneg (by linarith) hc0.le
  have e : A * (r ^ 2 + c) * (c / 6 + d * (c - 3) * c) =
      A * ((r ^ 2 + c) * c / 6 + r * ((c - 3) * c) + c * d * ((c - 3) * c)) := by
    linear_combination (A * ((c - 3) * c)) * e1
  have e' : 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) = 3 / 10 * r ^ 2 + 6 / 5 * (r * c) := by
    linear_combination 6 / 5 * c * e1
  rw [e, e']
  have p : 0 ≤ c * d * ((c - 3) * c) := by positivity
  have q := mul_le_mul_of_nonneg_right hr hcc
  have base : coreG r c + r ^ 2 / 100 ≤ (r ^ 2 + c) * c / 6 + r * ((c - 3) * c) + c * d * ((c - 3) * c) := by
    unfold coreG
    nlinarith [mul_nonneg (by linarith : 0 ≤ c - 3) (by positivity : 0 ≤ r ^ 2)]
  by_cases h : c ≤ 200
  · have hA2 : 1000 ≤ A := by rw [hA]; nlinarith
    have k := mul_le_mul_of_nonneg_left base (by linarith : 0 ≤ A)
    have k2 : 1000 * (r ^ 2 / 100) ≤ A * (r ^ 2 / 100) := mul_le_mul_of_nonneg_right hA2 (by positivity)
    have k3 : r * c ≤ r * 200 := mul_le_mul_of_nonneg_left h (by linarith)
    nlinarith
  · push Not at h
    have base2 : coreG r c + (3 / 10 * r ^ 2 + 6 / 5 * (r * c)) ≤
        (r ^ 2 + c) * c / 6 + r * ((c - 3) * c) + c * d * ((c - 3) * c) := by
      unfold coreG
      have : r * (197 * c) ≤ r * ((c - 3) * c) := by gcongr; linarith
      nlinarith
    have k := mul_le_mul_of_nonneg_left base2 (by linarith : 0 ≤ A)
    have k2 : 3 / 10 * r ^ 2 + 6 / 5 * (r * c) ≤ A * (3 / 10 * r ^ 2 + 6 / 5 * (r * c)) :=
      le_mul_of_one_le_left (by positivity) hA1
    nlinarith

/-- Small columns: only the first term. -/
lemma second_small (hr : 36 ≤ r) (hd : d * r = 1) (hc : 2 ≤ c) (hcr : c ≤ r) (hA : A = r ^ 2 - c)
    (hκ : 0 ≤ κ) (k2 : κ ≤ c ^ 2) :
    A ^ 2 * coreG r c + 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) ≤
      A ^ 2 * (r ^ 2 + c) * (c / 6) + κ * coreK d c A := by
  have hd0 := d_pos hr hd
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  have hc0 : 0 < c := by linarith
  have hn : 36 * r ≤ r ^ 2 := by nlinarith
  have hA1 : 35 * r ≤ A := by linarith
  have hA0 : 0 < A := by linarith
  have h35 : 35 * c ≤ A := by linarith
  have hK : -(6 / 5 * (1.1 * A ^ 2)) ≤ coreK d c A := by
    unfold coreK
    have : 0 ≤ (1 / 4 + d * c + d) * (A ^ 2 + A + 2 * c - 1) := by
      refine mul_nonneg (by positivity) (by nlinarith)
    have h1 : 2 * c * A ≤ 2 / 35 * A ^ 2 := by nlinarith
    have h2 : 2 * c ≤ 1 / 35 * A ^ 2 := by nlinarith
    nlinarith
  have hκK : -(1.32 * A ^ 2 * c ^ 2) ≤ κ * coreK d c A := by
    have a := mul_le_mul_of_nonneg_left hK hκ
    have b := mul_le_mul_of_nonneg_right k2 (by positivity : 0 ≤ 6 / 5 * (1.1 * A ^ 2))
    nlinarith
  have hf : 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) ≤ A ^ 2 * (r ^ 2 / 100) := by
    have : 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) ≤ A * (r ^ 2 / 100) := by
      have h3 : r ^ 2 * (1 / 4 + d * c) ≤ r ^ 2 * (5 / 4) := by
        have : d * c ≤ d * r := mul_le_mul_of_nonneg_left hcr hd0.le
        gcongr; linarith
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hA0.le]
  have base : coreG r c + r ^ 2 / 100 + 1.32 * c ^ 2 ≤ (r ^ 2 + c) * (c / 6) := by
    unfold coreG
    have h4 : 36 * (r * c) ≤ r ^ 2 * c := by nlinarith
    have h5 : c ^ 2 ≤ r * c := by nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ A ^ 2)
  nlinarith

/-- The lower bound of `coreK` for `r ≤ c ≤ 0.85 n`. -/
lemma coreK_lower (hr : 36 ≤ r) (hd : d * r = 1) (hcr : r ≤ c) (hA : A = r ^ 2 - c)
    (h : d * c ≤ 0.85 * r) : A ^ 2 * (d * c / 2 - 0.95) ≤ coreK d c A := by
  have hd0 := d_pos hr hd
  obtain ⟨x, hx⟩ : ∃ x, x = d * c := ⟨_, rfl⟩
  have hcx : c = x * r := by rw [hx]; linear_combination (-c) * hd
  have hx1 : 1 ≤ x := by rw [hx]; nlinarith
  unfold coreK
  rw [← hx] at h ⊢
  have hc0 : 0 < c := by linarith
  have hA2 : 0.15 * r ^ 2 ≤ A := by rw [hA, hcx]; nlinarith
  have hA5 : 5.4 * r ≤ A := by nlinarith
  have h3 : 2.4 * c ≤ 4 / 9 * x * A := by
    rw [hcx]; nlinarith [mul_le_mul_of_nonneg_left hA5 (by linarith : 0 ≤ x)]
  have h4 := mul_le_mul_of_nonneg_right h3 (by linarith : 0 ≤ A)
  have hrest : 0 ≤ d * (A ^ 2 + A + 2 * c - 1) := mul_nonneg hd0.le (by nlinarith)
  have h5 : 0 ≤ (x + 1 / 4 - 1.2) * (2 * c - 1) := mul_nonneg (by linarith) (by linarith)
  nlinarith [mul_nonneg (by linarith : 0 ≤ x) (sq_nonneg A)]

/-- The lower bound of `coreK` for `c ≥ 0.85 n`. -/
lemma coreK_top (hr : 36 ≤ r) (hd : d * r = 1) (hA1 : 1 ≤ A)
    (h1 : 0.85 * r ≤ d * c) : 2 * A ^ 2 ≤ coreK d c A := by
  have hd0 := d_pos hr hd
  obtain ⟨x, hx⟩ : ∃ x, x = d * c := ⟨_, rfl⟩
  have hcx : c = x * r := by rw [hx]; linear_combination (-c) * hd
  unfold coreK
  rw [← hx] at h1 ⊢
  have h2 : 30 ≤ x := by linarith
  have hc0 : 0 < c := by rw [hcx]; positivity
  have hc1 : 1 ≤ c := by rw [hcx]; nlinarith
  have hp : 0 < x - 2.95 := by linarith
  have disc : (1.2 * c) ^ 2 ≤ (x - 2.95) * (2 * c * (x - 0.95)) := by
    have : 0.72 * c ≤ (x - 2.95) * (x - 0.95) := by rw [hcx]; nlinarith
    nlinarith
  have sq1 : 2.4 * c * A ≤ (x - 2.95) * A ^ 2 + 2 * c * (x - 0.95) := by
    have : 0 ≤ ((x - 2.95) * A - 1.2 * c) ^ 2 := sq_nonneg _
    by_contra hcon
    push Not at hcon
    nlinarith [mul_lt_mul_of_pos_left hcon hp]
  have hrest : 0 ≤ d * (A ^ 2 + A + 2 * c - 1) := mul_nonneg hd0.le (by nlinarith)
  nlinarith

set_option maxHeartbeats 800000 in
/-- The reduced inequality of the second chain. -/
theorem second_ineq (hr : 36 ≤ r) (hd : d * r = 1) (hc : 2 ≤ c) (hA : A = r ^ 2 - c) (hA1 : 1 ≤ A)
    (hm0 : 0 ≤ m) (hκ : 0 ≤ κ) (k1 : c * (c - m - 3) ≤ κ) (k2 : κ ≤ c ^ 2) :
    A ^ 2 * coreG r c + 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) ≤
      A ^ 2 * (r ^ 2 + c) * (c / 6 + d * m * c) + κ * coreK d c A := by
  have hd0 := d_pos hr hd
  have hd1 := d_le hr hd
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  have hc0 : 0 < c := by linarith
  have hA0 : 0 < A := by linarith
  have hn : 36 * r ≤ r ^ 2 := by nlinarith
  have hS : 0 ≤ A ^ 2 * (r ^ 2 + c) * (d * c) := by positivity
  by_cases hcr : c ≤ r
  · have := second_small hr hd hc hcr hA hκ k2
    have := mul_nonneg hm0 hS
    nlinarith
  push Not at hcr
  -- the bound at `m = 0` for a lower bound `A² y` of the coefficient of `κ`
  have hc36 : 36 ≤ c := by linarith
  have final : ∀ y : ℝ, A ^ 2 * y ≤ coreK d c A → 0 ≤ y →
      coreG r c + 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) ≤ A * 0 + (r ^ 2 + c) * c / 6 + c * (c - 3) * y +
        (6 / 5 * (r ^ 2 * (1 / 4 + d * c)) - 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) / A) →
      A ^ 2 * coreG r c + 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) ≤
        A ^ 2 * (r ^ 2 + c) * (c / 6 + d * m * c) + κ * coreK d c A := by
    intro y hy hy0 hb
    have hK0 : 0 ≤ coreK d c A := (by positivity : 0 ≤ A ^ 2 * y).trans hy
    have top := mul_le_mul_of_nonneg_left (second_top hr hd (by linarith) hA hA1) hA0.le
    by_cases hm : c - 3 ≤ m
    · have a1 := mul_le_mul_of_nonneg_right hm hS
      have a2 := mul_nonneg hκ hK0
      nlinarith
    push Not at hm
    have h0 : A ^ 2 * coreG r c + 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) ≤
        A ^ 2 * (r ^ 2 + c) * (c / 6) + c * (c - 3) * (A ^ 2 * y) := by
      have h := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ A ^ 2)
      have e : A ^ 2 * (6 / 5 * (r ^ 2 * (1 / 4 + d * c)) / A) = 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) := by
        field_simp
      nlinarith
    have h := endpoint_le (m := m) (M := c - 3)
      (s := A ^ 2 * (r ^ 2 + c) * (d * c) - c * (A ^ 2 * y)) h0
      ((le_of_eq (by ring)).trans (top.trans (le_of_eq (by ring)))) hm0 hm.le
    have a3 := mul_le_mul_of_nonneg_right k1 (by positivity : 0 ≤ A ^ 2 * y)
    have a4 := mul_le_mul_of_nonneg_left hy hκ
    nlinarith
  obtain ⟨x, hx⟩ : ∃ x, x = d * c := ⟨_, rfl⟩
  have hcx : c = x * r := by rw [hx]; linear_combination (-c) * hd
  have hx1 : 1 ≤ x := by rw [hx]; nlinarith
  have hnf : r ^ 2 * (1 / 4 + d * c) = r ^ 2 / 4 + r * c := by linear_combination c * e1
  have hrc : 0 ≤ r * c := by positivity
  by_cases hx2 : d * c ≤ 0.85 * r
  · have hK := coreK_lower hr hd hcr.le hA hx2
    have hA2 : 100 ≤ A := by
      rw [← hx] at hx2
      have : 0.15 * r ^ 2 ≤ A := by rw [hA, hcx]; nlinarith
      nlinarith
    have hdiv : 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) / A ≤ (r ^ 2 / 4 + r * c) / 80 := by
      rw [hnf, div_le_iff₀ hA0]
      have : 0 ≤ r ^ 2 / 4 + r * c := by positivity
      nlinarith
    have hcn : 36 * (r * c) ≤ r ^ 2 * c := by nlinarith
    have z2 : 36 * r ^ 2 ≤ r ^ 2 * c := by nlinarith [mul_le_mul_of_nonneg_left hc36 (sq_nonneg r)]
    have z3 : 36 * r ≤ r * c := by nlinarith
    have z4 : 36 * c ≤ r * c := by nlinarith
    have hc2 : c ^ 2 = x * (r * c) := by rw [sq]; nth_rw 1 [hcx]; ring
    by_cases hy : 0 ≤ d * c / 2 - 0.95
    · refine final _ hK hy ?_
      rw [← hx] at hy ⊢
      rw [← hx] at hdiv
      have b1 : 0.9 * c ^ 2 * (x / 2 - 0.95) ≤ c * (c - 3) * (x / 2 - 0.95) :=
        mul_le_mul_of_nonneg_right (by nlinarith) hy
      have b2 : -(1.6 * (r * c)) ≤ c ^ 2 * (0.45 * x - 1.69) := by
        rw [hc2]
        have : -1.6 ≤ x * (0.45 * x - 1.69) := by nlinarith [sq_nonneg (x - 1.88)]
        have := mul_le_mul_of_nonneg_right this hrc
        linarith
      unfold coreG
      generalize 6 / 5 * (r ^ 2 * (1 / 4 + x)) / A = Z at hdiv ⊢
      have z1 := sq_nonneg c
      linarith
    · push Not at hy
      have hK' := mul_le_mul_of_nonneg_left hK hκ
      have b1 : c ^ 2 * (A ^ 2 * (d * c / 2 - 0.95)) ≤ κ * (A ^ 2 * (d * c / 2 - 0.95)) :=
        mul_le_mul_of_nonpos_right k2 (mul_nonpos_of_nonneg_of_nonpos (by positivity) hy.le)
      have b3 := mul_nonneg hm0 hS
      have base : coreG r c + (r ^ 2 / 4 + r * c) / 80 ≤ (r ^ 2 + c) * (c / 6) + c ^ 2 * (d * c / 2 - 0.95) := by
        rw [← hx] at hy ⊢
        have b2 : -(1.9 * (r * c)) ≤ c ^ 2 * (x / 2 - 1.95 + 1 / 6) := by
          rw [hc2]
          have : -1.9 ≤ x * (x / 2 - 1.95 + 1 / 6) := by nlinarith [sq_nonneg (x - 1.78)]
          have := mul_le_mul_of_nonneg_right this hrc
          linarith
        unfold coreG
        have z1 := sq_nonneg c
        linarith
      have h := mul_le_mul_of_nonneg_left base (by positivity : 0 ≤ A ^ 2)
      have hdiv' : 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) ≤ A ^ 2 * ((r ^ 2 / 4 + r * c) / 80) := by
        have := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ A ^ 2)
        have e : A ^ 2 * (6 / 5 * (r ^ 2 * (1 / 4 + d * c)) / A) = 6 / 5 * (A * (r ^ 2 * (1 / 4 + d * c))) := by
          field_simp
        linarith
      linarith
  · push Not at hx2
    refine final 2 ((mul_comm _ _).le.trans (coreK_top hr hd hA1 hx2.le)) (by norm_num) ?_
    have hdiv : 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) / A ≤ 6 / 5 * (r ^ 2 / 4 + r * c) := by
      rw [hnf, div_le_iff₀ hA0]
      exact le_mul_of_one_le_right (by positivity) hA1
    rw [← hx] at hx2
    have b1 : 30 * (r * c) ≤ c ^ 2 := by
      have hc2 : c ^ 2 = x * (r * c) := by rw [sq]; nth_rw 1 [hcx]; ring
      rw [hc2]; exact mul_le_mul_of_nonneg_right (by linarith) hrc
    have z2 : 36 * r ^ 2 ≤ r ^ 2 * c := by nlinarith [mul_le_mul_of_nonneg_left hc36 (sq_nonneg r)]
    have z3 : 36 * r ≤ r * c := by nlinarith
    have z4 : 36 * c ≤ r * c := by nlinarith
    have z5 : 36 * c ≤ c ^ 2 := by nlinarith
    unfold coreG
    generalize 6 / 5 * (r ^ 2 * (1 / 4 + d * c)) / A = Z at hdiv ⊢
    linarith

end Core

end VolumeGap
