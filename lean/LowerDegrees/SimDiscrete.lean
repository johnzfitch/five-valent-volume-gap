/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 4.2: the array `n^{-1/2} φ(l/n)`, its
differences, and the cutoff in `n`.
-/
import LowerDegrees.SimTaylor

namespace LowerDegrees

open Finset Polynomial

/-- The array `n^{-1/2} φ(l/n)`, `l ≤ n`. It vanishes at `n = 0`. -/
noncomputable def simE (φ : ℝ[X]) (n l : ℕ) : ℝ :=
  if l ≤ n then 1 / √(n : ℝ) * φ.eval ((l : ℝ) / n) else 0

/-- `F̂(l/n)`, `l ≤ n`. -/
noncomputable def simGE (φ : ℝ[X]) (n l : ℕ) : ℝ := if l ≤ n then (simG φ).eval ((l : ℝ) / n) else 0

theorem simE_zero (φ : ℝ[X]) (l : ℕ) : simE φ 0 l = 0 := by simp [simE]

theorem simE_of_lt (φ : ℝ[X]) {n l : ℕ} (h : n < l) : simE φ n l = 0 := by
  rw [simE, ite_eq_right (by omega)]

theorem simE_bound (φ : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n l : ℕ, |simE φ n l| ≤ C * (1 / √(n : ℝ)) := by
  obtain ⟨B, hB, h⟩ := simPoly_bound φ
  refine ⟨B, hB, fun n l => ?_⟩
  unfold simE
  split_ifs with hl
  · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / √(n : ℝ)), mul_comm]
    refine mul_le_mul_of_nonneg_right (h _ ?_) (by positivity)
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)).trans (by norm_num)
  · rw [abs_zero]; positivity

theorem simGE_bound (φ : ℝ[X]) : ∃ C : ℝ, 0 ≤ C ∧ ∀ n l : ℕ, |simGE φ n l| ≤ C := by
  obtain ⟨B, hB, h⟩ := simPoly_bound (simG φ)
  refine ⟨B, hB, fun n l => ?_⟩
  unfold simGE
  split_ifs with hl
  · refine h _ ?_
    rw [abs_of_nonneg (by positivity)]
    exact (div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)).trans (by norm_num)
  · rwa [abs_zero]

/-- The scales at `n - 1` and `n + 1` in terms of `w = n^{-1/2}`, `v = 1/n`. -/
theorem sim_pred_eval (φ : ℝ[X]) {n l : ℕ} (hn : 2 ≤ n) :
    1 / √((n - 1 : ℕ) : ℝ) * φ.eval ((l : ℝ) / (n - 1 : ℕ)) = 1 / √(n : ℝ) *
      (1 / √(1 - 1 / (n : ℝ)) * φ.eval ((l : ℝ) / n / (1 - 1 / (n : ℝ)))) := by
  have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have e : ((n - 1 : ℕ) : ℝ) = n * (1 - 1 / (n : ℝ)) := by
    rw [Nat.cast_sub (by omega)]; push_cast; field_simp
  have h1 : 0 < 1 - 1 / (n : ℝ) := by
    rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [e, Real.sqrt_mul (by linarith), div_div]
  have := (Real.sqrt_pos.2 h1).ne'
  have := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < n)).ne'
  field_simp

theorem sim_succ_eval (φ : ℝ[X]) {n l : ℕ} (hn : 1 ≤ n) (hl : 1 ≤ l) :
    1 / √((n + 1 : ℕ) : ℝ) * φ.eval (((l - 1 : ℕ) : ℝ) / (n + 1 : ℕ)) = 1 / √(n : ℝ) *
      (1 / √(1 + 1 / (n : ℝ)) * φ.eval (((l : ℝ) / n - 1 / n) / (1 + 1 / (n : ℝ)))) := by
  have n0 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have e : ((n + 1 : ℕ) : ℝ) = n * (1 + 1 / (n : ℝ)) := by push_cast; field_simp
  have h1 : 0 < 1 + 1 / (n : ℝ) := by positivity
  have e2 : ((l - 1 : ℕ) : ℝ) / (n * (1 + 1 / (n : ℝ))) = ((l : ℝ) / n - 1 / n) / (1 + 1 / (n : ℝ)) := by
    rw [Nat.cast_sub hl, ← div_div]; push_cast; rw [sub_div]
  rw [e, e2, Real.sqrt_mul (by linarith)]
  have := (Real.sqrt_pos.2 h1).ne'
  have := (Real.sqrt_pos.2 (by linarith : (0 : ℝ) < n)).ne'
  field_simp

/-- All local bounds of the array, for a polynomial with a zero of order three at one. -/
structure SimLocal (φ : ℝ[X]) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  size : ∀ n l : ℕ, |simE φ n l| ≤ C * (1 / √(n : ℝ))
  sizeG : ∀ n l : ℕ, |simGE φ n l| ≤ C
  pred_size : ∀ n l : ℕ, 1 ≤ n → |simE φ (n - 1) l| ≤ C * (1 / √(n : ℝ))
  succ_size : ∀ n l : ℕ, 1 ≤ n → |simE φ (n + 1) l| ≤ C * (1 / √(n : ℝ))
  pred : ∀ n l : ℕ, 1 ≤ n → |simE φ (n - 1) l - simE φ n l| ≤ C * (1 / √(n : ℝ) * (1 / n))
  succ : ∀ n l : ℕ, 1 ≤ n → 1 ≤ l →
    |simE φ (n + 1) (l - 1) - simE φ n l| ≤ C * (1 / √(n : ℝ) * (1 / n))
  second : ∀ n l : ℕ, 1 ≤ n → 1 ≤ l →
    |simE φ (n - 1) l - simE φ n l + simE φ (n + 1) (l - 1) - simE φ n (l - 1) -
      1 / √(n : ℝ) * (1 / n) ^ 2 * simGE φ n l| ≤ C * (1 / √(n : ℝ) * (1 / n) ^ 3)

theorem sim_pred_size {φ : ℝ[X]} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n l : ℕ, |simE φ n l| ≤ B * (1 / √(n : ℝ)))
    {n : ℕ} (l : ℕ) (hn : 1 ≤ n) : |simE φ (n - 1) l| ≤ 2 * B * (1 / √(n : ℝ)) := by
  rcases hn.eq_or_lt with rfl | hn
  · simp [simE_zero]; positivity
  · refine (h _ _).trans ?_
    have n0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have m0 : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have : √(n : ℝ) ≤ 2 * √((n - 1 : ℕ) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt m0.le]
      have : (n : ℝ) ≤ 4 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 4 * (n - 1))
      linarith
    have h2 : 1 / √((n - 1 : ℕ) : ℝ) ≤ 2 * (1 / √(n : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 m0) (Real.sqrt_pos.2 n0)]; linarith
    nlinarith

theorem sim_succ_size {φ : ℝ[X]} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n l : ℕ, |simE φ n l| ≤ B * (1 / √(n : ℝ)))
    {n : ℕ} (l : ℕ) (hn : 1 ≤ n) : |simE φ (n + 1) l| ≤ B * (1 / √(n : ℝ)) := by
  refine (h _ _).trans (mul_le_mul_of_nonneg_left ?_ hB)
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  exact one_div_le_one_div_of_le (Real.sqrt_pos.2 n0) (Real.sqrt_le_sqrt (by push_cast; linarith))

theorem simLocal_exists {φ q : ℝ[X]} (hφ : φ = (1 - X) ^ 3 * q) : ∃ C, SimLocal φ C := by
  obtain ⟨B, hB, b1⟩ := simE_bound φ
  obtain ⟨B', hB', b2⟩ := simGE_bound φ
  obtain ⟨Q, hQ, bq⟩ := simPoly_bound q
  obtain ⟨K₁, hK₁, k1⟩ := simPoly_first φ
  obtain ⟨K₂, hK₂, k2⟩ := simPoly_second φ
  -- the values just outside and just inside the edge
  have edge : ∀ h : ℝ, |h| ≤ 2 → |φ.eval (1 + h)| ≤ Q * |h| ^ 3 := by
    intro h hh
    rw [hφ]
    simp only [eval_mul, eval_pow, eval_sub, eval_one, eval_X]
    rw [show (1 : ℝ) - (1 + h) = -h by ring, abs_mul, abs_pow, abs_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (bq _ ((abs_add_le _ _).trans (by simp; linarith))) (by positivity)
  have one0 : φ.eval 1 = 0 := by rw [hφ]; simp
  have Z : ∀ n l : ℕ, n ≤ l → simE φ n l = 0 := by
    intro n l h
    rcases h.eq_or_lt with rfl | h
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact simE_zero _ _
      · rw [simE, ite_eq_left le_rfl, div_self (by positivity), one0, mul_zero]
    · exact simE_of_lt φ h
  have edge2 : ∀ n : ℕ, 1 ≤ n → |simE φ (n + 1) n| ≤ Q * (1 / √(n : ℝ) * (1 / n) ^ 3) := by
    intro n hn
    have n0 : (0 : ℝ) < n := by exact_mod_cast hn
    have e : (n : ℝ) / ((n + 1 : ℕ) : ℝ) = 1 + -(1 / ((n + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
    have hle : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / n :=
      one_div_le_one_div_of_le n0 (by push_cast; linarith)
    have h1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      rw [div_le_one (by positivity)]; push_cast; linarith
    have h0 : 0 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    rw [simE, ite_eq_left (by omega), e, abs_mul, abs_of_nonneg (by positivity), mul_left_comm]
    refine mul_le_mul ?_ ((edge _ (by rw [abs_neg, abs_of_nonneg h0]; linarith)).trans ?_)
      (abs_nonneg _) (by positivity)
    · exact one_div_le_one_div_of_le (Real.sqrt_pos.2 n0) (Real.sqrt_le_sqrt (by push_cast; linarith))
    · rw [abs_neg, abs_of_nonneg h0]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 hle 3) hQ
  set T := 6 * B + B' + K₁ + K₂ + 16 * Q with hT
  have psize := fun n l hn => sim_pred_size hB b1 (n := n) l hn
  have ssize := fun n l hn => sim_succ_size hB b1 (n := n) l hn
  -- the comparison of the array at `n - 1` with the polynomial
  have cmp : ∀ n l : ℕ, 2 ≤ n → l ≤ n → |simE φ (n - 1) l - 1 / √(n : ℝ) *
      (1 / √(1 - 1 / (n : ℝ)) * φ.eval ((l : ℝ) / n / (1 - 1 / (n : ℝ))))| ≤
      16 * Q * (1 / √(n : ℝ) * (1 / n) ^ 3) := by
    intro n l hn hl
    have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn
    rcases hl.lt_or_eq with hl | rfl
    · rw [← sim_pred_eval φ hn, simE, ite_eq_left (by omega), sub_self, abs_zero]; positivity
    · rw [simE_of_lt φ (by omega), zero_sub, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
      rw [mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      set v := 1 / (l : ℝ) with hv
      have v0 : 0 < v := by positivity
      have v1 : v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) n0
      have h1 : 0 < 1 - v := by linarith
      have e : (l : ℝ) / l / (1 - v) = 1 + v / (1 - v) := by
        rw [div_self (by linarith)]; field_simp; ring
      have hh : |v / (1 - v)| ≤ 2 * v := by
        rw [abs_of_pos (by positivity), div_le_iff₀ h1]; nlinarith
      have s1 : 1 / √(1 - v) ≤ 2 := by
        rw [div_le_iff₀ (Real.sqrt_pos.2 h1)]
        have : 1 / 2 ≤ √(1 - v) := by
          rw [Real.le_sqrt (by norm_num) h1.le]; linarith
        linarith
      rw [e, abs_mul, abs_of_nonneg (by positivity)]
      calc 1 / √(1 - v) * |φ.eval (1 + v / (1 - v))| ≤ 2 * (Q * (2 * v) ^ 3) := by
            refine mul_le_mul s1 ((edge _ (by linarith)).trans ?_) (abs_nonneg _) (by norm_num)
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hh 3) hQ
        _ = _ := by ring
  refine ⟨T, by positivity, fun n l => ?_, fun n l => ?_, fun n l hn => ?_, fun n l hn => ?_, fun n l hn => ?_,
    fun n l hn hl => ?_, fun n l hn hl => ?_⟩
  · exact (b1 n l).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (b2 n l).trans (by linarith)
  · exact (psize n l hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · exact (ssize n l hn).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  all_goals
    have hw : 0 < 1 / √(n : ℝ) := by
      have : (0 : ℝ) < n := by exact_mod_cast hn
      positivity
    rcases hn.eq_or_lt with rfl | hn2
  · have := (abs_sub _ _).trans (add_le_add (psize 1 l le_rfl) (b1 1 l))
    refine this.trans ?_
    simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one]
    linarith
  · set w := 1 / √(n : ℝ)
    set v := 1 / (n : ℝ) with hv
    have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have v0 : 0 < v := by positivity
    have v1 : v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) n0
    rcases le_or_gt l n with hl | hl
    · have y1 : (l : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl) (by positivity)
      have h1 := cmp n l hn2 hl
      have h2 := k1 v (-v) 0 (l / n) v0.le v1 (by rw [abs_neg, abs_of_pos v0]) (by simpa using v0.le)
        (by positivity) y1
      rw [add_zero, ← sub_eq_add_neg] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hw.le
      rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw] at h3
      have e : simE φ n l = w * φ.eval ((l : ℝ) / n) := by rw [simE, ite_eq_left hl]
      rw [e]
      have h4 := (abs_add_le _ _).trans (add_le_add h1 h3)
      refine (le_of_eq (congrArg _ (by ring))).trans (h4.trans ?_)
      have : v ^ 3 ≤ v := by nlinarith [mul_pos v0 v0]
      have := mul_le_mul_of_nonneg_left this hw.le
      have wv : 0 ≤ w * v := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this hQ]
    · rw [simE_of_lt φ (by omega), simE_of_lt φ hl]; simp; positivity
  · have := (abs_sub _ _).trans (add_le_add (ssize 1 (l - 1) le_rfl) (b1 1 l))
    refine this.trans ?_
    simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one]
    linarith
  · set w := 1 / √(n : ℝ)
    set v := 1 / (n : ℝ) with hv
    have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have v0 : 0 < v := by positivity
    have v1 : v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) n0
    have wv : 0 ≤ w * v := by positivity
    rcases le_or_gt l n with hl1 | hl1
    · have y1 : (l : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl1) (by positivity)
      have h2 := k1 v v (-v) (l / n) v0.le v1 (by rw [abs_of_pos v0]) (by rw [abs_neg, abs_of_pos v0])
        (by positivity) y1
      rw [← sub_eq_add_neg] at h2
      have h3 := mul_le_mul_of_nonneg_left h2 hw.le
      rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw] at h3
      have e : simE φ n l = w * φ.eval ((l : ℝ) / n) := by rw [simE, ite_eq_left hl1]
      rw [e, simE, ite_eq_left (by omega), sim_succ_eval φ hn hl]
      refine (le_of_eq (congrArg _ (by ring))).trans (h3.trans ?_)
      nlinarith
    · rcases (Nat.succ_le_of_lt hl1).eq_or_lt with rfl | hl2
      · rw [simE_of_lt φ (Nat.lt_succ_self n), sub_zero, Nat.succ_sub_one]
        refine (edge2 n hn).trans ?_
        have : v ^ 3 ≤ v := by nlinarith [mul_pos v0 v0]
        have := mul_le_mul_of_nonneg_left this hw.le
        nlinarith [mul_le_mul_of_nonneg_left this hQ]
      · rw [Z _ _ (by omega), simE_of_lt φ hl1]; simp; positivity
  · have h1 := abs_sub (simE φ (1 - 1) l - simE φ 1 l + simE φ (1 + 1) (l - 1) - simE φ 1 (l - 1))
      (simGE φ 1 l)
    have h2 := abs_sub (simE φ (1 - 1) l - simE φ 1 l + simE φ (1 + 1) (l - 1)) (simE φ 1 (l - 1))
    have h3 := abs_add_le (simE φ (1 - 1) l - simE φ 1 l) (simE φ (1 + 1) (l - 1))
    have h4 := abs_sub (simE φ (1 - 1) l) (simE φ 1 l)
    have g1 := psize 1 l le_rfl
    have g2 := ssize 1 (l - 1) le_rfl
    have g3 := b1 1 l
    have g4 := b1 1 (l - 1)
    have g5 := b2 1 l
    simp only [Nat.cast_one, Real.sqrt_one, div_one, mul_one, one_pow, one_mul] at *
    linarith
  · set w := 1 / √(n : ℝ)
    set v := 1 / (n : ℝ) with hv
    have n0 : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    have v0 : 0 < v := by positivity
    have v1 : v ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) n0
    have wv : 0 ≤ w * v ^ 3 := by positivity
    rcases le_or_gt l n with hl1 | hl1
    · have y1 : (l : ℝ) / n ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hl1) (by positivity)
      have h1 := cmp n l hn2 hl1
      have h2 := k2 v (l / n) v0.le v1 (by positivity) y1
      have h3 := mul_le_mul_of_nonneg_left h2 hw.le
      rw [← abs_of_pos hw, ← abs_mul, abs_of_pos hw] at h3
      have e : simE φ n l = w * φ.eval ((l : ℝ) / n) := by rw [simE, ite_eq_left hl1]
      have e1 : simE φ n (l - 1) = w * φ.eval ((l : ℝ) / n - v) := by
        rw [simE, ite_eq_left (by omega), Nat.cast_sub hl, sub_div, Nat.cast_one]
      have e2 : simE φ (n + 1) (l - 1) = w * (1 / √(1 + v) * φ.eval (((l : ℝ) / n - v) / (1 + v))) := by
        rw [simE, ite_eq_left (by omega), sim_succ_eval φ hn hl]
      rw [e, e1, e2, simGE, ite_eq_left hl1]
      have h4 := (abs_add_le _ _).trans (add_le_add h1 h3)
      refine (le_of_eq (congrArg _ (by ring))).trans (h4.trans ?_)
      have a1 : 0 ≤ (6 * B + B' + K₁) * (w * v ^ 3) := by positivity
      rw [hT]; linarith
    · have hG : simGE φ n l = 0 := by rw [simGE, ite_eq_right (by omega)]
      rw [hG, Z _ _ (by omega : n - 1 ≤ l), Z _ _ hl1.le, Z n (l - 1) (by omega)]
      rcases (Nat.succ_le_of_lt hl1).eq_or_lt with rfl | hl2
      · rw [Nat.succ_sub_one]
        have := edge2 n hn
        have a1 : 0 ≤ (6 * B + B' + K₁ + K₂ + 15 * Q) * (w * v ^ 3) := by positivity
        simp only [sub_zero, zero_add, mul_zero]
        refine this.trans ?_
        rw [hT]; linarith
      · rw [Z _ _ (by omega)]; simp; positivity

end LowerDegrees
