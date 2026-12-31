/-
"The Cost of Lower Degrees in the Five-Spin Problem", Section 6: one step of the transfer against the frozen
model of Lemma 2.1, when the arguments may fall below one half and the scale varies along the chain.
-/
import LowerDegrees.EndsFar
import LowerDegrees.FirstNear

namespace LowerDegrees

open SharpSlope
open FirstStep (fstW fstW_bounds fstW_in fstW_out)

/-- The additional hypotheses near the degree `r`. -/
structure EndsClose (r : ℕ) (C Λ : ℝ) (y B : ℕ → ℝ) : Prop where
  Λ0 : 0 ≤ Λ
  zero : |2 * B 0 - 1| ≤ C * y 0
  lip : ∀ i ≤ r, 1 / y 0 ≤ 1 / y i + Λ * i

namespace EndsStep
variable {m k e r : ℕ} {C c σ Λ c₀ : ℝ} {y A B Q Φ : ℕ → ℝ}

theorem close (h : EndsStep m k e r C c σ y A B Q Φ) (hc : EndsClose r C Λ y B) (h1 : 6 * C * c₀ ≤ 1)
    (h2 : 2 * Λ * c₀ ≤ 1) {j : ℕ} (hj : j ≤ r + 1) (s1 : y 0 * j ≤ c₀) :
    |A j - (j + (2 * k + 1)) / (2 * j + (2 * k + 1))| ≤ C * y 0 ∧ |B j - 1 / 2| ≤ C * y 0 := by
  have c1 := h.C1
  have p := h.y_pos 0 (Nat.zero_le r)
  have j0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  constructor
  · rw [abs_of_nonneg (by linarith [(h.A_lo j hj).1])]
    have a := h.A_up j hj
    have s := mul_le_mul_of_nonneg_left (h.σy 0 (Nat.zero_le r)) j0
    have e : (j : ℝ) * (C * y 0) ^ 2 = C * y 0 * (C * (y 0 * j)) := by ring
    have : C * (y 0 * j) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ C); nlinarith
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ C * y 0)
    linarith
  · have e : |B j - 1 / 2| = |2 * B j - 1| / 2 := by
      rw [show 2 * B j - 1 = 2 * (B j - 1 / 2) by ring, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]; ring
    rw [e]
    rcases Nat.eq_zero_or_pos j with rfl | hj1
    · have := hc.zero
      have : 0 ≤ C * y 0 := by positivity
      linarith
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj1
      have b := h.B_near i (by omega)
      have yp := h.y_pos i (by omega)
      have l := hc.lip i (by omega)
      have y2 : y i ≤ 2 * y 0 := by
        push_cast at s1
        have q : Λ * i * (2 * y 0) ≤ 1 := by
          have := mul_le_mul_of_nonneg_left (by nlinarith : y 0 * i ≤ c₀) hc.Λ0
          linarith
        have q1 : 1 / (2 * y 0) ≤ 1 / y i := by
          have e1 : 1 / y 0 = 2 * (1 / (2 * y 0)) := by field_simp
          have e2 : Λ * i ≤ 1 / (2 * y 0) := by rw [le_div_iff₀ (by positivity)]; exact q
          linarith
        exact (one_div_le_one_div (by positivity) yp).1 q1
      have := mul_le_mul_of_nonneg_left y2 (by linarith : 0 ≤ C)
      linarith

theorem close_D (h : EndsStep m k e r C c σ y A B Q Φ) (hc : EndsClose r C Λ y B) (h1 : 6 * C * c₀ ≤ 1)
    (h2 : 2 * Λ * c₀ ≤ 1) {j : ℕ} (hj : j ≤ r + 1) (s0 : y 0 ≤ c₀) (s1 : y 0 * j ≤ c₀) :
    1 / 4 ≤ fstD A B j ∧ |fstD A B j - firstD k j| ≤ 4 * C * y 0 := by
  obtain ⟨a, b⟩ := h.close hc h1 h2 hj s1
  have c1 := h.C1
  have p := h.y_pos 0 (Nat.zero_le r)
  have cy : C * y 0 ≤ 1 / 6 := by
    have := mul_le_mul_of_nonneg_left s0 (by linarith : 0 ≤ C); linarith
  have a1 := h.A_half hj
  have b1 := h.B_lo j hj
  have b2 := abs_le.1 b
  have a0 := firstA_half k j
  have d0 := firstD_half k j
  have dl : 1 / 4 ≤ fstD A B j := Real.le_sqrt_of_sq_le (by nlinarith)
  refine ⟨dl, ?_⟩
  have e1 : (fstD A B j - firstD k j) * (fstD A B j + firstD k j) =
      (A j - (j + (2 * k + 1)) / (2 * j + (2 * k + 1))) * B j +
        (j + (2 * k + 1)) / (2 * j + (2 * k + 1)) * (B j - 1 / 2) := by
    linear_combination h.D_sq hj - firstD_sq k j
  have e2 : |(fstD A B j - firstD k j)| * (fstD A B j + firstD k j) ≤ 2 * C * y 0 := by
    rw [← abs_of_pos (by linarith : 0 < fstD A B j + firstD k j), ← abs_mul, e1]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ B j), abs_of_nonneg (by linarith [a0.1] :
      (0 : ℝ) ≤ (j + (2 * k + 1)) / (2 * j + (2 * k + 1)))]
    have t1 := mul_le_mul a b1.2 (by linarith) (by positivity)
    have t2 := mul_le_mul a0.2 b (abs_nonneg _) zero_le_one
    linarith
  nlinarith [abs_nonneg (fstD A B j - firstD k j)]

theorem close_E (h : EndsStep m k e r C c σ y A B Q Φ) (hc : EndsClose r C Λ y B) (h1 : 6 * C * c₀ ≤ 1)
    (h2 : 2 * Λ * c₀ ≤ 1) {i : ℕ} (hj : i + 1 ≤ r + 1) (s1 : y 0 * (i + 1) ≤ c₀) :
    fstE A B (i + 1) ≤ fstD A B (i + 1) ∧ |fstE A B (i + 1) - firstE k (i + 1)| ≤ 4 * (2 * k + 3) * C * y 0 ∧
      0 ≤ A (i + 1) + B (i + 1) - 1 ∧ A (i + 1) + B (i + 1) - 1 ≤ (2 * k + 2) * (1 / ((i : ℝ) + 1)) := by
  have c1 := h.C1
  have p := h.y_pos 0 (Nat.zero_le r)
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have s0 : y 0 ≤ c₀ := by nlinarith
  obtain ⟨a, b⟩ := h.close hc h1 h2 hj (by push_cast; exact s1)
  have cy : C * y 0 ≤ 1 / 6 * (1 / ((i : ℝ) + 1)) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left s1 (by linarith : 0 ≤ C); linarith
  have a1 := h.A_half hj
  have a2 := h.A_lo _ hj
  have b1 := h.B_lo _ hj
  have b2 := abs_le.1 b
  have a3 := abs_le.1 a
  have a0 := firstA_half k (i + 1)
  obtain ⟨d0, -⟩ := firstE_bounds k i
  have d := Real.sqrt_nonneg ((1 - A (i + 1)) * (1 - B (i + 1)))
  have a4 : (((i + 1 : ℕ) : ℝ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) - 1 / 2 ≤ (2 * k + 1) * (1 / (i + 1)) := by
    push_cast
    rw [mul_one_div, div_sub_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk hk, mul_nonneg hk hi0]
  have a5 : 1 / 6 * (1 / ((i : ℝ) + 1)) ≤ (((i + 1 : ℕ) : ℝ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) - 1 / 2 := by
    push_cast
    rw [mul_one_div, div_sub_div _ _ (by positivity) (by norm_num), div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg hk hk, mul_nonneg hk hi0]
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (((i + 1 : ℕ) : ℝ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) := ⟨_, rfl⟩
  have e0 := firstE_sq k (i + 1)
  rw [← hA0] at a a0 e0 a4 a5 a2 a3
  have V0 : 0 ≤ A (i + 1) + B (i + 1) - 1 := by linarith
  have q : 0 < 1 / ((i : ℝ) + 1) := by positivity
  refine ⟨Real.sqrt_le_sqrt (by linarith), ?_, V0, by linarith⟩
  change 0 ≤ fstE A B (i + 1) at d
  have e : (fstE A B (i + 1) - firstE k (i + 1)) * (fstE A B (i + 1) + firstE k (i + 1)) =
      -((A (i + 1) - A0) * (1 - B (i + 1)) + (1 - A0) * (B (i + 1) - 1 / 2)) := by
    linear_combination h.E_sq hj - e0
  have k0 : 0 < 2 * (2 * (k : ℝ) + 3) := by positivity
  have k1 : 0 < 1 / (2 * (2 * (k : ℝ) + 3)) := by positivity
  have e2 : |fstE A B (i + 1) - firstE k (i + 1)| * (1 / (2 * (2 * k + 3))) ≤ 2 * C * y 0 := by
    refine (mul_le_mul_of_nonneg_left (by linarith : _ ≤ fstE A B (i + 1) + firstE k (i + 1))
      (abs_nonneg _)).trans ?_
    rw [← abs_of_pos (by linarith : 0 < fstE A B (i + 1) + firstE k (i + 1)), ← abs_mul, e, abs_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - B (i + 1)), abs_of_nonneg (by linarith :
      (0 : ℝ) ≤ 1 - A0)]
    have bp := h.B_pos hj
    have t1 := mul_le_mul a (by linarith : 1 - B (i + 1) ≤ 1) (by linarith) (by positivity)
    have t2 := mul_le_mul (by linarith : 1 - A0 ≤ 1) b (abs_nonneg _) zero_le_one
    linarith
  rw [mul_one_div, div_le_iff₀ k0] at e2
  linarith

theorem z_near (h : EndsStep m k e r C c σ y A B Q Φ) (hc : EndsClose r C Λ y B) (h1 : 6 * C * c₀ ≤ 1)
    (h2 : 2 * Λ * c₀ ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i - firstO k i| ≤ M * firstP i * y 0) :
    ∀ i ≤ r, y 0 * (i + 1) ≤ c₀ → |stepZ (fstD A B) (fstE A B) o i - fstW k i| ≤
      8 * (M + 16 * (2 * k + 3) * C + 8 * C) * √((i : ℝ) + 1) * y 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have C1 := h.C1
  have C0 : 0 < C := by linarith
  have hρ := h.y_pos 0 (Nat.zero_le r)
  obtain ⟨g, hg⟩ : ∃ g, g = M + 16 * (2 * k + 3) * C + 8 * C := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  have g1 : M + 8 * C ≤ g := by rw [hg]; have : 0 ≤ 16 * (2 * k + 3) * C := by positivity
                                linarith
  rw [← hg]
  intro i
  induction i with
  | zero =>
    intro hi hs
    rw [Nat.cast_zero, zero_add, mul_one] at hs
    obtain ⟨d, dd⟩ := h.close_D hc h1 h2 (Nat.zero_le (r + 1)) hs (by rw [Nat.cast_zero, mul_zero]; linarith)
    have o0 := ho 0 hi
    obtain ⟨w0, w1⟩ := fstW_bounds k 0
    have e1 : firstP 0 = 1 := by simp [firstP]
    have e2 : firstD k 0 * fstW k 0 = firstO k 0 := by
      have := first_in_zero k
      unfold fstW; rwa [Nat.cast_zero, zero_add]
    rw [e1] at o0 w1
    have key : fstD A B 0 * (stepZ (fstD A B) (fstE A B) o 0 - fstW k 0) =
        (o 0 - firstO k 0) - (fstD A B 0 - firstD k 0) * fstW k 0 := by
      rw [stepZ, mul_sub, mul_div_cancel₀ _ (by linarith : fstD A B 0 ≠ 0)]
      linear_combination -e2
    have b : fstD A B 0 * |stepZ (fstD A B) (fstE A B) o 0 - fstW k 0| ≤ g * y 0 := by
      rw [← abs_of_pos (by linarith : 0 < fstD A B 0), ← abs_mul, key]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_nonneg w0]
      have t := mul_le_mul dd w1 w0 (by positivity)
      have := mul_le_mul_of_nonneg_right g1 hρ.le
      linarith
    have := mul_le_mul_of_nonneg_right d (abs_nonneg (stepZ (fstD A B) (fstE A B) o 0 - fstW k 0))
    rw [Nat.cast_zero, zero_add, Real.sqrt_one]
    have : 0 ≤ g * y 0 := by positivity
    linarith
  | succ i ih =>
    intro hi hs
    push_cast at hs
    have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    have hs' : y 0 * ((i : ℝ) + 1) ≤ c₀ := by nlinarith
    have hs0 : y 0 ≤ c₀ := by nlinarith
    have i1 := ih (by omega) hs'
    obtain ⟨d, dd⟩ := h.close_D hc h1 h2 (by omega : i + 1 ≤ r + 1) hs0 (by push_cast; exact hs')
    obtain ⟨hE, de, -, -⟩ := h.close_E hc h1 h2 (by omega : i + 1 ≤ r + 1) hs'
    have hE0 : 0 ≤ fstE A B (i + 1) := Real.sqrt_nonneg _
    have o1 := ho (i + 1) hi
    obtain ⟨w0, w1⟩ := fstW_bounds k (i + 1)
    obtain ⟨u0, u1⟩ := fstW_bounds k i
    have pp := firstP_pos (i + 1)
    have p2 := firstP_pred i
    have ps := firstP_sqrt i
    have e2 := fstW_in k i
    obtain ⟨z, hz⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
    rw [← hz] at i1
    have key : fstD A B (i + 1) * (stepZ (fstD A B) (fstE A B) o (i + 1) - fstW k (i + 1)) =
        (o (i + 1) - firstO k (i + 1)) + fstE A B (i + 1) * (z - fstW k i) +
          (fstE A B (i + 1) - firstE k (i + 1)) * fstW k i -
          (fstD A B (i + 1) - firstD k (i + 1)) * fstW k (i + 1) := by
      rw [stepZ, mul_sub, mul_div_cancel₀ _ (by linarith : fstD A B (i + 1) ≠ 0), ← hz]
      linear_combination -e2
    have t1 := mul_le_mul dd w1 w0 (by positivity)
    have t2 := mul_le_mul de (u1.trans (by linarith : 2 * firstP i ≤ 4 * firstP (i + 1))) u0 (by positivity)
    have t3 := mul_le_mul_of_nonneg_right hE (abs_nonneg (z - fstW k i))
    have b : fstD A B (i + 1) * |stepZ (fstD A B) (fstE A B) o (i + 1) - fstW k (i + 1)| ≤
        g * firstP (i + 1) * y 0 + fstD A B (i + 1) * |z - fstW k i| := by
      rw [← abs_of_pos (by linarith : 0 < fstD A B (i + 1)), ← abs_mul,
        abs_of_pos (by linarith : 0 < fstD A B (i + 1)), key]
      refine (abs_sub _ _).trans ?_
      refine (add_le_add_left (abs_add_three _ _ _) _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg w0, abs_of_nonneg u0, abs_of_nonneg hE0, hg]
      linarith
    have b2 : |stepZ (fstD A B) (fstE A B) o (i + 1) - fstW k (i + 1)| ≤
        4 * (g * firstP (i + 1) * y 0) + |z - fstW k i| := by
      have q : 0 ≤ g * firstP (i + 1) * y 0 := by positivity
      by_contra hcon
      push Not at hcon
      nlinarith
    have t4 := mul_le_mul_of_nonneg_left ps (by positivity : 0 ≤ 8 * g * y 0)
    push_cast
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
    linarith

theorem out_near (h : EndsStep m k e r C c σ y A B Q Φ) (hc : EndsClose r C Λ y B) (h1 : 6 * C * c₀ ≤ 1)
    (h2 : 2 * Λ * c₀ ≤ 1) {M : ℝ} (hM : 0 ≤ M)
    {o : ℕ → ℝ} (ho : ∀ i ≤ r, |o i - firstO k i| ≤ M * firstP i * y 0) {i : ℕ} (hi : i ≤ r)
    (hs : y 0 * (i + 1) ≤ c₀) : |fstOut A B r o i - firstO (k + 1) i| ≤
      4 * ((2 * k + 2) * (8 * (M + 16 * (2 * k + 3) * C + 8 * C)) + 4 * C + M +
        4 * (2 * k + 3) * C * (k + 1) + 4 * C * (k + 2)) * firstP i * y 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have C1 := h.C1
  have C0 : 0 < C := by linarith
  have hρ := h.y_pos 0 (Nat.zero_le r)
  have hs0 : y 0 ≤ c₀ := by nlinarith
  have hj : i + 1 ≤ r + 1 := by omega
  obtain ⟨d, dd⟩ := h.close_D hc h1 h2 hj hs0 (by push_cast; exact hs)
  obtain ⟨-, de, v0, v1⟩ := h.close_E hc h1 h2 hj hs
  obtain ⟨da, db⟩ := h.close hc h1 h2 hj (by push_cast; exact hs)
  have hE := h.E_one hj
  have hE0 : 0 ≤ fstE A B (i + 1) := Real.sqrt_nonneg _
  obtain ⟨w0, w1⟩ := fstW_bounds k i
  have zn := h.z_near hc h1 h2 hM ho i hi hs
  have o1 := h.out_eq o hi
  have o2 := fstW_out k i
  have pp := firstP_pos i
  have n0 := firstO_nonneg k (i + 1)
  have n1 := firstO_nonneg (k + 1) i
  have l0 := firstO_le k (i + 1)
  have l1 := firstO_le (k + 1) i
  obtain ⟨A0, hA0⟩ : ∃ A0 : ℝ, A0 = (((i + 1 : ℕ) : ℝ) + (2 * k + 1)) / (2 * (i + 1 : ℕ) + (2 * k + 1)) := ⟨_, rfl⟩
  rw [← hA0] at o2 da
  obtain ⟨z, hz⟩ : ∃ z, z = stepZ (fstD A B) (fstE A B) o i := ⟨_, rfl⟩
  rw [← hz] at o1 zn
  obtain ⟨g, hg⟩ : ∃ g, g = 8 * (M + 16 * (2 * k + 3) * C + 8 * C) := ⟨_, rfl⟩
  have g0 : 0 ≤ g := by rw [hg]; positivity
  rw [← hg] at zn ⊢
  have inv1 : 1 / ((i : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have l0' : firstO k (i + 1) ≤ (k + 1) * firstP i := by
    refine l0.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have : 1 / (((i + 1 : ℕ) : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; push_cast; linarith
    have p1 : 1 / √(((i + 1 : ℕ) : ℝ) + 1) ≤ firstP i := firstP_succ i
    calc _ ≤ firstP i * 1 := mul_le_mul p1 this (by positivity) pp.le
      _ = _ := mul_one _
  have l1' : firstO (k + 1) i ≤ (k + 2) * firstP i := by
    refine l1.trans ?_
    calc _ ≤ ((k + 1 : ℕ) + 1 : ℝ) * (firstP i * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left inv1 pp.le) (by positivity)
      _ = _ := by push_cast; ring
  have t1 : (A (i + 1) + B (i + 1) - 1) * |z - fstW k i| ≤ (2 * k + 2) * g * firstP i * y 0 := by
    refine (mul_le_mul v1 zn (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    have s1 := Real.sqrt_pos.2 (by positivity : 0 < (i : ℝ) + 1)
    have s2 := Real.sq_sqrt (by positivity : 0 ≤ (i : ℝ) + 1)
    unfold firstP
    obtain ⟨s, hs⟩ : ∃ s, s = √((i : ℝ) + 1) := ⟨_, rfl⟩
    rw [← hs] at s1 s2 ⊢
    rw [← s2]; field_simp
  have t2 : |A (i + 1) - A0 + (B (i + 1) - 1 / 2)| * fstW k i ≤ 2 * C * y 0 * (2 * firstP i) :=
    mul_le_mul ((abs_add_le _ _).trans (by linarith)) w1 w0 (by positivity)
  have t3 : fstE A B (i + 1) * |o (i + 1) - firstO k (i + 1)| ≤ 1 * (M * firstP i * y 0) := by
    rcases Nat.lt_or_ge i r with hr | hr
    · refine mul_le_mul hE ((ho (i + 1) hr).trans ?_) (abs_nonneg _) (by norm_num)
      have := firstP_succ i
      gcongr
    · obtain rfl : i = r := by omega
      rw [h.E_last, zero_mul]; positivity
  have t4 := mul_le_mul de l0' n0 (by positivity)
  have t5 := mul_le_mul dd l1' n1 (by positivity)
  have key : fstD A B (i + 1) * (fstOut A B r o i - firstO (k + 1) i) =
      (A (i + 1) + B (i + 1) - 1) * (z - fstW k i) + (A (i + 1) - A0 + (B (i + 1) - 1 / 2)) * fstW k i -
        fstE A B (i + 1) * (o (i + 1) - firstO k (i + 1)) -
        (fstE A B (i + 1) - firstE k (i + 1)) * firstO k (i + 1) -
        (fstD A B (i + 1) - firstD k (i + 1)) * firstO (k + 1) i := by
    linear_combination o1 - o2
  have b : fstD A B (i + 1) * |fstOut A B r o i - firstO (k + 1) i| ≤
      ((2 * k + 2) * g + 4 * C + M + 4 * (2 * k + 3) * C * (k + 1) + 4 * C * (k + 2)) *
        firstP i * y 0 := by
    rw [← abs_of_pos (by linarith : 0 < fstD A B (i + 1)), ← abs_mul, key]
    refine (abs_sub _ _).trans ?_
    refine (add_le_add_left (abs_sub _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (abs_sub _ _) _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (add_le_add_left (abs_add_le _ _) _) _) _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_mul (fstE A B (i + 1) - firstE k (i + 1)),
      abs_mul (fstD A B (i + 1) - firstD k (i + 1)), abs_of_nonneg w0, abs_of_nonneg v0, abs_of_nonneg hE0,
      abs_of_nonneg n0, abs_of_nonneg n1]
    linarith
  have := mul_le_mul_of_nonneg_right d (abs_nonneg (fstOut A B r o i - firstO (k + 1) i))
  linarith

end EndsStep

/-- One step: decay with half the rate, and the comparison with the frozen model. -/
theorem ends_step (m k e : ℕ) {C c Λ M ε : ℝ} (hC : 1 ≤ C) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hε0 : 0 < ε) (hε : ε ≤ c) :
    ∃ M' : ℝ, 0 ≤ M' ∧ ∀ (r : ℕ) (σ : ℝ) (y A B Q Φ o : ℕ → ℝ), EndsStep m k e r C c σ y A B Q Φ →
      EndsClose r C Λ y B →
      (∀ i ≤ r, |o i| ≤ M * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y (e + 1) ε i) →
      (∀ i ≤ r, |o i - firstO k i| ≤ M * firstP i * y 0) → (k = 0 → ∀ i, 1 ≤ i → o i = 0) →
      (∀ i ≤ r, |fstOut A B r o i| ≤ M' * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i) ∧
      ∀ i ≤ r, |fstOut A B r o i - firstO (k + 1) i| ≤ M' * firstP i * y 0 := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have C0 : 0 < C := by linarith
  obtain ⟨M₁, h1⟩ : ∃ M₁, M₁ = 2 * C * (6 * C ^ 3 * M * ((2 * k + 3) + 16 * C ^ 2 / ε ^ 2 + 2 * C / ε + C ^ 2) + M) :=
    ⟨_, rfl⟩
  obtain ⟨M₂, h2⟩ : ∃ M₂, M₂ = 4 * ((2 * k + 2) * (8 * (M + 16 * (2 * k + 3) * C + 8 * C)) + 4 * C + M +
        4 * (2 * k + 3) * C * (k + 1) + 4 * C * (k + 2)) := ⟨_, rfl⟩
  have m1 : 0 ≤ M₁ := by rw [h1]; positivity
  have m2 : 0 ≤ M₂ := by rw [h2]; positivity
  obtain ⟨L, hL⟩ : ∃ L, L = 6 * C + 2 * Λ := ⟨_, rfl⟩
  have L0 : 0 < L := by rw [hL]; positivity
  refine ⟨M₁ + M₂ + (M₁ + (k + 2)) * L, by positivity, fun r σ y A B Q Φ o h hc ho hn h0 => ?_⟩
  have far : ∀ i ≤ r, |fstOut A B r o i| ≤
      M₁ * (firstP i * (1 / ((i : ℝ) + 1))) * endsH y e (ε / 2) i := fun i hi => by
    rw [h1]; exact h.out_far hM hε0 hε ho h0 hi
  have hρ := h.y_pos 0 (Nat.zero_le r)
  constructor
  · intro i hi
    refine (far i hi).trans ?_
    have := firstP_pos i
    have := endsH_pos y e (ε / 2) i
    have : 0 ≤ (M₁ + (k + 2)) * L := by positivity
    gcongr
    linarith
  · intro i hi
    have pp := firstP_pos i
    rcases le_or_gt (y 0 * ((i : ℝ) + 1)) (1 / L) with hs | hs
    · refine (h.out_near hc (c₀ := 1 / L) ?_ ?_ hM hn hi hs).trans ?_
      · rw [mul_one_div, div_le_one L0, hL]; linarith
      · rw [mul_one_div, div_le_one L0, hL]; linarith
      rw [← h2]
      have : 0 ≤ (M₁ + (k + 2)) * L := by positivity
      gcongr
      linarith
    · have f := far i hi
      have S0 := endsSum_nonneg h.y_pos i (by omega)
      have ex : endsH y e (ε / 2) i ≤ 1 := by
        unfold endsH
        have w := endsDn_one y i
        have w' := one_le_pow₀ (n := e) (endsUp_one y i)
        refine (mul_le_mul ?_ ?_ (Real.exp_pos _).le zero_le_one).trans (one_mul _).le
        swap
        · refine Real.exp_le_one_iff.2 ?_
          have : 0 ≤ ε / 2 * endsSum y i := by positivity
          linarith
        rw [div_le_one (by positivity)]
        exact one_le_mul_of_one_le_of_one_le w w'
      have iv : 1 / ((i : ℝ) + 1) ≤ L * y 0 := by
        rw [div_lt_iff₀ L0] at hs
        rw [div_le_iff₀ (by positivity)]; linarith
      have q : 0 ≤ firstP i * (1 / ((i : ℝ) + 1)) := by positivity
      have q2 : firstP i * (1 / ((i : ℝ) + 1)) ≤ firstP i * (L * y 0) := mul_le_mul_of_nonneg_left iv pp.le
      have n0 := firstO_nonneg (k + 1) i
      have l := firstO_le (k + 1) i
      have f2 : |fstOut A B r o i| ≤ M₁ * (firstP i * (1 / ((i : ℝ) + 1))) :=
        f.trans (mul_le_of_le_one_right (mul_nonneg m1 q) ex)
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg n0]
      have l' : firstO (k + 1) i ≤ (k + 2) * (firstP i * (1 / ((i : ℝ) + 1))) := by
        refine l.trans (le_of_eq ?_); unfold firstP; push_cast; ring
      have a1 := mul_le_mul_of_nonneg_left q2 m1
      have a2 := mul_le_mul_of_nonneg_left q2 (by positivity : 0 ≤ (k : ℝ) + 2)
      have a3 : 0 ≤ (M₁ + M₂) * (firstP i * y 0) := by positivity
      linarith

end LowerDegrees
