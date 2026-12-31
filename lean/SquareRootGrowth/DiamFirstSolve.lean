/-
"Square-root growth for four outer spins of bounded diameter", Section 4, estimate (cost): the right inverse of the model
applied to a force that is small in the weighted `ℓ²` norm, plus a force that is small at every site.
-/
import SquareRootGrowth.DiamFirstArray
import SquareRootGrowth.DiamSums

namespace SquareRootGrowth.Diam.First

open Finset

/-- `∑ (n + 1) ^ (-3/4) ≤ 4 R ^ (1/4)`. -/
lemma sum_pow34 (R : ℕ) : ∑ n ∈ range R, ((n : ℝ) + 1) ^ (-(3 / 4) : ℝ) ≤ 4 * (R : ℝ) ^ (1 / 4 : ℝ) := by
  induction R with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    refine (add_le_add_left ih _).trans ?_
    have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    set x := (n : ℝ) ^ (1 / 4 : ℝ) with hx
    set y := ((n : ℝ) + 1) ^ (1 / 4 : ℝ) with hy
    have hx0 : 0 ≤ x := by positivity
    have hy0 : 0 < y := by positivity
    have hxy : x ≤ y := Real.rpow_le_rpow h0 (by linarith) (by norm_num)
    have ex : x ^ 4 = n := by rw [hx, ← Real.rpow_natCast, ← Real.rpow_mul h0]; norm_num
    have ey : y ^ 4 = n + 1 := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul h1.le]; norm_num
    have e : ((n : ℝ) + 1) ^ (-(3 / 4) : ℝ) = 1 / y ^ 3 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul h1.le, Real.rpow_neg h1.le, one_div]; norm_num
    have key : 1 / y ^ 3 ≤ 4 * (y - x) := by
      rw [div_le_iff₀ (by positivity)]
      have h2 : 1 = (y - x) * (y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3) := by linear_combination ex - ey
      have h3 : y ^ 3 + y ^ 2 * x + y * x ^ 2 + x ^ 3 ≤ 4 * y ^ 3 := by
        have a1 : y ^ 2 * x ≤ y ^ 2 * y := by gcongr
        have a2 : y * x ^ 2 ≤ y * y ^ 2 := by gcongr
        have a3 : x ^ 3 ≤ y ^ 3 := by gcongr
        nlinarith
      have h4 := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 hxy)
      linarith
    rw [e]; push_cast; rw [← hy]; linarith

/-- One row of the weights. -/
lemma row_uu (n : ℕ) : ∑ x ∈ antidiagonal n, uu x.1 * uu x.2 ≤ 6 := by
  have h1 : ∀ x ∈ antidiagonal n, uu x.1 * uu x.2 ≤ uu (n / 2) * (uu x.1 + uu x.2) := by
    intro x hx
    rw [HasAntidiagonal.mem_antidiagonal] at hx
    have a1 := uu_nonneg x.1; have a2 := uu_nonneg x.2; have a3 := uu_nonneg (n / 2)
    rcases Nat.lt_or_ge x.1 (n / 2) with h | h
    · have := uu_anti (show n / 2 ≤ x.2 by omega)
      nlinarith
    · have := uu_anti h
      nlinarith
  refine (sum_le_sum h1).trans ?_
  rw [← mul_sum, sum_add_distrib]
  have h2 : ∑ x ∈ antidiagonal n, uu x.1 ≤ 2 * √((n + 1 : ℕ) : ℝ) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]; exact uu_range (n + 1)
  have h3 : ∑ x ∈ antidiagonal n, uu x.2 ≤ 2 * √((n + 1 : ℕ) : ℝ) := by
    rw [← Finset.Nat.sum_antidiagonal_swap]; exact h2
  have h4 : uu (n / 2) * √((n + 1 : ℕ) : ℝ) ≤ 3 / 2 := by
    unfold uu
    have hd : (0 : ℝ) < 2 * ((n / 2 : ℕ) : ℝ) + 1 := by positivity
    rw [one_div, ← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.2 ⟨by norm_num, ?_⟩
    rw [inv_mul_le_iff₀ hd]
    have : ((n + 1 : ℕ) : ℝ) ≤ 2 * (2 * ((n / 2 : ℕ) : ℝ) + 1) := by exact_mod_cast (by omega : n + 1 ≤ 2 * (2 * (n / 2) + 1))
    nlinarith
  have h5 := uu_nonneg (n / 2)
  calc _ ≤ uu (n / 2) * (2 * √((n + 1 : ℕ) : ℝ) + 2 * √((n + 1 : ℕ) : ℝ)) := by gcongr
    _ = 4 * (uu (n / 2) * √((n + 1 : ℕ) : ℝ)) := by ring
    _ ≤ _ := by linarith

/-- The outputs of the first rows. -/
def Om (m R : ℕ) : Finset (ℕ × ℕ) := (range R ×ˢ range R).filter fun x => m ≤ x.1 + x.2 ∧ x.1 + x.2 < R

lemma mem_Om {m R : ℕ} {x : ℕ × ℕ} : x ∈ Om m R ↔ m ≤ x.1 + x.2 ∧ x.1 + x.2 < R := by
  unfold Om; rw [mem_filter, mem_product, mem_range, mem_range]; omega

lemma sum_Om (m R : ℕ) {h : ℕ × ℕ → ℝ} (h0 : ∀ x, 0 ≤ h x) :
    ∑ x ∈ Om m R, h x ≤ ∑ n ∈ range R, ∑ x ∈ antidiagonal n, h x := by
  rw [← sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ => x.1 + x.2) (t := range R) fun x hx => mem_range.2 (mem_Om.1 hx).2]
  refine sum_le_sum fun n _ => sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => h0 x
  rw [mem_filter] at hx; exact HasAntidiagonal.mem_antidiagonal.2 hx.2

lemma Md_sum (m : ℕ) (s : Finset (ℕ × ℕ)) (F : ℕ × ℕ → ℝ) (g : ℕ × ℕ → ℕ → ℕ → ℝ) (i l : ℕ) :
    Md m (fun i l => ∑ x ∈ s, F x * g x i l) i l = ∑ x ∈ s, F x * Md m (g x) i l := by
  unfold Md
  simp only [mul_sum, ← sum_add_distrib, sum_div, ← sum_sub_distrib]
  exact sum_congr rfl fun x _ => by ring

lemma Md_sub (m : ℕ) (w w' : ℕ → ℕ → ℝ) (i l : ℕ) :
    Md m (fun i l => w i l - w' i l) i l = Md m w i l - Md m w' i l := by unfold Md; ring

/-- **Estimate (cost).** -/
theorem cost (m : ℕ) : ∃ A : ℝ, 0 < A ∧ ∀ (T ε Φ : ℝ) (S : ℕ) (F f : ℕ → ℕ → ℝ), 1 ≤ T → 4 * T ≤ S → 0 ≤ ε → 0 ≤ Φ →
    (∀ x ∈ Om m ⌊T⌋₊, |F x.1 x.2 - f x.1 x.2| ≤ ε) → ∑ x ∈ Om m ⌊T⌋₊, Do S x.1 x.2 * f x.1 x.2 ^ 2 ≤ Φ ^ 2 →
    ∃ u : ℕ → ℕ → ℝ, (∀ i l, i = 0 ∨ l = 0 ∨ i + l ≤ m → u i l = 0) ∧
      (∀ i l, m ≤ i + l → i + l < ⌊T⌋₊ → Md m u i l = F i l) ∧
      ∀ i l : ℕ, 2 ≤ i + l → |u i l| ≤ A * (Φ + ε * T ^ 2) * (((i + l - 1 : ℕ) : ℝ) / T) ^ (3 / 8 : ℝ) := by
  classical
  obtain ⟨A, hA, h⟩ := kernel_arr m
  have h' : ∀ x : ℕ × ℕ, ∃ g : ℕ → ℕ → ℝ, m ≤ x.1 + x.2 → (∀ i l, i = 0 ∨ l = 0 ∨ i + l ≤ m → g i l = 0) ∧
      (∀ i l, m ≤ i + l → Md m g i l = if i = x.1 ∧ l = x.2 then 1 else 0) ∧
      ∀ i l : ℕ, 2 ≤ i + l → |g i l| ≤ A * (((i + l - 1 : ℕ) : ℝ) / ((x.1 : ℝ) + x.2 + 1)) ^ (3 / 8 : ℝ) := by
    intro x
    by_cases hx : m ≤ x.1 + x.2
    · obtain ⟨g, hg⟩ := h x.1 x.2 hx; exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose g hg using h'
  refine ⟨5 * A, by positivity, fun T ε Φ S F f hT hS hε hΦ hF hf => ?_⟩
  have hT0 : 0 < T := by linarith
  set R := ⌊T⌋₊ with hR
  have hRT : (R : ℝ) ≤ T := Nat.floor_le hT0.le
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : 1 ≤ S := by exact_mod_cast (by linarith : (1 : ℝ) ≤ S)
  refine ⟨fun i l => ∑ x ∈ Om m R, F x.1 x.2 * g x i l, fun i l hz => ?_, fun i l h1 h2 => ?_, fun i l hil => ?_⟩
  · exact sum_eq_zero fun x hx => by rw [(hg x (mem_Om.1 hx).1).1 i l hz, mul_zero]
  · rw [Md_sum, sum_eq_single_of_mem (i, l) (mem_Om.2 ⟨h1, h2⟩) fun x hx hne => by
      rw [(hg x (mem_Om.1 hx).1).2.1 i l h1, ite_eq_right fun e => hne (Prod.ext e.1.symm e.2.symm), mul_zero],
      (hg (i, l) h1).2.1 i l h1]
    simp
  dsimp only
  set k := i + l - 1 with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < i + l - 1)
  have hgb : ∀ x ∈ Om m R, |g x i l| ≤ A * ((k : ℝ) / ((x.1 : ℝ) + x.2 + 1)) ^ (3 / 8 : ℝ) := fun x hx =>
    (hg x (mem_Om.1 hx).1).2.2 i l hil
  set z := ((k : ℝ) / T) ^ (3 / 8 : ℝ) with hz
  have hz0 : 0 ≤ z := by positivity
  -- the pointwise part
  have p1 : |∑ x ∈ Om m R, (F x.1 x.2 - f x.1 x.2) * g x i l| ≤ A * ε * T ^ 2 * z := by
    have q1 : ∀ x ∈ Om m R, |(F x.1 x.2 - f x.1 x.2) * g x i l| ≤ ε * (A * ((k : ℝ) / ((x.1 : ℝ) + x.2 + 1)) ^ (3 / 8 : ℝ)) :=
      fun x hx => by rw [abs_mul]; exact mul_le_mul (hF x hx) (hgb x hx) (abs_nonneg _) hε
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum q1).trans ((sum_Om m R fun x => by positivity).trans ?_))
    have q2 : ∀ n ∈ range R, ∑ x ∈ antidiagonal n, ε * (A * ((k : ℝ) / ((x.1 : ℝ) + x.2 + 1)) ^ (3 / 8 : ℝ)) ≤
        ε * A * (T * z) := by
      intro n hn
      have hn1 : (n : ℝ) + 1 ≤ T := le_trans (by exact_mod_cast mem_range.1 hn) hRT
      have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [sum_congr rfl fun x hx => by
        rw [show (x.1 : ℝ) + x.2 = n by exact_mod_cast HasAntidiagonal.mem_antidiagonal.1 hx], sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul]
      have q3 : ((n + 1 : ℕ) : ℝ) * ((k : ℝ) / ((n : ℝ) + 1)) ^ (3 / 8 : ℝ) ≤ T * z := by
        rw [hz, Real.div_rpow hk0.le hn0.le, Real.div_rpow hk0.le hT0.le]
        have a1 : ∀ x : ℝ, 0 < x → x * ((k : ℝ) ^ (3 / 8 : ℝ) / x ^ (3 / 8 : ℝ)) = (k : ℝ) ^ (3 / 8 : ℝ) * x ^ (5 / 8 : ℝ) := by
          intro x hx
          have : x = x ^ (5 / 8 : ℝ) * x ^ (3 / 8 : ℝ) := by rw [← Real.rpow_add hx]; norm_num
          nth_rw 1 [this]; field_simp
        push_cast
        rw [a1 _ hn0, a1 _ hT0]
        gcongr
      calc _ = ε * A * (((n + 1 : ℕ) : ℝ) * ((k : ℝ) / ((n : ℝ) + 1)) ^ (3 / 8 : ℝ)) := by ring
        _ ≤ _ := by gcongr
    refine (sum_le_card_nsmul _ _ _ q2).trans ?_
    rw [card_range, nsmul_eq_mul]
    calc (R : ℝ) * (ε * A * (T * z)) ≤ T * (ε * A * (T * z)) := by gcongr
      _ = _ := by ring
  -- the weighted part
  have p2 : |∑ x ∈ Om m R, f x.1 x.2 * g x i l| ≤ 5 * A * Φ * z := by
    have q1 : ∑ x ∈ Om m R, g x i l ^ 2 / Do S x.1 x.2 ≤ (5 * A * z) ^ 2 := by
      have r1 : ∀ x ∈ Om m R, g x i l ^ 2 / Do S x.1 x.2 ≤
          A ^ 2 * ((k : ℝ) / ((x.1 : ℝ) + x.2 + 1)) ^ (3 / 4 : ℝ) * (4 / S * (uu x.1 * uu x.2)) := by
        intro x hx
        obtain ⟨x1, x2⟩ := x
        have hx' := (mem_Om.1 hx).2
        dsimp only at hx' ⊢
        have hx3 : ((x2 : ℕ) : ℝ) + 1 ≤ T := le_trans (by exact_mod_cast (by omega : x2 + 1 ≤ R)) hRT
        have hx4 : 4 * x2 + 4 ≤ S := by exact_mod_cast (by linarith : 4 * (x2 : ℝ) + 4 ≤ S)
        have hLL : LL S = (S + 1) / 2 := rfl
        have a1 := inv_Do (S := S) (i := x1) (l := x2) hS1 (by omega)
        have a2 : uu (LL S - 1 - x2) ≤ uu x2 := uu_anti (by omega)
        have a3 : 1 / Do S x1 x2 ≤ 4 / S * (uu x1 * uu x2) := by
          have := uu_nonneg x1
          refine a1.trans ?_
          calc _ ≤ 2 / (S : ℝ) * (uu x1 * (uu x2 + uu x2)) := by gcongr
            _ = _ := by ring
        have a4 : g (x1, x2) i l ^ 2 ≤ A ^ 2 * ((k : ℝ) / ((x1 : ℝ) + x2 + 1)) ^ (3 / 4 : ℝ) := by
          rw [← sq_abs]
          refine (pow_le_pow_left₀ (abs_nonneg _) (hgb _ hx) 2).trans (le_of_eq ?_)
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (3 / 8 : ℝ)) 2, ← Real.rpow_mul (by positivity)]; norm_num
        rw [div_eq_mul_one_div]
        exact mul_le_mul a4 a3 (one_div_nonneg.2 (Do_pos _ _ _).le) (by positivity)
      refine (sum_le_sum r1).trans ((sum_Om m R fun x => ?_).trans ?_)
      · have := uu_nonneg x.1; have := uu_nonneg x.2; positivity
      have r2 : ∀ n ∈ range R, ∑ x ∈ antidiagonal n, A ^ 2 * ((k : ℝ) / ((x.1 : ℝ) + x.2 + 1)) ^ (3 / 4 : ℝ) *
          (4 / S * (uu x.1 * uu x.2)) ≤ A ^ 2 * (k : ℝ) ^ (3 / 4 : ℝ) * (24 / S) * ((n : ℝ) + 1) ^ (-(3 / 4) : ℝ) := by
        intro n _
        have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        rw [sum_congr rfl fun x hx => by
          rw [show (x.1 : ℝ) + x.2 = n by exact_mod_cast HasAntidiagonal.mem_antidiagonal.1 hx], ← mul_sum, ← mul_sum]
        have := row_uu n
        rw [Real.div_rpow hk0.le hn0.le, Real.rpow_neg hn0.le]
        calc _ ≤ A ^ 2 * ((k : ℝ) ^ (3 / 4 : ℝ) / ((n : ℝ) + 1) ^ (3 / 4 : ℝ)) * (4 / S * 6) := by gcongr
          _ = _ := by ring
      refine (sum_le_sum r2).trans ?_
      rw [← mul_sum]
      have r3 := sum_pow34 R
      have r4 : (R : ℝ) ^ (1 / 4 : ℝ) ≤ T ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (Nat.cast_nonneg _) hRT (by norm_num)
      have r5 : z ^ 2 = (k : ℝ) ^ (3 / 4 : ℝ) / T ^ (3 / 4 : ℝ) := by
        rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.div_rpow hk0.le hT0.le]; norm_num
      have r6 : T = T ^ (1 / 4 : ℝ) * T ^ (3 / 4 : ℝ) := by rw [← Real.rpow_add hT0]; norm_num
      calc _ ≤ A ^ 2 * (k : ℝ) ^ (3 / 4 : ℝ) * (24 / S) * (4 * T ^ (1 / 4 : ℝ)) := by gcongr; linarith
        _ ≤ A ^ 2 * (k : ℝ) ^ (3 / 4 : ℝ) * (24 / (4 * T)) * (4 * T ^ (1 / 4 : ℝ)) := by gcongr
        _ = 24 * A ^ 2 * z ^ 2 := by
            rw [r5]; nth_rw 1 [r6]
            have : 0 < T ^ (1 / 4 : ℝ) := by positivity
            field_simp
        _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg A) (sq_nonneg z)]
    have q2 := sum_mul_sq_le_sq_mul_sq (Om m R) (fun x => √(Do S x.1 x.2) * f x.1 x.2) (fun x => g x i l / √(Do S x.1 x.2))
    have q3 : ∑ x ∈ Om m R, √(Do S x.1 x.2) * f x.1 x.2 * (g x i l / √(Do S x.1 x.2)) = ∑ x ∈ Om m R, f x.1 x.2 * g x i l :=
      sum_congr rfl fun x _ => by have := Real.sqrt_pos.2 (Do_pos S x.1 x.2); field_simp
    have q4 : ∑ x ∈ Om m R, (√(Do S x.1 x.2) * f x.1 x.2) ^ 2 = ∑ x ∈ Om m R, Do S x.1 x.2 * f x.1 x.2 ^ 2 :=
      sum_congr rfl fun x _ => by rw [mul_pow, Real.sq_sqrt (Do_pos _ _ _).le]
    have q5 : ∑ x ∈ Om m R, (g x i l / √(Do S x.1 x.2)) ^ 2 = ∑ x ∈ Om m R, g x i l ^ 2 / Do S x.1 x.2 :=
      sum_congr rfl fun x _ => by rw [div_pow, Real.sq_sqrt (Do_pos _ _ _).le]
    rw [q3, q4, q5] at q2
    refine abs_le_of_sq_le_sq (q2.trans ((mul_le_mul hf q1 (sum_nonneg fun x _ =>
      div_nonneg (sq_nonneg _) (Do_pos _ _ _).le) (sq_nonneg _)).trans (le_of_eq (by ring)))) (by positivity)
  have e : ∑ x ∈ Om m R, F x.1 x.2 * g x i l = ∑ x ∈ Om m R, (F x.1 x.2 - f x.1 x.2) * g x i l + ∑ x ∈ Om m R, f x.1 x.2 * g x i l := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add p1 p2).trans ?_)
  have : 0 ≤ A * ε * T ^ 2 * z := by positivity
  linarith

end SquareRootGrowth.Diam.First
