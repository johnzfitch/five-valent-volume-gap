/-
"Square-root growth on the half-step family", Section 5: one row at a bounded multiple of `K`. The energy is summed
above such a row, and this file bounds what the row contributes.
-/
import SquareRootGrowth.GrowthStrips

namespace SquareRootGrowth

open Finset UniformGap

/-- The angular factor of `D²` at an output. -/
noncomputable def qq (K l : ℕ) : ℝ := √((2 * l + 1) * (2 * K - 2 * l) : ℝ)

lemma qq_nonneg (K l : ℕ) : 0 ≤ qq K l := Real.sqrt_nonneg _

lemma qq_pos {K l : ℕ} (h : l < K) : 0 < qq K l := by
  have : (l : ℝ) + 1 ≤ K := by exact_mod_cast h
  exact Real.sqrt_pos.2 (mul_pos (by positivity) (by linarith))

lemma qq_le {K l : ℕ} (h : l < K) : qq K l ≤ 2 * K := by
  have : (l : ℝ) + 1 ≤ K := by exact_mod_cast h
  have : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  exact Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg ((2 * l + 1 : ℝ) - (2 * K - 2 * l))]⟩

lemma gg_step {n : ℕ} (hn : 1 ≤ n) : |gg (n + 1) - gg n| ≤ 1 / (4 * (n : ℝ) ^ 2) := by
  have h1 := gg_arg hn
  have hz : (0 : ℝ) ≤ 1 / (4 * (n : ℝ) ^ 2) := by positivity
  have h2 : 1 - 1 / (4 * (n : ℝ) ^ 2) ≤ √(1 - 1 / (4 * (n : ℝ) ^ 2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith)
  have h3 : √(1 - 1 / (4 * (n : ℝ) ^ 2)) ≤ 1 := Real.sqrt_le_one.2 (by linarith)
  have e : gg (n + 1) - gg n = -(gg n * (1 - √(1 - 1 / (4 * (n : ℝ) ^ 2)))) := by
    change gg n * √(1 - 1 / (4 * (n : ℝ) ^ 2)) - gg n = _; ring
  rw [e, abs_neg, abs_of_nonneg (mul_nonneg (gg_nonneg n) (by linarith))]
  calc _ ≤ 1 * (1 - √(1 - 1 / (4 * (n : ℝ) ^ 2))) := mul_le_mul_of_nonneg_right (gg_le_one n) (by linarith)
    _ ≤ _ := by linarith

lemma sum_inv_sqrt_one (n : ℕ) : ∑ l ∈ range n, 1 / √((l : ℝ) + 1) ≤ 2 * √n := by
  have : ∑ l ∈ range n, 1 / √((l : ℝ) + 1) ≤ ∑ l ∈ range n, (2 * √((l + 1 : ℕ) : ℝ) - 2 * √(l : ℝ)) :=
    sum_le_sum fun l _ => by have := sqrt_step l (Nat.cast_nonneg l); push_cast; linarith
  refine this.trans ?_
  rw [sum_range_sub (fun l : ℕ => 2 * √(l : ℝ))]; simp

lemma sum_sg_col (i l : ℕ) : (∑ j ∈ range i, sg j l) ^ 2 ≤ 1 / ((l : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · simp [sg]
  rcases i with _ | i
  · simp; positivity
  have h0 : 0 ≤ ∑ j ∈ range (i + 1), sg j l := sum_nonneg fun j _ => by
    unfold sg; split_ifs with h
    · have : (1 : ℝ) ≤ j := by exact_mod_cast h.1
      have : (1 : ℝ) ≤ l := by exact_mod_cast h.2
      exact div_nonneg (Real.sqrt_nonneg _) (by nlinarith)
    · exact le_rfl
  have h1 : ∑ j ∈ range (i + 1), sg j l ≤ 1 / 2 * (1 / √(l : ℝ)) := by
    have h2 := sing_row hl i
    have h3 : ∑ j ∈ range (i + 1), sg j l = ∑ m ∈ Ico 1 (i + 1), √((l : ℝ) + m) / (4 * ((l : ℝ) + m) ^ 2 - 1) := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
      have : sg 0 l = 0 := by simp [sg]
      rw [this, zero_add]
      refine sum_congr rfl fun m hm => ?_
      rw [sg_symm]
      have hm1 : 1 ≤ m := (mem_Ico.1 hm).1
      have hl1 : 1 ≤ l := hl
      simp [sg, hm1, hl1]
    rw [h3]
    have : 0 ≤ 1 / √((l : ℝ) + i) := by positivity
    linarith
  have hlr : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc _ ≤ (1 / 2 * (1 / √(l : ℝ))) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 1 / (4 * l) := by rw [mul_pow, div_pow, div_pow, Real.sq_sqrt (by linarith)]; field_simp; norm_num
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (by linarith)

lemma sq_le_of_abs' {x y : ℝ} (h : |x| ≤ y) : x ^ 2 ≤ y ^ 2 := by
  rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg x) h 2

lemma sq_add_three (a b c : ℝ) : (a + b + c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (b - c), sq_nonneg (a - c)]

/-- The row `i`, in the gauge. -/
lemma row_tw {Γ : ℝ} (hΓ : 1 ≤ Γ) (C₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K →
    Win Γ K a → (C₀ + 2) * K ≤ a → OnNodes K a w → ∀ i, i ≤ C₀ * K →
      ∑ l ∈ range K, qq K l * (tw w i (l + 1) - tw w i l) ^ 2 ≤ C * (forceN K a w / a ^ 2) := by
  obtain ⟨C, hC, K₀, h⟩ := mix_band hΓ C₀
  have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  refine ⟨3 * (64 * √C₀ + 6 * C ^ 2 + 2 * C ^ 2 * C₀ ^ 2) + 1, by positivity, K₀,
    fun K a w hK0 hwin ha hw i hi => ?_⟩
  have hK1 := hwin.K1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  obtain ⟨-, hmix⟩ := h K a w hK0 hwin ha hw
  have hF := forceN_nonneg K a w
  set Θ : ℝ := √(forceN K a w) / a with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hΘ2 : Θ ^ 2 = forceN K a w / a ^ 2 := by rw [hΘ, div_pow, Real.sq_sqrt hF]
  rw [← hΘ2]
  have hir : (i : ℝ) ≤ C₀ * K := by exact_mod_cast hi
  -- one site
  have hsite : ∀ l ∈ range K, qq K l * (tw w i (l + 1) - tw w i l) ^ 2 ≤
      3 * (64 * √C₀ / a ^ 2 * (∑ j ∈ range i, Dc K j l * cellZ K a w j l ^ 2) +
        C ^ 2 * Θ ^ 2 * (3 / √K) * (1 / √((l : ℝ) + 1)) + C ^ 2 * Θ ^ 2 * (2 * C₀ ^ 2 / K)) := by
    intro l hl
    rw [mem_range] at hl
    have hq := qq_pos hl
    have h1 : tw w i (l + 1) - tw w i l = ∑ j ∈ range i, mix (tw w) j l := by
      rw [← sum_mix (tw_zero_left hw) (tw_zero_right hw) i (l + 1), ← sum_mix (tw_zero_left hw) (tw_zero_right hw) i l,
        ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by rw [sum_range_succ]; ring
    have h2 : |tw w i (l + 1) - tw w i l| ≤ 4 / a * (∑ j ∈ range i, |cellZ K a w j l|) +
        C * Θ / √K * (∑ j ∈ range i, sg j l) + C * Θ * (C₀ / K) := by
      rw [h1]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j hj => hmix j l ?_ (by omega)).trans ?_)
      · rw [mem_range] at hj; omega
      simp_rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      calc (i : ℝ) * (C * Θ / K ^ 2) ≤ C₀ * K * (C * Θ / K ^ 2) := by gcongr
        _ = _ := by field_simp
    have hZ : (∑ j ∈ range i, |cellZ K a w j l|) ^ 2 ≤ 4 * √C₀ / qq K l * ∑ j ∈ range i, Dc K j l * cellZ K a w j l ^ 2 := by
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range i) (f := fun j => 1 / Dc K j l)
        (g := fun j => Dc K j l * cellZ K a w j l ^ 2) (fun j _ => one_div_nonneg.2 (Dc_pos _ _ _).le)
        (fun j _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)) fun j _ => ?_).trans ?_
      · rw [sq_abs]; exact le_of_eq (by field_simp [(Dc_pos K j l).ne'])
      refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun j _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _))
      refine (sum_le_sum fun j _ => inv_Dc_le hl).trans ?_
      rw [← sum_mul, ← mul_sum]
      have h3 := sum_inv_sqrt (Nat.zero_le i)
      rw [← range_eq_Ico, Nat.cast_zero, sub_zero] at h3
      have h4 : √(i : ℝ) ≤ √C₀ * √K := by rw [← Real.sqrt_mul hC0]; exact Real.sqrt_le_sqrt hir
      calc _ ≤ 2 / √(K : ℝ) * (2 * (√C₀ * √K)) * (1 / √((2 * l + 1) * (2 * K - 2 * l) : ℝ)) := by
            gcongr; linarith
        _ = _ := by unfold qq; field_simp; ring
    have hS := sum_sg_col i l
    have hql : qq K l ≤ 3 * √K * √((l : ℝ) + 1) := by
      unfold qq
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
      rw [mul_pow, mul_pow, Real.sq_sqrt hKr.le, Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg hKr.le hl0]
    have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hsl2 : √((l : ℝ) + 1) ^ 2 = l + 1 := Real.sq_sqrt (by positivity)
    have h5 := (sq_le_of_abs' h2).trans (sq_add_three _ _ _)
    have h6 := mul_le_mul_of_nonneg_left h5 hq.le
    refine h6.trans ?_
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [mul_add, mul_add]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · rw [mul_pow]
      calc _ ≤ qq K l * ((4 / a) ^ 2 * (4 * √C₀ / qq K l * ∑ j ∈ range i, Dc K j l * cellZ K a w j l ^ 2)) := by
            gcongr
        _ = _ := by field_simp; ring
    · rw [mul_pow]
      calc _ ≤ 3 * √K * √((l : ℝ) + 1) * ((C * Θ / √K) ^ 2 * (1 / ((l : ℝ) + 1))) := by gcongr
        _ = _ := by
            rw [show 1 / ((l : ℝ) + 1) = 1 / √((l : ℝ) + 1) * (1 / √((l : ℝ) + 1)) by
              rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ l + 1)]]
            generalize √((l : ℝ) + 1) = s at hsl
            field_simp
    · calc _ ≤ 2 * K * (C * Θ * (C₀ / K)) ^ 2 := by gcongr; exact qq_le hl
        _ = _ := by field_simp
  refine (sum_le_sum hsite).trans ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have hall : ∑ l ∈ range K, ∑ j ∈ range i, Dc K j l * cellZ K a w j l ^ 2 ≤ forceN K a w := by
    rw [sum_comm, ← sum_product' (f := fun j l => Dc K j l * cellZ K a w j l ^ 2)]
    refine sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)
    rw [mem_product, mem_range, mem_range] at hp
    exact band_cell ha (by omega) hp.2
  have t1 : 64 * √C₀ / (a : ℝ) ^ 2 * (∑ l ∈ range K, ∑ j ∈ range i, Dc K j l * cellZ K a w j l ^ 2) ≤
      64 * √C₀ * Θ ^ 2 := by
    rw [hΘ2]
    calc _ ≤ 64 * √C₀ / (a : ℝ) ^ 2 * forceN K a w := by gcongr
      _ = _ := by ring
  have t2 : C ^ 2 * Θ ^ 2 * (3 / √K) * ∑ l ∈ range K, 1 / √((l : ℝ) + 1) ≤ 6 * C ^ 2 * Θ ^ 2 := by
    calc _ ≤ C ^ 2 * Θ ^ 2 * (3 / √K) * (2 * √K) := by gcongr; exact sum_inv_sqrt_one K
      _ = _ := by field_simp; ring
  have t3 : (K : ℝ) * (C ^ 2 * Θ ^ 2 * (2 * C₀ ^ 2 / K)) = 2 * C ^ 2 * C₀ ^ 2 * Θ ^ 2 := by field_simp
  rw [t3]
  nlinarith [sq_nonneg Θ]

end SquareRootGrowth
