/-
"Square-root growth on the half-step family", Section 4, Lemma 4.1 on a fixed band: the incoming values.
-/
import SquareRootGrowth.GrowthGauge

namespace SquareRootGrowth

open Finset UniformGap

/-- Two zero sides: an array is the sum of its mixed differences. -/
lemma sum_mix {t : ℕ → ℕ → ℝ} (h1 : ∀ l, t 0 l = 0) (h2 : ∀ i, t i 0 = 0) (i l : ℕ) :
    ∑ j ∈ range i, ∑ m ∈ range l, mix t j m = t i l := by
  have h : ∀ j, ∑ m ∈ range l, mix t j m = t (j + 1) l - t j l := fun j => by
    have : ∀ m, mix t j m = (t (j + 1) (m + 1) - t j (m + 1)) - (t (j + 1) m - t j m) := fun m => by
      unfold mix; ring
    rw [sum_congr rfl fun m _ => this m, sum_range_sub (fun m => t (j + 1) m - t j m), h2, h2]; ring
  rw [sum_congr rfl fun j _ => h j, sum_range_sub (fun j => t j l), h1, sub_zero]

lemma tw_zero_left {K a : ℕ} {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) (l : ℕ) : tw w 0 l = 0 := by
  unfold tw; rw [hw 0 l (by rw [mem_nodes]; omega), zero_div]

lemma tw_zero_right {K a : ℕ} {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w) (i : ℕ) : tw w i 0 = 0 := by
  unfold tw; rw [hw i 0 (by rw [mem_nodes]; omega), zero_div]

lemma band_cell {K a C₀ j m : ℕ} (ha : (C₀ + 2) * K ≤ a) (hj : j + 1 ≤ C₀ * K) (hm : m < K) :
    (j, m) ∈ cells K a := by
  rw [mem_cells]
  have : (C₀ + 2) * K = C₀ * K + 2 * K := by ring
  omega

lemma forceN_nonneg (K a : ℕ) (w : ℕ → ℕ → ℝ) : 0 ≤ forceN K a w :=
  sum_nonneg fun _ _ => mul_nonneg (Dc_pos _ _ _).le (sq_nonneg _)

lemma geom_bound {E lam K : ℝ} (hlam : 0 < lam) (hK : 0 < K) (hE : E = 1 + lam / K) (hE2 : E ≤ 2) (n : ℕ) :
    ∑ j ∈ range n, E ^ (j + 1) ≤ 2 * K / lam * E ^ n := by
  have h1 : 0 < lam / K := by positivity
  have hE1 : E - 1 = lam / K := by rw [hE]; ring
  have hEn : 0 ≤ E ^ n := pow_nonneg (by rw [hE]; positivity) n
  have h2 : (∑ j ∈ range n, E ^ (j + 1)) * (lam / K) = E * (E ^ n - 1) := by
    rw [← hE1, ← geom_sum_mul]; simp_rw [pow_succ']; rw [← mul_sum]; ring
  have h3 : ∑ j ∈ range n, E ^ (j + 1) = E * (E ^ n - 1) * (K / lam) := by
    rw [← h2]; field_simp
  rw [h3]
  have : E * (E ^ n - 1) ≤ 2 * E ^ n := by nlinarith
  calc _ ≤ 2 * E ^ n * (K / lam) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- **Lemma 4.1 on a band**: `|w(i, l)| ≲ √((i + l)/K) ‖D Z w‖/a` for `i ≤ C₀ K`. -/
theorem band_bound {Γ : ℝ} (hΓ : 1 ≤ Γ) (C₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K →
    Win Γ K a → (C₀ + 2) * K ≤ a → OnNodes K a w → ∀ i l, i ≤ C₀ * K → l ≤ K →
      |tw w i l| ≤ C * (√(forceN K a w) / a) * √(((i : ℝ) + l) / K) := by
  set δ : ℝ := (C₀ + 2) ^ 2 * Γ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set lam : ℝ := 64 * (2 * δ * Γ) with hlamd
  have hlam : 0 < lam := by rw [hlamd]; positivity
  refine ⟨43 * Real.exp (lam * C₀), by positivity, ⌈lam⌉₊, fun K a w hK0 hwin ha hw => ?_⟩
  have hKlam : lam ≤ K := Nat.ceil_le.1 hK0
  have hK1 := hwin.K1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  have har : (0 : ℝ) < a := by
    have := hwin.low; have : 0 < (K : ℝ) ^ 2 := by positivity
    nlinarith
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  set E : ℝ := 1 + lam / K with hEd
  have hE1 : 1 ≤ E := by rw [hEd]; have : 0 < lam / K := by positivity
                         linarith
  have hE2 : E ≤ 2 := by rw [hEd]; have := (div_le_one hKr).2 hKlam; linarith
  set Θ : ℝ := √(forceN K a w) / a with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hcoef : 2 * δ / a ≤ 2 * δ * Γ / K ^ 2 := by
    rw [div_le_div_iff₀ har (by positivity)]
    nlinarith [hwin.low]
  let S := range (C₀ * K + 1) ×ˢ range (K + 1)
  let r : ℕ × ℕ → ℝ := fun p => |tw w p.1 p.2| / (√((p.1 : ℝ) + p.2) * E ^ p.1)
  obtain ⟨⟨i₀, l₀⟩, hmem, hmax⟩ := S.exists_max_image r ⟨(0, 0), by simp [S]⟩
  set M := r (i₀, l₀) with hM
  have hM0 : 0 ≤ M := by simp only [hM, r]; positivity
  have hle : ∀ i l, i ≤ C₀ * K → l ≤ K → |tw w i l| ≤ M * (√((i : ℝ) + l) * E ^ i) := by
    intro i l hi hl
    by_cases h0 : i + l = 0
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ l = 0 := by omega
      rw [tw_zero_left hw]; simp
    · have h1 : (0 : ℝ) < (i : ℝ) + l := by exact_mod_cast Nat.pos_of_ne_zero h0
      have h2 := hmax (i, l) (by simp only [S, mem_product, mem_range]; omega)
      simp only [r] at h2
      rwa [div_le_iff₀ (mul_pos (Real.sqrt_pos.2 h1) (by positivity))] at h2
  -- the maximum
  have hMb : M ≤ 43 * Θ / √K := by
    by_cases hz : i₀ = 0 ∨ l₀ = 0
    · have : M = 0 := by
        simp only [hM, r]
        rcases hz with rfl | rfl
        · rw [tw_zero_left hw]; simp
        · rw [tw_zero_right hw]; simp
      rw [this]; positivity
    push Not at hz
    obtain ⟨i, rfl⟩ : ∃ i, i₀ = i + 1 := ⟨i₀ - 1, by omega⟩
    obtain ⟨l, rfl⟩ : ∃ l, l₀ = l + 1 := ⟨l₀ - 1, by omega⟩
    simp only [S, mem_product, mem_range] at hmem
    have hi : i + 1 ≤ C₀ * K := by omega
    have hl : l + 1 ≤ K := by omega
    set q : ℝ := √((i : ℝ) + l + 2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
    have hMe : |tw w (i + 1) (l + 1)| = M * (q * E ^ (i + 1)) := by
      have : (0 : ℝ) < ((i + 1 : ℕ) : ℝ) + (l + 1 : ℕ) := by positivity
      simp only [hM, r]
      rw [show q = √(((i + 1 : ℕ) : ℝ) + (l + 1 : ℕ)) by rw [hq]; congr 1; push_cast; ring]
      exact (div_mul_cancel₀ _ (mul_pos (Real.sqrt_pos.2 this) (by positivity)).ne').symm
    have hEi : E ^ i ≤ E ^ (i + 1) := pow_le_pow_right₀ hE1 (Nat.le_succ i)
    have hsum : |tw w (i + 1) (l + 1)| ≤ ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1), |mix (tw w) j m| := by
      rw [← sum_mix (tw_zero_left hw) (tw_zero_right hw) (i + 1) (l + 1)]
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _)
    have hterm : ∀ j ∈ range (i + 1), ∀ m ∈ range (l + 1), |mix (tw w) j m| ≤
        4 / a * |cellZ K a w j m| + |tw w j m| / |4 * ((j : ℝ) + m) ^ 2 - 1| +
          2 * δ * Γ / K ^ 2 * (4 * (M * (q * E ^ (j + 1)))) := by
      intro j hj m hm
      rw [mem_range] at hj hm
      have hc : (j, m) ∈ cells K a := band_cell ha (by omega) (by omega)
      obtain ⟨d1, d2, d3, d4⟩ := band_dev hwin (C₀ := C₀) (by omega) hc
      refine (mix_le (hw 0 0 (by rw [mem_nodes]; omega)) (mem_cells.1 hc).2.1 d1 d2 d3 d4).trans ?_
      have hv : ∀ j' m', j' ≤ j + 1 → m' ≤ m + 1 → |tw w j' m'| ≤ M * (q * E ^ (j + 1)) := by
        intro j' m' h1 h2
        refine (hle j' m' (by omega) (by omega)).trans ?_
        have : √((j' : ℝ) + m') ≤ q := Real.sqrt_le_sqrt (by exact_mod_cast (by omega : j' + m' ≤ i + l + 2))
        gcongr
      have h4 : |tw w (j + 1) (m + 1)| + |tw w j m| + |tw w j (m + 1)| + |tw w (j + 1) m| ≤
          4 * (M * (q * E ^ (j + 1))) := by
        linarith [hv (j + 1) (m + 1) le_rfl le_rfl, hv j m (by omega) (by omega), hv j (m + 1) (by omega) le_rfl,
          hv (j + 1) m le_rfl (by omega)]
      have := mul_le_mul hcoef h4 (by positivity) (by positivity)
      linarith
    have hS := hsum.trans (sum_le_sum fun j hj => sum_le_sum fun m hm => hterm j hj m hm)
    simp_rw [sum_add_distrib] at hS
    have T1 : ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1), 4 / (a : ℝ) * |cellZ K a w j m| ≤
        16 * Θ / √K * q := by
      simp_rw [← mul_sum]
      have h1 := rect_force (a := a) w (Nat.zero_le (i + 1)) (Nat.zero_le (l + 1)) hl hK1 fun j hj m hm => by
        rw [mem_Ico] at hj hm; exact band_cell ha (by omega) (by omega)
      rw [← range_eq_Ico, ← range_eq_Ico] at h1
      have h2 : √(16 * √(((i + 1 : ℕ) : ℝ) - (0 : ℕ)) * √(((l + 1 : ℕ) : ℝ) - (0 : ℕ)) / K) ≤ 4 * q / √K := by
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [div_pow, mul_pow, Real.sq_sqrt hKr.le, hq, Real.sq_sqrt (by positivity)]
        refine div_le_div_of_nonneg_right ?_ hKr.le
        push_cast; rw [sub_zero, sub_zero]
        have e1 := Real.sq_sqrt (show (0 : ℝ) ≤ i + 1 by positivity)
        have e2 := Real.sq_sqrt (show (0 : ℝ) ≤ l + 1 by positivity)
        nlinarith [sq_nonneg (√((i : ℝ) + 1) - √((l : ℝ) + 1)), sq_nonneg (√((i : ℝ) + 1)), sq_nonneg (√((l : ℝ) + 1))]
      calc _ ≤ 4 / (a : ℝ) * (4 * q / √K * √(forceN K a w)) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (by positivity)
            gcongr
        _ = _ := by rw [hΘ]; ring
    have T2 : ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1), |tw w j m| / |4 * ((j : ℝ) + m) ^ 2 - 1| ≤
        1 / 2 * (M * (q * E ^ (i + 1))) := by
      have h1 : ∀ j ∈ range (i + 1), ∑ m ∈ range (l + 1), |tw w j m| / |4 * ((j : ℝ) + m) ^ 2 - 1| =
          ∑ m ∈ Ico 1 (l + 1), |tw w j m| / |4 * ((j : ℝ) + m) ^ 2 - 1| := fun j _ => by
        rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), tw_zero_right hw]; simp
      rw [sum_congr rfl h1, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
      rw [sum_eq_zero fun m _ => by rw [tw_zero_left hw]; simp, zero_add, zero_add]
      have h2 : ∀ j ∈ Ico 1 (i + 1), ∀ m ∈ Ico 1 (l + 1), |tw w j m| / |4 * ((j : ℝ) + m) ^ 2 - 1| ≤
          M * E ^ (i + 1) * (√((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1)) := by
        intro j hj m hm
        rw [mem_Ico] at hj hm
        have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm.1
        have h3 : 0 < 4 * ((j : ℝ) + m) ^ 2 - 1 := by nlinarith
        rw [abs_of_pos h3, ← mul_div_assoc]
        refine div_le_div_of_nonneg_right ((hle j m (by omega) (by omega)).trans ?_) h3.le
        have : E ^ j ≤ E ^ (i + 1) := pow_le_pow_right₀ hE1 (by omega)
        calc M * (√((j : ℝ) + m) * E ^ j) ≤ M * (√((j : ℝ) + m) * E ^ (i + 1)) := by gcongr
          _ = _ := by ring
      refine (sum_le_sum fun j hj => sum_le_sum fun m hm => h2 j hj m hm).trans ?_
      simp_rw [← mul_sum]
      have h3 := sing_sum i l
      have h4 : √((i : ℝ) + l + 1) ≤ q := Real.sqrt_le_sqrt (by linarith)
      calc _ ≤ M * E ^ (i + 1) * (1 / 2 * √((i : ℝ) + l + 1)) := by gcongr
        _ ≤ M * E ^ (i + 1) * (1 / 2 * q) := by gcongr
        _ = _ := by ring
    clear_value M E q
    have T3 : ∑ j ∈ range (i + 1), ∑ m ∈ range (l + 1),
        2 * δ * Γ / K ^ 2 * (4 * (M * (q * E ^ (j + 1)))) ≤ 1 / 8 * (M * (q * E ^ (i + 1))) := by
      simp_rw [sum_const, card_range, nsmul_eq_mul]
      have h1 : ∀ j ∈ range (i + 1), ((l + 1 : ℕ) : ℝ) * (2 * δ * Γ / K ^ 2 * (4 * (M * (q * E ^ (j + 1))))) =
          ((l + 1 : ℕ) : ℝ) * (2 * δ * Γ / K ^ 2 * (4 * (M * q))) * E ^ (j + 1) := fun j _ => by ring
      rw [sum_congr rfl h1, ← mul_sum]
      have h2 := geom_bound hlam hKr hEd hE2 (i + 1)
      have h3 : ((l + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast hl
      calc _ ≤ (K : ℝ) * (2 * δ * Γ / K ^ 2 * (4 * (M * q))) * (2 * K / lam * E ^ (i + 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_right h3 (by positivity)) h2
              (sum_nonneg fun _ _ => by positivity) (by positivity)
        _ = 8 * (2 * δ * Γ) / lam * (M * (q * E ^ (i + 1))) := by
            have e : (K : ℝ) * (2 * δ * Γ / K ^ 2 * (4 * (M * q))) * (2 * K / lam * E ^ (i + 1)) =
              (2 * δ * Γ) / lam * 8 * (M * (q * E ^ (i + 1))) * (K / K) ^ 2 := by ring
            rw [e, div_self hKr.ne']; ring
        _ = _ := by
            rw [show 8 * (2 * δ * Γ) / lam = 1 / 8 by
              rw [div_eq_div_iff hlam.ne' (by norm_num), hlamd]; ring]
    rw [hMe] at hS
    have h5 : M * (q * E ^ (i + 1)) * (3 / 8) ≤ 16 * Θ / √K * q := by linarith
    have h6 : M * q ≤ M * (q * E ^ (i + 1)) := by
      rw [← mul_assoc]; exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ hE1)
    have h7 : M * (3 / 8) * q ≤ 16 * Θ / √K * q := by nlinarith
    have h8 := le_of_mul_le_mul_right h7 hq0
    have h9 : 16 * Θ / √K * (8 / 3) ≤ 43 * Θ / √K := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right (by linarith) hsK.le
    linarith
  intro i l hi hl
  refine (hle i l hi hl).trans ?_
  have hexp : E ^ i ≤ Real.exp (lam * C₀) := by
    calc E ^ i ≤ E ^ (C₀ * K) := pow_le_pow_right₀ hE1 hi
      _ ≤ Real.exp (lam / K) ^ (C₀ * K) :=
          pow_le_pow_left₀ (by linarith) (by rw [hEd, add_comm]; exact Real.add_one_le_exp _) _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp
  rw [Real.sqrt_div (by positivity)]
  calc _ ≤ 43 * Θ / √K * (√((i : ℝ) + l) * Real.exp (lam * C₀)) := by gcongr
    _ = _ := by ring

end SquareRootGrowth
