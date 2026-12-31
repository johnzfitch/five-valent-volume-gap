/-
"Square-root growth on the half-step family", Section 4 on a band: the mixed differences are summable, so the array is
equicontinuous in the rescaled variables, and it can be cut off at a multiple of `K` at a bounded cost.
-/
import SquareRootGrowth.GrowthVolterra

namespace SquareRootGrowth

open Finset UniformGap

/-- The singular coefficient. -/
noncomputable def sg (j m : ℕ) : ℝ := if 1 ≤ j ∧ 1 ≤ m then √((j : ℝ) + m) / (4 * ((j : ℝ) + m) ^ 2 - 1) else 0

lemma sg_symm (j m : ℕ) : sg j m = sg m j := by
  unfold sg; simp only [and_comm, add_comm (j : ℝ)]

lemma mix_band {Γ : ℝ} (hΓ : 1 ≤ Γ) (C₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K →
    Win Γ K a → (C₀ + 2) * K ≤ a → OnNodes K a w → (∀ i l, i ≤ C₀ * K → l ≤ K →
      |tw w i l| ≤ C * (√(forceN K a w) / a)) ∧ ∀ j m, j + 1 ≤ C₀ * K → m + 1 ≤ K →
      |mix (tw w) j m| ≤ 4 / a * |cellZ K a w j m| + C * (√(forceN K a w) / a) / √K * sg j m
        + C * (√(forceN K a w) / a) / K ^ 2 := by
  obtain ⟨C, hC, K₀, h⟩ := band_bound hΓ C₀
  set δ : ℝ := (C₀ + 2) ^ 2 * Γ with hδ
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  set C' : ℝ := C * (1 + C₀) with hC'
  have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  have hC'0 : 0 < C' := by positivity
  refine ⟨C' * (1 + 8 * δ * Γ), by positivity, K₀, fun K a w hK0 hwin ha hw => ?_⟩
  have hKr : (0 : ℝ) < K := by exact_mod_cast hwin.K1
  have har : (0 : ℝ) < a := by
    have := hwin.low; have : 0 < (K : ℝ) ^ 2 := by positivity
    nlinarith
  have hb := h K a w hK0 hwin ha hw
  set Θ : ℝ := √(forceN K a w) / a with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hsup : ∀ i l, i ≤ C₀ * K → l ≤ K → |tw w i l| ≤ C' * Θ := by
    intro i l hi hl
    refine (hb i l hi hl).trans ?_
    have h1 : √(((i : ℝ) + l) / K) ≤ 1 + C₀ := by
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hKr]
      have : (i : ℝ) ≤ C₀ * K := by exact_mod_cast hi
      have : (l : ℝ) ≤ K := by exact_mod_cast hl
      nlinarith [mul_nonneg hC0 hKr.le, mul_nonneg (mul_nonneg hC0 hC0) hKr.le]
    calc _ ≤ C * Θ * (1 + C₀) := by gcongr
      _ = _ := by rw [hC']; ring
  refine ⟨fun i l hi hl => (hsup i l hi hl).trans ?_, fun j m hj hm => ?_⟩
  · have : 0 ≤ C' * Θ * (8 * δ * Γ) := by positivity
    linarith
  have hc : (j, m) ∈ cells K a := band_cell ha hj hm
  obtain ⟨d1, d2, d3, d4⟩ := band_dev hwin hj hc
  refine (mix_le (hw 0 0 (by rw [mem_nodes]; omega)) (mem_cells.1 hc).2.1 d1 d2 d3 d4).trans ?_
  have h1 : |tw w j m| / |4 * ((j : ℝ) + m) ^ 2 - 1| ≤ C' * (1 + 8 * δ * Γ) * Θ / √K * sg j m := by
    unfold sg
    split_ifs with h0
    · have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast h0.1
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast h0.2
      have h3 : 0 < 4 * ((j : ℝ) + m) ^ 2 - 1 := by nlinarith
      rw [abs_of_pos h3, ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ((hb j m (by omega) (by omega)).trans ?_) h3.le
      rw [Real.sqrt_div (by positivity)]
      have : C ≤ C' * (1 + 8 * δ * Γ) := by
        rw [hC']
        calc C = C * 1 * 1 := by ring
          _ ≤ C * (1 + C₀) * (1 + 8 * δ * Γ) := by
            have : 0 ≤ 8 * δ * Γ := by positivity
            gcongr <;> linarith
      calc _ = C * Θ / √K * √((j : ℝ) + m) := by ring
        _ ≤ _ := by gcongr
    · have : tw w j m = 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | h1
        · exact tw_zero_left hw m
        · obtain rfl : m = 0 := by omega
          exact tw_zero_right hw j
      rw [this]; simp
  have h2 : 2 * δ / a * (|tw w (j + 1) (m + 1)| + |tw w j m| + |tw w j (m + 1)| + |tw w (j + 1) m|) ≤
      C' * (1 + 8 * δ * Γ) * Θ / K ^ 2 := by
    have h4 : |tw w (j + 1) (m + 1)| + |tw w j m| + |tw w j (m + 1)| + |tw w (j + 1) m| ≤ 4 * (C' * Θ) := by
      linarith [hsup (j + 1) (m + 1) hj hm, hsup j m (by omega) (by omega), hsup j (m + 1) (by omega) hm,
        hsup (j + 1) m hj (by omega)]
    have hcoef : 2 * δ / a ≤ 2 * δ * Γ / K ^ 2 := by
      rw [div_le_div_iff₀ har (by positivity)]
      nlinarith [hwin.low]
    calc _ ≤ 2 * δ * Γ / K ^ 2 * (4 * (C' * Θ)) := mul_le_mul hcoef h4 (by positivity) (by positivity)
      _ = C' * (8 * δ * Γ) * Θ / K ^ 2 := by ring
      _ ≤ _ := by gcongr; linarith
  linarith

lemma sum_sg_strip {p q : ℕ} (h : p ≤ q) (l : ℕ) : ∑ j ∈ Ico p q, ∑ m ∈ range l, sg j m ≤ √((q : ℝ) - p) := by
  rcases l with _ | l
  · simp
  refine le_trans (le_of_eq (sum_congr rfl fun j _ => ?_)) (sing_strip h l)
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)]
  have : sg j 0 = 0 := by simp [sg]
  rw [this, zero_add]
  refine sum_congr rfl fun m hm => ?_
  have hm1 : 1 ≤ m := (mem_Ico.1 hm).1
  simp [sg, hm1]

lemma sqrt_quarter {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ √√x ∧ √x ≤ √√x := by
  have h2 : √x ≤ 1 := Real.sqrt_le_one.2 h1
  have h3 : ∀ y : ℝ, 0 ≤ y → y ≤ 1 → y ≤ √y := fun y hy hy1 => Real.le_sqrt_of_sq_le (by nlinarith)
  exact ⟨(h3 x h0 h1).trans (h3 _ (Real.sqrt_nonneg _) h2), h3 _ (Real.sqrt_nonneg _) h2⟩

/-- Equicontinuity in both variables on a band. -/
lemma band_equi {Γ : ℝ} (hΓ : 1 ≤ Γ) (C₀ : ℕ) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K →
    Win Γ K a → (C₀ + 2) * K ≤ a → OnNodes K a w →
    (∀ i i' l, i ≤ i' → i' ≤ C₀ * K → i' ≤ i + K → l ≤ K →
      |tw w i' l - tw w i l| ≤ C * (√(forceN K a w) / a) * √√(((i' : ℝ) - i) / K)) ∧
    ∀ i l l', l ≤ l' → l' ≤ K → i ≤ C₀ * K →
      |tw w i l' - tw w i l| ≤ C * (√(forceN K a w) / a) * √√(((l' : ℝ) - l) / K) := by
  obtain ⟨C, hC, K₀, h⟩ := mix_band hΓ C₀
  have hC0 : (0 : ℝ) ≤ C₀ := Nat.cast_nonneg _
  refine ⟨16 * (1 + C₀) + C + C * (1 + C₀), by positivity, K₀, fun K a w hK0 hwin ha hw => ?_⟩
  have hK1 := hwin.K1
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK1
  obtain ⟨-, hmix⟩ := h K a w hK0 hwin ha hw
  set Θ : ℝ := √(forceN K a w) / a with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  -- one rectangle: `n` the short side, `N ≤ (1 + C₀) K` the long side
  have key : ∀ (p q p' q' : ℕ) (n N : ℝ), p ≤ q → p' ≤ q' → q ≤ C₀ * K → q' ≤ K → 0 ≤ n → 0 ≤ N → n ≤ K →
      N ≤ (1 + C₀) * K → ((q : ℝ) - p) * ((q' : ℝ) - p') = n * N →
      (∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', sg j m ≤ √n) →
      ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', |mix (tw w) j m| ≤
        (16 * (1 + C₀) + C + C * (1 + C₀)) * Θ * √√(n / K) := by
    intro p q p' q' n N h1 h2 h3 h4 hn hN hnK hNK he hsg
    have hx0 : 0 ≤ n / K := by positivity
    have hx1 : n / K ≤ 1 := (div_le_one hKr).2 hnK
    obtain ⟨x1, x2⟩ := sqrt_quarter hx0 hx1
    have h5 : ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', |mix (tw w) j m| ≤
        ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', (4 / a * |cellZ K a w j m| + C * Θ / √K * sg j m + C * Θ / K ^ 2) :=
      sum_le_sum fun j hj => sum_le_sum fun m hm => by
        rw [mem_Ico] at hj hm; exact hmix j m (by omega) (by omega)
    refine h5.trans ?_
    simp_rw [sum_add_distrib, ← mul_sum]
    have t1 := rect_force (a := a) w h1 h2 h4 hK1 fun j hj m hm => by
      rw [mem_Ico] at hj hm; exact band_cell ha (by omega) (by omega)
    have t2 : √(16 * √((q : ℝ) - p) * √((q' : ℝ) - p') / K) ≤ 4 * (1 + C₀) * √√(n / K) := by
      rw [mul_assoc, ← Real.sqrt_mul (by have : (p : ℝ) ≤ q := by exact_mod_cast h1
                                         linarith), he]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _), mul_div_assoc]
      have e1 : √(n * N) / K ≤ (1 + C₀) * √(n / K) := by
        rw [div_le_iff₀ hKr]
        refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
        rw [mul_pow, mul_pow, Real.sq_sqrt hx0]
        calc n * N ≤ n * ((1 + C₀) * K) := by gcongr
          _ = (1 + C₀) * (n / K) * K ^ 2 := by field_simp
          _ ≤ (1 + C₀) ^ 2 * (n / K) * K ^ 2 := by gcongr; nlinarith
      have e2 : 0 ≤ √(n / K) := Real.sqrt_nonneg _
      nlinarith [mul_nonneg hC0 e2, mul_nonneg (mul_nonneg hC0 hC0) e2]
    have t3 : 4 / (a : ℝ) * ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', |cellZ K a w j m| ≤
        16 * (1 + C₀) * Θ * √√(n / K) := by
      calc _ ≤ 4 / (a : ℝ) * (4 * (1 + C₀) * √√(n / K) * √(forceN K a w)) := by
            refine mul_le_mul_of_nonneg_left (t1.trans ?_) (by positivity)
            gcongr
        _ = _ := by rw [hΘ]; ring
    have t4 : C * Θ / √K * ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', sg j m ≤ C * Θ * √√(n / K) := by
      calc _ ≤ C * Θ / √K * √n := by gcongr
        _ = C * Θ * √(n / K) := by rw [Real.sqrt_div hn]; ring
        _ ≤ _ := by gcongr
    have t5 : ∑ j ∈ Ico p q, ∑ m ∈ Ico p' q', C * Θ / (K : ℝ) ^ 2 ≤ C * (1 + C₀) * Θ * √√(n / K) := by
      simp_rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
      rw [Nat.cast_sub h1, Nat.cast_sub h2, ← mul_assoc, he]
      calc _ = n / K * (N / K) * (C * Θ) := by ring
        _ ≤ √√(n / K) * (1 + C₀) * (C * Θ) := by
            have : N / K ≤ 1 + C₀ := (div_le_iff₀ hKr).2 hNK
            gcongr
        _ = _ := by ring
    calc _ ≤ 16 * (1 + C₀) * Θ * √√(n / K) + C * Θ * √√(n / K) + C * (1 + C₀) * Θ * √√(n / K) := by
          linarith
      _ = _ := by ring
  have hdiff : ∀ i l, tw w i l = ∑ j ∈ range i, ∑ m ∈ range l, mix (tw w) j m := fun i l =>
    (sum_mix (tw_zero_left hw) (tw_zero_right hw) i l).symm
  constructor
  · intro i i' l h1 h2 h3 h4
    have e : tw w i' l - tw w i l = ∑ j ∈ Ico i i', ∑ m ∈ Ico 0 l, mix (tw w) j m := by
      rw [hdiff i', hdiff i, sum_Ico_eq_sub _ h1]; simp only [range_eq_Ico]
    rw [e]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _)).trans ?_
    have h1r : (i : ℝ) ≤ i' := by exact_mod_cast h1
    have h3r : (i' : ℝ) ≤ i + K := by exact_mod_cast h3
    have h4r : (l : ℝ) ≤ K := by exact_mod_cast h4
    refine key i i' 0 l ((i' : ℝ) - i) l h1 (Nat.zero_le _) h2 h4 (by linarith) (Nat.cast_nonneg l) (by linarith)
      (by nlinarith [mul_nonneg hC0 hKr.le]) (by simp) ?_
    have := sum_sg_strip h1 l
    rwa [range_eq_Ico] at this
  · intro i l l' h1 h2 h3
    have e : tw w i l' - tw w i l = ∑ j ∈ Ico 0 i, ∑ m ∈ Ico l l', mix (tw w) j m := by
      rw [hdiff i l', hdiff i l, ← sum_sub_distrib, ← range_eq_Ico]
      exact sum_congr rfl fun j _ => (sum_Ico_eq_sub _ h1).symm
    rw [e]
    refine ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => abs_sum_le_sum_abs _ _)).trans ?_
    have h1r : (l : ℝ) ≤ l' := by exact_mod_cast h1
    have h2r : (l' : ℝ) ≤ K := by exact_mod_cast h2
    have h3r : (i : ℝ) ≤ C₀ * K := by exact_mod_cast h3
    refine key 0 i l l' ((l' : ℝ) - l) i (Nat.zero_le _) h1 h3 h2 (by linarith) (Nat.cast_nonneg i)
      (by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]) (by nlinarith) (by simp; ring) ?_
    rw [sum_comm]
    have := sum_sg_strip h1 i
    rw [range_eq_Ico] at this
    exact le_trans (le_of_eq (sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sg_symm _ _)) this

end SquareRootGrowth
