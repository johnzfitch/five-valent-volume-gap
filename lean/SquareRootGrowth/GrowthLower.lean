/-
"Square-root growth on the half-step family", Section 5: the energy bound above the row `K`.
-/
import SquareRootGrowth.GrowthBudget

namespace SquareRootGrowth

open Finset UniformGap

lemma band_le {Γ : ℝ} {K a : ℕ} (C₀ : ℕ) (hw : Win Γ K a) (h : (C₀ + 2 : ℝ) * Γ ≤ K) : (C₀ + 2) * K ≤ a := by
  have h5 : (0 : ℝ) < Γ := by linarith [hw.one]
  have : ((C₀ + 2 : ℕ) * K : ℝ) ≤ a := by
    push_cast
    refine le_of_mul_le_mul_left ?_ h5
    nlinarith [(Nat.cast_nonneg K : (0 : ℝ) ≤ K), hw.low]
  exact_mod_cast this

/-- The row `K` in the variables of the identity. -/
lemma row_B {Γ : ℝ} (hΓ : 1 ≤ Γ) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ, ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K →
    Win Γ K a → OnNodes K a w →
      ∑ l ∈ range K, qq K l * (lX a (K + l) * w K (l + 1) - lY K a (K - l) * w K l) ^ 2 ≤ C * forceN K a w ∧
      ∀ l ≤ K, w K l ^ 2 ≤ C * (forceN K a w / a ^ 2) := by
  obtain ⟨C₁, hC₁, K₁, h1⟩ := row_tw hΓ 2
  obtain ⟨M, hM, K₂, h2⟩ := mix_band hΓ 2
  refine ⟨C₁ + 484 * Γ ^ 3 * M ^ 2 + M ^ 2, by positivity, K₁ + K₂ + ⌈4 * Γ⌉₊ + 2, fun K a w hK hwin hw => ?_⟩
  have h4Γ : 4 * Γ ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have ha : (2 + 2) * K ≤ a := band_le 2 hwin (by push_cast; linarith)
  have hr := h1 K a w (by omega) hwin ha hw K (by omega)
  have hs := (h2 K a w (by omega) hwin ha hw).1
  have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast (show 2 ≤ K by omega)
  have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
  have hF := forceN_nonneg K a w
  set Θ : ℝ := √(forceN K a w) / a with hΘ
  have hΘ0 : 0 ≤ Θ := by positivity
  have hΘ2 : Θ ^ 2 = forceN K a w / a ^ 2 := by rw [hΘ, div_pow, Real.sq_sqrt hF]
  have hΘ3 : (a : ℝ) ^ 2 * Θ ^ 2 = forceN K a w := by rw [hΘ2]; field_simp
  have hq0 : 0 ≤ forceN K a w / a ^ 2 := by positivity
  constructor
  swap
  · intro l hl
    have := sq_le_of_abs' ((abs_w_le w K l).trans (hs K l (by omega) hl))
    rw [mul_pow, hΘ2] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ hq0)
    have : 0 ≤ 484 * Γ ^ 3 * M ^ 2 := by positivity
    linarith
  have hsite : ∀ l ∈ range K, qq K l * (lX a (K + l) * w K (l + 1) - lY K a (K - l) * w K l) ^ 2 ≤
      a ^ 2 * (qq K l * (tw w K (l + 1) - tw w K l) ^ 2) + 2 * K * (242 * Γ ^ 2 * M ^ 2 * Θ ^ 2) := by
    intro l hl
    rw [mem_range] at hl
    have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hKa : (K : ℝ) ^ 2 ≤ Γ * a := hwin.low
    have haK : (a : ℝ) ≤ Γ * K ^ 2 := hwin.up
    have h4a : (4 : ℝ) * K ≤ a := by exact_mod_cast (by omega : 4 * K ≤ a)
    -- the links
    have d1 : |lX a (K + l) - a / 2| ≤ 5 * Γ := by
      refine (lx_dev (a := a) (n := K + l) (by omega) (by omega)).trans ?_
      push_cast
      have e1 : ((K : ℝ) + l) ^ 2 / a ≤ 4 * Γ := by
        rw [div_le_iff₀ har]
        have : ((K : ℝ) + l) ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      have e2 : (a : ℝ) / ((K : ℝ) + l) ^ 2 ≤ Γ := by
        rw [div_le_iff₀ (by positivity)]
        have : (K : ℝ) ^ 2 ≤ (K + l) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
        nlinarith
      linarith
    have d2 : |lY K a (K - l) - a / 2| ≤ 5 * Γ := by
      unfold lY; push_cast
      have ht0 : (0 : ℝ) ≤ K - 1 / 2 + (K - l) := by linarith
      refine (ly_dev (by omega) (pow_le_pow_left₀ ht0 (by linarith) 2)).trans ?_
      have : ((K : ℝ) - 1 / 2 + (K - l)) ^ 2 / (2 * a) ≤ 2 * Γ := by
        rw [div_le_iff₀ (by positivity)]
        have : ((K : ℝ) - 1 / 2 + (K - l)) ^ 2 ≤ (2 * K) ^ 2 := pow_le_pow_left₀ ht0 (by linarith) 2
        nlinarith
      linarith
    -- the gauge
    have g1 := gg_step (n := K + l) (by omega)
    have g2 : |gg (K + l + 1) - gg (K + l)| * (a / 2) ≤ Γ := by
      have : |gg (K + l + 1) - gg (K + l)| ≤ 1 / (4 * (K : ℝ) ^ 2) := by
        refine g1.trans (one_div_le_one_div_of_le (by positivity) ?_)
        push_cast; gcongr; linarith
      calc _ ≤ 1 / (4 * (K : ℝ) ^ 2) * (Γ * K ^ 2 / 2) := by gcongr
        _ = Γ / 8 := by field_simp; norm_num
        _ ≤ Γ := by linarith
    have s1 := hs K l (by omega) hl.le
    have s2 := hs K (l + 1) (by omega) hl
    have w1 := (abs_w_le w K l).trans s1
    have w2 := (abs_w_le w K (l + 1)).trans s2
    have hMΘ : 0 ≤ M * Θ := by positivity
    have key : |lX a (K + l) * w K (l + 1) - lY K a (K - l) * w K l| ≤
        a / 2 * |tw w K (l + 1) - tw w K l| + 11 * Γ * (M * Θ) := by
      have e : lX a (K + l) * w K (l + 1) - lY K a (K - l) * w K l =
          a / 2 * gg (K + l + 1) * (tw w K (l + 1) - tw w K l) + (gg (K + l + 1) - gg (K + l)) * (a / 2) * tw w K l +
            (lX a (K + l) - a / 2) * w K (l + 1) - (lY K a (K - l) - a / 2) * w K l := by
        have f1 := tw_mul w K (l + 1)
        have f2 := tw_mul w K l
        rw [← add_assoc] at f1
        linear_combination (-(a : ℝ) / 2) * f1 + (a : ℝ) / 2 * f2
      have q1 : |a / 2 * gg (K + l + 1) * (tw w K (l + 1) - tw w K l)| ≤ a / 2 * |tw w K (l + 1) - tw w K l| := by
        rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) (gg_nonneg _))]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        exact mul_le_of_le_one_right (by positivity) (gg_le_one _)
      have q2 : |(gg (K + l + 1) - gg (K + l)) * (a / 2) * tw w K l| ≤ Γ * (M * Θ) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ a / 2 by positivity)]
        exact mul_le_mul g2 s1 (abs_nonneg _) (by linarith)
      have q3 : |(lX a (K + l) - a / 2) * w K (l + 1)| ≤ 5 * Γ * (M * Θ) := by
        rw [abs_mul]; exact mul_le_mul d1 w2 (abs_nonneg _) (by linarith)
      have q4 : |(lY K a (K - l) - a / 2) * w K l| ≤ 5 * Γ * (M * Θ) := by
        rw [abs_mul]; exact mul_le_mul d2 w1 (abs_nonneg _) (by linarith)
      rw [e]
      refine (abs_sub _ _).trans ?_
      refine le_trans (add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add q1 q2)) q3)) q4) ?_
      linarith
    have h5 := sq_le_of_abs' key
    have h6 : (a / 2 * |tw w K (l + 1) - tw w K l| + 11 * Γ * (M * Θ)) ^ 2 ≤
        a ^ 2 * (tw w K (l + 1) - tw w K l) ^ 2 + 242 * Γ ^ 2 * M ^ 2 * Θ ^ 2 := by
      have e := sq_abs (tw w K (l + 1) - tw w K l)
      rw [← e]
      nlinarith [sq_nonneg (a / 2 * |tw w K (l + 1) - tw w K l| - 11 * Γ * (M * Θ)),
        sq_nonneg (a * |tw w K (l + 1) - tw w K l|)]
    calc _ ≤ qq K l * (a ^ 2 * (tw w K (l + 1) - tw w K l) ^ 2 + 242 * Γ ^ 2 * M ^ 2 * Θ ^ 2) :=
          mul_le_mul_of_nonneg_left (h5.trans h6) (qq_nonneg K l)
      _ = a ^ 2 * (qq K l * (tw w K (l + 1) - tw w K l) ^ 2) + qq K l * (242 * Γ ^ 2 * M ^ 2 * Θ ^ 2) := by ring
      _ ≤ _ := by gcongr; exact qq_le hl
  refine (sum_le_sum hsite).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul]
  have t1 := mul_le_mul_of_nonneg_left hr (sq_nonneg (a : ℝ))
  have t1' : (a : ℝ) ^ 2 * (C₁ * (forceN K a w / a ^ 2)) = C₁ * forceN K a w := by field_simp
  have t2 : (K : ℝ) * (2 * K * (242 * Γ ^ 2 * M ^ 2 * Θ ^ 2)) ≤ 484 * Γ ^ 3 * M ^ 2 * forceN K a w := by
    have h7 : (K : ℝ) ^ 2 ≤ Γ * a ^ 2 := by
      refine hwin.low.trans ?_
      have : (a : ℝ) ≤ a ^ 2 := by nlinarith
      gcongr
    calc _ = 484 * Γ ^ 2 * M ^ 2 * Θ ^ 2 * (K : ℝ) ^ 2 := by ring
      _ ≤ 484 * Γ ^ 2 * M ^ 2 * Θ ^ 2 * (Γ * a ^ 2) := by gcongr
      _ = 484 * Γ ^ 3 * M ^ 2 * (a ^ 2 * Θ ^ 2) := by ring
      _ = _ := by rw [hΘ3]
  have t3 : 0 ≤ M ^ 2 * forceN K a w := by positivity
  rw [t1'] at t1
  linarith

/-- **Lemma 5.1**: the energy above the row `K`. -/
theorem energy_bound {Γ ε : ℝ} (hΓ : 1 ≤ Γ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 40) : ∃ c C : ℝ, 4 ≤ c ∧ 0 < C ∧ ∃ K₀ : ℕ,
    ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K → Win Γ K a → OnNodes K a w →
      ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 +
        ∑ i ∈ range a, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l +
        ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l ≤ C * forceN K a w := by
  classical
  obtain ⟨C₁, hC₁, K₁, hrow⟩ := row_B hΓ
  set c : ℝ := 500 * Γ ^ 2 / ε with hc
  have hc4 : 4 ≤ c := by
    rw [hc, le_div_iff₀ h0]; nlinarith [one_le_pow₀ (n := 2) hΓ]
  have hcε : 208896 * Γ ^ 4 ≤ ε * c ^ 2 := by
    have : ε * c ^ 2 = 250000 * Γ ^ 4 / ε := by rw [hc]; field_simp; norm_num
    rw [this, le_div_iff₀ h0]
    have : 0 < Γ ^ 4 := by positivity
    nlinarith
  refine ⟨c, 4 * ((1800 + 8 * c / ε) + 2 * c * C₁ + 18 * Γ ^ 4 * C₁), hc4, by positivity,
    K₁ + 40 + ⌈4 * Γ ^ 2⌉₊, fun K a w hK hwin hw => ?_⟩
  have hK40 : 40 ≤ K := by omega
  have hK1 : 1 ≤ K := by omega
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK40
  have hKΓ' : 4 * Γ ^ 2 ≤ K := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
  have hKΓ : 2 * Γ ≤ √K := Real.le_sqrt_of_sq_le (by linarith)
  have hF := forceN_nonneg K a w
  obtain ⟨r1, r2⟩ := hrow K a w (by omega) hwin hw
  have hhalf := half_energy (a := a) h0 (by linarith) (show 0 < c by linarith) (by omega) hw
  have hw0 : ∀ i, w i 0 = 0 := fun i => hw i 0 (by rw [mem_nodes]; omega)
  have hv0 : ∀ i, cu K w i 0 = 0 := fun i => by unfold cu; rw [hw0]; simp
  have hKa : K ≤ a := by
    have := band_le 0 hwin (by push_cast; nlinarith); omega
  -- the lowest row of the pairing
  have hR : ∑ i ∈ range a, ∑ l ∈ range (K + 1), rowT ε c K a w i l ≤ 2 * c * C₁ * forceN K a w := by
    rw [sum_eq_single (K - 1) (fun i _ hi => sum_eq_zero fun l _ => by
      unfold rowT; rw [ite_eq_right (by omega)]) (fun h => absurd (mem_range.2 (by omega)) h)]
    rw [sum_range_succ]
    have e0 : rowT ε c K a w (K - 1) K = 0 := by unfold rowT; rw [wβ_top]; simp
    rw [e0, add_zero]
    have : ∑ l ∈ range K, rowT ε c K a w (K - 1) l ≤ ∑ l ∈ range K, 2 * c *
        (qq K l * (lX a (K + l) * w K (l + 1) - lY K a (K - l) * w K l) ^ 2) := by
      refine sum_le_sum fun l hl => ?_
      rw [mem_range] at hl
      unfold rowT
      rw [ite_eq_left (by omega)]
      have e1 : Bp (lX a) (lY K a) (cu K w) (K - 1) l = lX a (K + l) * w K (l + 1) - lY K a (K - l) * w K l := by
        unfold Bp
        rw [show K - 1 + l + 1 = K + l by omega, show K - 1 + 1 = K by omega, cu_ge le_rfl, cu_ge le_rfl]
        congr 3; push_cast [hK1]; ring
      rw [e1, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h3 := qq_gb (c := c) (i := K - 1) (by linarith) hK1 hl
      have h4 := ph_le_one h0.le K (K - 1)
      have h5 := gb_nonneg (c := c) (by linarith) K (K - 1) l
      have hlr : (l : ℝ) ≤ K := by exact_mod_cast hl.le
      have h6 : 0 ≤ (K : ℝ) * (K - l) * gb c K (K - 1) l :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) h5
      have e2 : wβ ε c K (K - 1) l = ph ε K (K - 1) * (2 * (K * (K - l) * gb c K (K - 1) l)) := by unfold wβ; ring
      rw [e2]
      calc _ ≤ 1 * (2 * (K * (K - l) * gb c K (K - 1) l)) := by gcongr
        _ ≤ _ := by linarith
    refine this.trans ?_
    rw [← mul_sum]
    calc _ ≤ 2 * c * (C₁ * forceN K a w) := by gcongr
      _ = _ := by ring
  -- the diagonal
  have hD : ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 -
      ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l -
        72 * Γ ^ 4 * C₁ * forceN K a w ≤
      4 * ∑ i ∈ range a, ∑ l ∈ range K, diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l *
        cu K w (i + 1) (l + 1) ^ 2 := by
    have hcut : ∑ i ∈ range a, ∑ l ∈ range K, (if i + 1 = K then 24 * Γ ^ 2 * K ^ 2 * VV K i else 0) *
        cu K w (i + 1) (l + 1) ^ 2 ≤ 72 * Γ ^ 4 * C₁ * forceN K a w := by
      rw [sum_eq_single (K - 1) (fun i _ hi => sum_eq_zero fun l _ => by
        rw [ite_eq_right (by omega)]; ring) (fun h => absurd (mem_range.2 (by omega)) h)]
      rw [ite_eq_left (by omega), show K - 1 + 1 = K by omega, ← mul_sum]
      have h3 : ∑ l ∈ range K, cu K w K (l + 1) ^ 2 ≤ K * (C₁ * (forceN K a w / a ^ 2)) := by
        refine (sum_le_sum fun l hl => ?_).trans (by rw [sum_const, card_range, nsmul_eq_mul])
        rw [cu_ge le_rfl]; exact r2 (l + 1) (mem_range.1 hl)
      have hV : VV K (K - 1) ≤ 3 * K := by unfold VV; push_cast [hK1]; linarith
      have hV0 := (VV_pos K (K - 1)).le
      have har : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
      have hK4 : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
        calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
          _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hwin.low 2
          _ = _ := by ring
      calc _ ≤ 24 * Γ ^ 2 * K ^ 2 * (3 * K) * (K * (C₁ * (forceN K a w / a ^ 2))) := by gcongr
        _ = 72 * Γ ^ 2 * C₁ * (forceN K a w / a ^ 2) * K ^ 4 := by ring
        _ ≤ 72 * Γ ^ 2 * C₁ * (forceN K a w / a ^ 2) * (Γ ^ 2 * a ^ 2) := by gcongr
        _ = _ := by field_simp
    have hsite : ∀ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 -
        ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l -
          ∑ l ∈ range K, (if i + 1 = K then 24 * Γ ^ 2 * K ^ 2 * VV K i else 0) * cu K w (i + 1) (l + 1) ^ 2 ≤
        4 * ∑ l ∈ range K, diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l * cu K w (i + 1) (l + 1) ^ 2 := by
      intro i _
      rcases Nat.lt_or_ge (i + 1) K with hi | hi
      · have hv : ∀ l, cu K w (i + 1) l = 0 := cu_lt hi w
        have : 0 ≤ ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l := by
          refine sum_nonneg fun l hl => mul_nonneg ?_ (by positivity)
          rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
          · exact (fB_pos h0 (by linarith) (by linarith) hK1 h).le
          · rw [wβ_top, wβ_top]; norm_num
        simp only [hv]; simp; exact this
      · have habs := row_absorb h0 (by linarith) hK40 hwin hc4 hKΓ hcε (cu K w) hv0 hi
        have h3 : ∑ l ∈ range K, (ph ε K (i + 1) * K ^ 2 - (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) -
            (if i + 1 = K then 24 * Γ ^ 2 * K ^ 2 * VV K i else 0)) * cu K w (i + 1) (l + 1) ^ 2 ≤
            ∑ l ∈ range K, 4 * diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l * cu K w (i + 1) (l + 1) ^ 2 := by
          refine sum_le_sum fun l _ => ?_
          by_cases hn : (i + 1, l + 1) ∈ nodes K a
          · exact mul_le_mul_of_nonneg_right (diag_low h0.le h1 hK40 hwin hc4 hi hn) (sq_nonneg _)
          · rw [cu_ge hi, hw _ _ hn]; simp
        have e4 : ∑ l ∈ range K, 4 * diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l * cu K w (i + 1) (l + 1) ^ 2 =
            4 * ∑ l ∈ range K, diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l * cu K w (i + 1) (l + 1) ^ 2 := by
          rw [mul_sum]; exact sum_congr rfl fun l _ => by ring
        rw [e4] at h3
        simp only [sub_mul, sum_sub_distrib] at h3
        linarith
    have h4 := sum_le_sum hsite
    simp only [sum_sub_distrib] at h4
    rw [← mul_sum] at h4
    linarith
  have hA0 : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l :=
    sum_nonneg fun i _ => sum_nonneg fun l hl =>
      mul_nonneg (dα_nonneg hK1 (mem_range.1 hl)) (by positivity)
  linarith

end SquareRootGrowth
