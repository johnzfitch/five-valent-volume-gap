/-
"Square-root growth on the half-step family", Section 6: the shell `K R ≤ i < 2 K R` away from the free wall, and the
two walls by telescoping. `K/R²` is the width `w` of the paper.
-/
import SquareRootGrowth.GrowthShell

namespace SquareRootGrowth

open Finset UniformGap

section
variable {K R i l n : ℕ} {q Y F C : ℝ} {w : ℕ → ℕ → ℝ}

/-- **Equation (31)**: the weight of a source in the shell. -/
lemma Dn_site (hK : 1 ≤ K) (hR : 1 ≤ R) (hi : K * R ≤ i) (h1 : 1 ≤ l) (h2 : l ≤ K) :
    1 / Dn K i l ≤ 1 / (K * R * √((2 * ((K : ℝ) - l) + 1) * (2 * l))) := by
  have hKR : (1 : ℝ) ≤ K * R := by exact_mod_cast Nat.mul_pos hK hR
  have hir : (K : ℝ) * R ≤ i := by exact_mod_cast hi
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast h1
  have hl2 : (l : ℝ) ≤ K := by exact_mod_cast h2
  have hz : (0 : ℝ) < (2 * ((K : ℝ) - l) + 1) * (2 * l) := mul_pos (by linarith) (by linarith)
  have hi1 : 1 ≤ i := by have : 1 ≤ K * R := Nat.mul_pos hK hR
                         omega
  refine one_div_le_one_div_of_le (mul_pos (by linarith) (Real.sqrt_pos.2 hz)) ?_
  refine le_trans ?_ (Dn_bounds hi1 h1 h2).1
  rw [le_div_iff₀ two_pos]
  unfold rn
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt hz.le]
  have h3 : ((K : ℝ) * R) ^ 2 * 2 ^ 2 ≤ (2 * i) * (2 * i + 2 * K) := by
    have : ((K : ℝ) * R) ^ 2 ≤ (i : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hir 2
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ i) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)]
  calc _ = ((K : ℝ) * R) ^ 2 * 2 ^ 2 * ((2 * ((K : ℝ) - l) + 1) * (2 * l)) := by ring
    _ ≤ (2 * i) * (2 * i + 2 * K) * ((2 * ((K : ℝ) - l) + 1) * (2 * l)) := by gcongr
    _ = _ := by ring

/-- Where the nearer wall is at distance `m`. -/
lemma Dn_wall (hK : 1 ≤ K) (hR : 1 ≤ R) (hi : K * R ≤ i) (h1 : 1 ≤ l) (h2 : l ≤ K) {m : ℝ} (hm : 0 < m)
    (h : (K : ℝ) * m ≤ (2 * ((K : ℝ) - l) + 1) * (2 * l)) : 1 / Dn K i l ≤ 1 / (K * R * √(K * m)) := by
  have hKR : (0 : ℝ) < K * R := by exact_mod_cast Nat.mul_pos hK hR
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine (Dn_site hK hR hi h1 h2).trans (one_div_le_one_div_of_le (mul_pos hKR (Real.sqrt_pos.2 (by positivity))) ?_)
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) hKR.le

lemma VV_shell (hK : 1 ≤ K) (hR : 1 ≤ R) (hi : K * R ≤ i) (hi2 : i ≤ 2 * (K * R)) :
    2 * ((K : ℝ) * R) ≤ VV K i ∧ VV K i ≤ 6 * (K * R) := by
  have hir : (K : ℝ) * R ≤ i := by exact_mod_cast hi
  have hir2 : (i : ℝ) ≤ 2 * (K * R) := by exact_mod_cast hi2
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have : (K : ℝ) ≤ K * R := le_mul_of_one_le_right (by linarith) hR1
  unfold VV; constructor <;> linarith

/-- **The incoming side**, one row. -/
lemma incoming_row (hK : 1 ≤ K) (hR : 1 ≤ R) (hw0 : ∀ i, w i 0 = 0) (hi : K * R ≤ i) (hi2 : i ≤ 2 * (K * R))
    (hY : 0 < Y) (hY1 : Y ≤ K) (hYw : (K : ℝ) / R ^ 2 ≤ Y) :
    ∑ l ∈ (range K).filter (fun l : ℕ => 2 * ((l : ℝ) + 1) < Y), w i (l + 1) ^ 2 / Dn K i (l + 1) ≤
      216 * (R * (Y * √Y) / (K * √K)) *
        ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hRr : (0 : ℝ) < R := by exact_mod_cast hR
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 hKr
  obtain ⟨V1, V2⟩ := VV_shell hK hR hi hi2
  have hVp := VV_pos K i
  set e : ℕ → ℝ := fun l => K * (K - l) / VV K i ^ 2 * mn K i l with he
  set E := ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 with hE
  have hmn : ∀ l, 0 < mn K i l := fun l => lt_min one_pos (by positivity)
  have hterm : ∀ l ∈ range K, 0 ≤ e l * (w i (l + 1) - w i l) ^ 2 := fun l hl => by
    have : (l : ℝ) + 1 ≤ K := by exact_mod_cast mem_range.1 hl
    exact mul_nonneg (mul_nonneg (div_nonneg (mul_nonneg hKr.le (by linarith)) (sq_nonneg _)) (hmn l).le) (sq_nonneg _)
  have hE0 : 0 ≤ E := sum_nonneg hterm
  -- the inverse weights
  have hinv : ∀ j : ℕ, 2 * ((j : ℝ) + 1) < Y → 0 < e j ∧
      1 / e j ≤ 72 * R ^ 2 * (1 + √Y * (1 / √(2 * j + 1 : ℝ))) := by
    intro j hj
    have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    have hkj : (K : ℝ) / 2 ≤ K - j := by linarith
    have hej : 0 < e j := mul_pos (div_pos (mul_pos hKr (by linarith)) (by positivity)) (hmn j)
    refine ⟨hej, ?_⟩
    have hs : 0 < √(2 * j + 1 : ℝ) := Real.sqrt_pos.2 (by positivity)
    have h1 : 1 ≤ mn K i j * (1 + √Y * (1 / √(2 * j + 1 : ℝ))) := by
      unfold mn
      rcases le_total 1 (√(2 * j + 1 : ℝ) * VV K i / (K * √K)) with h | h
      · rw [min_eq_left h, one_mul]
        exact le_add_of_nonneg_right (by positivity)
      · rw [min_eq_right h]
        have h3 : √(K : ℝ) ≤ √Y * R := by
          refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt hY.le]
          rwa [div_le_iff₀ (by positivity)] at hYw
        have h4 : 1 ≤ √(2 * j + 1 : ℝ) * VV K i / (K * √K) * (√Y * (1 / √(2 * j + 1 : ℝ))) := by
          have e1 : √(2 * j + 1 : ℝ) * VV K i / (K * √K) * (√Y * (1 / √(2 * j + 1 : ℝ))) =
            VV K i * √Y / (K * √K) := by field_simp
          rw [e1, le_div_iff₀ (by positivity), one_mul]
          calc (K : ℝ) * √K ≤ K * (√Y * R) := by gcongr
            _ = (K * R) * √Y := by ring
            _ ≤ _ := by gcongr; nlinarith [mul_pos hKr hRr]
        have h5 : 0 ≤ √(2 * j + 1 : ℝ) * VV K i / (K * √K) := by positivity
        linarith
    have h2 : 1 / (72 * (R : ℝ) ^ 2) ≤ K * (K - j) / VV K i ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have : VV K i ^ 2 ≤ (6 * ((K : ℝ) * R)) ^ 2 := pow_le_pow_left₀ hVp.le V2 2
      calc 1 * VV K i ^ 2 ≤ 36 * (K * K) * R ^ 2 := by linarith
        _ = K * (K / 2) * (72 * (R : ℝ) ^ 2) := by ring
        _ ≤ _ := by gcongr
    rw [div_le_iff₀ hej]
    have h3 : 0 ≤ 1 + √Y * (1 / √(2 * j + 1 : ℝ)) := by positivity
    calc (1 : ℝ) ≤ mn K i j * (1 + √Y * (1 / √(2 * j + 1 : ℝ))) := h1
      _ = 72 * R ^ 2 * (1 + √Y * (1 / √(2 * j + 1 : ℝ))) * (1 / (72 * (R : ℝ) ^ 2) * mn K i j) := by field_simp
      _ ≤ _ := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_right h2 (hmn j).le
  -- one site
  have hsite : ∀ l ∈ (range K).filter (fun l : ℕ => 2 * ((l : ℝ) + 1) < Y), w i (l + 1) ^ 2 / Dn K i (l + 1) ≤
      216 * (R * √Y / (K * √K)) * E := by
    intro l hl
    rw [mem_filter, mem_range] at hl
    obtain ⟨hlK, hlY⟩ := hl
    have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
    have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h1 : w i (l + 1) = ∑ j ∈ range (l + 1), (w i (j + 1) - w i j) := by
      rw [sum_range_sub (fun j => w i j), hw0]; ring
    have hjY : ∀ j ∈ range (l + 1), 2 * ((j : ℝ) + 1) < Y := fun j hj => by
      have : (j : ℝ) + 1 ≤ l + 1 := by exact_mod_cast mem_range.1 hj
      linarith
    have h2 : w i (l + 1) ^ 2 ≤ (∑ j ∈ range (l + 1), 1 / e j) * E := by
      rw [h1]
      refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (range (l + 1)) (f := fun j => 1 / e j)
        (g := fun j => e j * (w i (j + 1) - w i j) ^ 2) (fun j hj => (one_div_pos.2 (hinv j (hjY j hj)).1).le)
        (fun j hj => mul_nonneg (hinv j (hjY j hj)).1.le (sq_nonneg _))
        fun j hj => le_of_eq (by have := (hinv j (hjY j hj)).1.ne'; field_simp)).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (sum_nonneg fun j hj => (one_div_pos.2 (hinv j (hjY j hj)).1).le)
      exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega)) fun j hj _ => hterm j hj
    have h3 : ∑ j ∈ range (l + 1), 1 / e j ≤ 72 * R ^ 2 * (3 * (√Y * √((l : ℝ) + 1))) := by
      refine (sum_le_sum fun j hj => (hinv j (hjY j hj)).2).trans ?_
      rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_const, card_range, nsmul_eq_mul, mul_one]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 := sum_inv_sqrt (Nat.zero_le (l + 1))
      rw [← range_eq_Ico] at h4
      push_cast at h4 ⊢; rw [sub_zero] at h4
      have h5 : (l : ℝ) + 1 ≤ √Y * √((l : ℝ) + 1) := by
        rw [← Real.sqrt_mul hY.le]
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith
      have h6 := mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg Y)
      linarith
    have h7 := Dn_wall hK hR hi (show 1 ≤ l + 1 by omega) (by omega) (m := (l : ℝ) + 1) (by positivity)
      (by push_cast; nlinarith)
    have h8 : 1 / (K * R * √((K : ℝ) * (l + 1))) = 1 / (K * √K * R * √((l : ℝ) + 1)) := by
      rw [Real.sqrt_mul hKr.le]; ring
    rw [h8] at h7
    calc w i (l + 1) ^ 2 / Dn K i (l + 1) = w i (l + 1) ^ 2 * (1 / Dn K i (l + 1)) := by ring
      _ ≤ (72 * R ^ 2 * (3 * (√Y * √((l : ℝ) + 1))) * E) * (1 / (K * √K * R * √((l : ℝ) + 1))) := by
          refine mul_le_mul (h2.trans ?_) h7 (one_div_pos.2 (Dn_pos _ _ _)).le (by positivity)
          gcongr
      _ = _ := by field_simp; ring
  refine (sum_le_sum hsite).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hcard : (((range K).filter (fun l : ℕ => 2 * ((l : ℝ) + 1) < Y)).card : ℝ) ≤ Y := by
    have h1 : ((range K).filter (fun l : ℕ => 2 * ((l : ℝ) + 1) < Y)).card ≤ ⌊Y⌋₊ := by
      rw [← card_range ⌊Y⌋₊]
      refine card_le_card fun l hl => ?_
      rw [mem_filter] at hl
      rw [mem_range]
      refine Nat.lt_of_succ_le (Nat.le_floor ?_)
      push_cast; linarith [hl.2, (Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
    exact (Nat.cast_le.2 h1).trans (Nat.floor_le hY.le)
  calc _ ≤ Y * (216 * (R * √Y / (K * √K)) * E) := by gcongr
    _ = _ := by ring

end

end SquareRootGrowth
