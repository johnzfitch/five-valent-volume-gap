/-
"Square-root growth for four outer spins of bounded diameter", Section 6: what the energy gives on a range of rows.
-/
import SquareRootGrowth.DiamTailLower

namespace SquareRootGrowth.Diam

open Finset UniformGap

/-- The three sums on the rows `J ≤ i < i₁`; `F` is the normalised force. -/
structure ShellG (C q F : ℝ) (K J i₁ : ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  mass : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * q ^ 2 * K ^ 2 * F
  edge : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 ≤ C * q ^ 2 * F
  incr : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤ C * q ^ 2 * F

section
variable {Γ : ℝ} {K a J : ℕ} {N : Finset (ℕ × ℕ)} {x : ℕ → ℝ} {y : ℤ → ℝ}

section
variable {ε c q : ℝ} {w : ℕ → ℕ → ℝ} {i₁ i l : ℕ}

lemma edge_siteG (h0 : 0 < ε) (h1 : ε ≤ 1 / 40) (hc : 4 ≤ c) (hk : Lks Γ K a J N x y) (hV : 2 * VV K i₁ ≤ a)
    (hφ : ∀ i ≤ i₁, 1 ≤ q ^ 2 * ph ε K i) (hi : J - 1 ≤ i ∧ i < i₁ - 1) (hl : l < K) :
    K * (K - l) / VV K (i + 1) ^ 2 * mn K (i + 1) l * (w (i + 1) (l + 1) - w (i + 1) l) ^ 2 * (ε / 32 * a ^ 2) ≤
      q ^ 2 * sqB x y (cu J w) (wβ ε c K) i l := by
  have hwin := hk.win
  have hKJ := hk.KJ
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ha : (0 : ℝ) < a := by have := VV_pos K i₁; linarith
  have hbig : ∀ i, J ≤ i → i ≤ i₁ → ∀ l < K, (a : ℝ) / 4 ≤ x (i + l) := by
    intro i hJi hi l hl
    refine hk.big _ (by omega) ?_
    have h3 : (i : ℝ) ≤ i₁ := by exact_mod_cast hi
    have h4 : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    unfold VV at hV; push_cast; linarith
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hVp := VV_pos K (i + 1)
  have hV0 := VV_pos K i
  have hVle : VV K i ≤ VV K (i + 1) := by rw [VV_succ]; linarith
  have hφi := hφ i (by omega)
  have hφ0 := ph_pos (ε := ε) hK1 i
  have hg : 1 / VV K (i + 1) * mn K (i + 1) l ≤ gb c K i l := by
    unfold gb mn
    refine le_min ?_ ?_
    · calc _ ≤ 1 / VV K (i + 1) * 1 := mul_le_mul_of_nonneg_left (min_le_left _ _) (one_div_pos.2 hVp).le
        _ ≤ _ := by rw [mul_one]; exact one_div_le_one_div_of_le hV0 hVle
    · calc _ ≤ 1 / VV K (i + 1) * (√(2 * l + 1 : ℝ) * VV K (i + 1) / (K * √K)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (one_div_pos.2 hVp).le
        _ = 1 * √(2 * l + 1 : ℝ) / (K * √K) := by field_simp
        _ ≤ _ := by gcongr; linarith
  have hf := fB_low (i := i) (l := l) h0.le (by linarith) (by linarith : 0 ≤ c) hK1 hl.le
  have hx := hbig (i + 1) (by omega) (by omega) l hl
  have hy0 : 0 ≤ y (i - l + 1) := hk.y0 _
  have e : Bp x y (cu J w) i l - Bm x y (cu J w) (i + 1) l =
      (x (i + 1 + l) + y (i - l + 1)) * (w (i + 1) (l + 1) - w (i + 1) l) := by
    unfold Bp Bm
    rw [cu_ge (by omega), cu_ge (by omega), show i + l + 1 = i + 1 + l by ring,
      show (((i + 1 : ℕ) : ℤ) - l) = i - l + 1 by push_cast; ring]; ring
  have hsq : (a : ℝ) ^ 2 / 32 * (w (i + 1) (l + 1) - w (i + 1) l) ^ 2 ≤
      Bp x y (cu J w) i l ^ 2 + Bm x y (cu J w) (i + 1) l ^ 2 := by
    have h3 : (a : ℝ) ^ 2 / 16 ≤ (x (i + 1 + l) + y (i - l + 1)) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (w (i + 1) (l + 1) - w (i + 1) l))
    rw [← mul_pow, ← e] at h4
    nlinarith [sq_nonneg (Bp x y (cu J w) i l + Bm x y (cu J w) (i + 1) l)]
  have hkl : (0 : ℝ) ≤ K * (K - l) := mul_nonneg (by linarith) (by linarith)
  have hm0 : 0 ≤ mn K (i + 1) l := le_min zero_le_one (by positivity)
  have hf2 : ε * (K * (K - l) / VV K (i + 1) ^ 2 * mn K (i + 1) l) ≤ q ^ 2 * fB ε c K i l := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hf (sq_nonneg q))
    calc _ = 1 * (ε * (K * (K - l)) * (1 / VV K (i + 1) * mn K (i + 1) l) / VV K (i + 1)) := by
          field_simp
      _ ≤ (q ^ 2 * ph ε K i) * (2 * ε * (K * (K - l)) * gb c K i l / VV K (i + 1)) := by
          refine mul_le_mul hφi ?_ (by positivity) (by positivity)
          gcongr; linarith
      _ = _ := by ring
  have hB : sqB x y (cu J w) (wβ ε c K) i l =
    fB ε c K i l * (Bp x y (cu J w) i l ^ 2 + Bm x y (cu J w) (i + 1) l ^ 2) := rfl
  rw [hB]
  have hf0 : 0 ≤ q ^ 2 * fB ε c K i l :=
    le_trans (mul_nonneg h0.le (mul_nonneg (div_nonneg hkl (sq_nonneg _)) hm0)) hf2
  have hm := mul_le_mul hf2 hsq (by positivity) hf0
  linarith

set_option maxHeartbeats 400000 in
lemma incr_siteG (hΓ : 1 ≤ Γ) (hk : Lks Γ K a J N x y) (hV : 2 * VV K i₁ ≤ a)
    (hφ : ∀ i ≤ i₁, 1 ≤ q ^ 2 * ph ε K i) (hi : J ≤ i ∧ i < i₁) (hl : l < K) :
    (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤
      4096 / a ^ 2 * (q ^ 2 * sqA x y (cu J w) (wα ε J K) i l) + 800 * Γ ^ 6 / K ^ 2 * w i (l + 1) ^ 2 := by
  have hwin := hk.win
  have hKJ := hk.KJ
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ha : (0 : ℝ) < a := by have := VV_pos K i₁; linarith
  have hK4 : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
    calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
      _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hwin.low 2
      _ = _ := by ring
  have hbig : ∀ i, J ≤ i → i ≤ i₁ → ∀ l < K, (a : ℝ) / 4 ≤ x (i + l) := by
    intro i hJi hi l hl
    refine hk.big _ (by omega) ?_
    have h3 : (i : ℝ) ≤ i₁ := by exact_mod_cast hi
    have h4 : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    unfold VV at hV; push_cast; linarith
  have hir : (K : ℝ) ≤ i := by exact_mod_cast hKJ.trans hi.1
  have hi0 : (0 : ℝ) < i := by linarith
  have hi1r : (i : ℝ) + 1 ≤ i₁ := by exact_mod_cast hi.2
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hVi : 2 * VV K i ≤ a := by unfold VV at hV ⊢; linarith
  have hVp := VV_pos K i
  have hVK : (K : ℝ) ≤ VV K i := by unfold VV; linarith
  have hx := hbig (i + 1) (by omega) (by omega) l hl
  rw [show i + 1 + l = i + l + 1 by ring] at hx
  have hy0 : 0 ≤ y (i - l) := hk.y0 _
  have hxy := (hk.dxy i l hi.1 hl hVi).1
  have hAp : Ap x y (cu J w) i l = x (i + l + 1) * (w (i + 1) (l + 1) - w i (l + 1)) + (x (i + l + 1) - y (i - l)) * w i (l + 1) := by
    unfold Ap; rw [cu_ge (by omega), cu_ge hi.1]; ring
  have h6 : Ap x y (cu J w) i l ^ 2 ≤ 128 * (q ^ 2 * sqA x y (cu J w) (wα ε J K) i l) := by
    have hq0 := qq_pos hl
    have hqle := qq_le hl
    have hφi := hφ i (by omega)
    have hc1 : 1 ≤ 128 * (q ^ 2 * ((wα ε J K i l - wα ε J K i (l + 1)) / 2)) := by
      rw [wα_diff hl hi.1]; unfold eA
      have h7 : (1 : ℝ) / 128 ≤ K / 64 / SquareRootGrowth.qq K l := by
        rw [le_div_iff₀ hq0]; linarith
      have h8 := mul_le_mul hφi h7 (by norm_num) (by linarith)
      calc (1 : ℝ) = 128 * (1 * (1 / 128)) := by norm_num
        _ ≤ 128 * (q ^ 2 * ph ε K i * (K / 64 / SquareRootGrowth.qq K l)) := by gcongr
        _ = _ := by ring
    unfold sqA
    calc _ ≤ 1 * (Ap x y (cu J w) i l ^ 2 + Am x y (cu J w) i (l + 1) ^ 2) := by
          rw [one_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ 128 * (q ^ 2 * ((wα ε J K i l - wα ε J K i (l + 1)) / 2)) *
          (Ap x y (cu J w) i l ^ 2 + Am x y (cu J w) i (l + 1) ^ 2) := by gcongr
      _ = _ := by ring
  generalize x (i + l + 1) = X at *
  generalize y (i - l) = Y at *
  have hd : |X - Y| * a ≤ 10 * Γ ^ 2 * (K * VV K i) := by
    have h3 : |4 * X ^ 2 - 4 * Y ^ 2| ≤ 10 * Γ ^ 2 * (K * VV K i) := by
      have hΓ2 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
      have hKV : (K : ℝ) ^ 2 ≤ K * VV K i := by nlinarith
      have h4 : 3 * Γ * (a : ℝ) ≤ 3 * Γ ^ 2 * (K * VV K i) := by
        have : (a : ℝ) ≤ Γ * (K * VV K i) := hwin.up.trans (mul_le_mul_of_nonneg_left hKV (by linarith))
        calc _ ≤ 3 * Γ * (Γ * (K * VV K i)) := by gcongr
          _ = _ := by ring
      have h6 : (2 * ((K : ℝ) - 1 - l) + 4) * VV K i ≤ 4 * (K * VV K i) := by
        calc _ ≤ (4 * (K : ℝ)) * VV K i := by gcongr; linarith
          _ = _ := by ring
      have h7 : (K : ℝ) * VV K i ≤ Γ ^ 2 * (K * VV K i) := le_mul_of_one_le_left (by positivity) hΓ2
      have h8 := abs_le.1 hxy
      rw [abs_le]
      have h9 : 0 ≤ Γ ^ 2 * ((K : ℝ) * VV K i) := by positivity
      constructor <;> linarith [h8.1, h8.2]
    have e : 4 * X ^ 2 - 4 * Y ^ 2 = (X - Y) * (4 * (X + Y)) := by ring
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 4 * (X + Y) by linarith)] at h3
    refine le_trans ?_ h3
    gcongr; linarith
  have hsqd : (X - Y) ^ 2 ≤ 25 * Γ ^ 4 * K ^ 2 := by
    have h4 : |X - Y| ≤ 5 * Γ ^ 2 * K := by
      refine le_of_mul_le_mul_right (hd.trans ?_) ha
      calc 10 * Γ ^ 2 * (K * VV K i) = 5 * Γ ^ 2 * K * (2 * VV K i) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (5 * Γ ^ 2 * (K : ℝ)) ^ 2 := sq_le_of_abs' h4
      _ = _ := by ring
  have h5 : (a : ℝ) ^ 2 / 16 * (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤
      2 * Ap x y (cu J w) i l ^ 2 + 50 * Γ ^ 4 * K ^ 2 * w i (l + 1) ^ 2 := by
    have h6 : (a : ℝ) ^ 2 / 16 ≤ X ^ 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (w (i + 1) (l + 1) - w i (l + 1)))
    have h8 := mul_le_mul_of_nonneg_right hsqd (sq_nonneg (w i (l + 1)))
    rw [hAp]
    set d := w (i + 1) (l + 1) - w i (l + 1)
    nlinarith [sq_nonneg (X * d + 2 * ((X - Y) * w i (l + 1)))]
  have h7 : (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤
      16 / a ^ 2 * (256 * (q ^ 2 * sqA x y (cu J w) (wα ε J K) i l) + 50 * Γ ^ 4 * K ^ 2 * w i (l + 1) ^ 2) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith
  refine h7.trans ?_
  have h8 : 16 / (a : ℝ) ^ 2 * (50 * Γ ^ 4 * K ^ 2 * w i (l + 1) ^ 2) ≤ 800 * Γ ^ 6 / K ^ 2 * w i (l + 1) ^ 2 := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
    calc 16 * (50 * Γ ^ 4 * (K : ℝ) ^ 2) * K ^ 2 = 800 * Γ ^ 4 * K ^ 4 := by ring
      _ ≤ 800 * Γ ^ 4 * (Γ ^ 2 * a ^ 2) := by gcongr
      _ = _ := by ring
  rw [mul_add]
  have e : 16 / (a : ℝ) ^ 2 * (256 * (q ^ 2 * sqA x y (cu J w) (wα ε J K) i l)) =
    4096 / a ^ 2 * (q ^ 2 * sqA x y (cu J w) (wα ε J K) i l) := by ring
  rw [e]; linarith

end

set_option maxHeartbeats 400000 in
/-- **The energy on a range of rows.** -/
theorem shell_of_energyG {Γ ε ρ : ℝ} (hΓ : 1 ≤ Γ) (hρ : 1 ≤ ρ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 40) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ,
    ∀ (K a J : ℕ) (N : Finset (ℕ × ℕ)) (x : ℕ → ℝ) (y : ℤ → ℝ) (w : ℕ → ℕ → ℝ) (F : ℝ), K₀ ≤ K → Lks Γ K a J N x y →
      (J : ℝ) ≤ ρ * K → OnN N w → Low K a J x y w F → ∀ (i₁ : ℕ) (q : ℝ), 2 * VV K i₁ ≤ a →
      0 < q → 1 ≤ q ^ 2 * ph ε K i₁ → ShellG C q F K J i₁ w := by
  obtain ⟨c, C, hc, hC, K₀, h⟩ := energy_boundG hΓ hρ h0 h1
  refine ⟨C * Γ ^ 2 + 32 * C / ε + (4096 * C + 800 * Γ ^ 6 * (C * Γ ^ 2)), by positivity, K₀ + 1,
    fun K a J N x y w F hK hk hJρ hw hlow i₁ q hV hq hqφ => ?_⟩
  have hwin := hk.win
  have hKJ := hk.KJ
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ha : (0 : ℝ) < a := by have := VV_pos K i₁; linarith
  have hKa : K + i₁ < a := by
    have : ((K + i₁ : ℕ) : ℝ) < a := by push_cast; unfold VV at hV; linarith [(Nat.cast_nonneg i₁ : (0 : ℝ) ≤ i₁)]
    exact_mod_cast this
  have hE := h K a J N x y w F (by omega) hk hJρ hw hlow
  have hF0 : 0 ≤ F := (sq_nonneg _).trans (hlow.pt 0 (by omega))
  have hK4 : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
    calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
      _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hwin.low 2
      _ = _ := by ring
  have haK : (a : ℝ) ^ 2 ≤ Γ ^ 2 * K ^ 4 := by
    calc (a : ℝ) ^ 2 ≤ (Γ * K ^ 2) ^ 2 := pow_le_pow_left₀ ha.le hwin.up 2
      _ = _ := by ring
  -- the three sums of the energy
  have nA : ∀ i, ∀ l ∈ range K, 0 ≤ sqA x y (cu J w) (wα ε J K) i l := fun i l hl =>
    mul_nonneg (dαG_nonneg hK1 hk.KJ (mem_range.1 hl)) (by positivity)
  have nB : ∀ i, ∀ l ∈ range (K + 1), 0 ≤ sqB x y (cu J w) (wβ ε c K) i l := by
    intro i l hl
    refine mul_nonneg ?_ (by positivity)
    rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
    · exact (fB_pos h0 (by linarith) (by linarith) hK1 h).le
    · rw [wβ_top, wβ_top]; norm_num
  have nM : ∀ i, ∀ l ∈ range K, 0 ≤ ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 := fun i l _ => by
    have := ph_pos (ε := ε) hK1 (i + 1); positivity
  have sA : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, sqA x y (cu J w) (wα ε J K) i l :=
    sum_nonneg fun i _ => sum_nonneg (nA i)
  have sB : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l :=
    sum_nonneg fun i _ => sum_nonneg (nB i)
  have sM : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg (nM i)
  -- the common factor
  have hφ : ∀ i ≤ i₁, 1 ≤ q ^ 2 * ph ε K i := fun i hi =>
    hqφ.trans (mul_le_mul_of_nonneg_left (ph_anti' h0.le (by linarith) hK1 hi) (sq_nonneg q))
  -- rows as shifted rows
  have hshift : ∀ (g : ℕ → ℝ), ∑ i ∈ Ico J i₁, g i = ∑ i ∈ Ico (J - 1) (i₁ - 1), g (i + 1) := by
    intro g
    rw [sum_Ico_add' (fun i => g i) (J - 1) (i₁ - 1) 1]
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · subst h; rw [Ico_eq_empty (by omega), Ico_eq_empty (by omega)]
    · rw [show J - 1 + 1 = J by omega, show i₁ - 1 + 1 = i₁ by omega]
  have hsub : Ico (J - 1) (i₁ - 1) ⊆ range a := fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega
  have hsub' : Ico J i₁ ⊆ range a := fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega
  -- the mass
  have hmass : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * Γ ^ 2 * q ^ 2 * K ^ 2 * F := by
    have h2 : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 * K ^ 2 ≤ q ^ 2 * (C * (a ^ 2 * F)) := by
      calc _ ≤ ∑ i ∈ Ico (J - 1) (i₁ - 1), ∑ l ∈ range K,
            q ^ 2 * (ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2) := by
            rw [hshift fun i => ∑ l ∈ range K, w i (l + 1) ^ 2 * K ^ 2]
            refine sum_le_sum fun i hi => sum_le_sum fun l _ => ?_
            rw [mem_Ico] at hi
            rw [cu_ge (by omega)]
            have := mul_le_mul_of_nonneg_right (hφ (i + 1) (by omega))
              (show 0 ≤ (K : ℝ) ^ 2 * w (i + 1) (l + 1) ^ 2 by positivity)
            linarith
        _ ≤ q ^ 2 * ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu J w (i + 1) (l + 1) ^ 2 := by
            rw [mul_sum]
            refine le_trans (le_of_eq (sum_congr rfl fun i _ => (mul_sum _ _ _).symm)) ?_
            exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (sq_nonneg q) (sum_nonneg (nM i))
        _ ≤ _ := by gcongr; linarith
    simp_rw [← sum_mul] at h2
    have h3 : (∑ i ∈ Ico J i₁, ∑ l ∈ range K, w i (l + 1) ^ 2) * (K : ℝ) ^ 2 ≤ C * Γ ^ 2 * q ^ 2 * K ^ 2 * F * K ^ 2 := by
      refine h2.trans ?_
      calc q ^ 2 * (C * ((a : ℝ) ^ 2 * F)) ≤ q ^ 2 * (C * (Γ ^ 2 * K ^ 4 * F)) := by gcongr
        _ = _ := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hq2F : 0 ≤ q ^ 2 * F := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine hmass.trans ?_
    have : 0 ≤ (32 * C / ε + (4096 * C + 800 * Γ ^ 6 * (C * Γ ^ 2))) * (q ^ 2 * F * K ^ 2) := by positivity
    linarith
  · -- the edges
    have h2 : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 *
        (ε / 32 * a ^ 2) ≤ q ^ 2 * (C * (a ^ 2 * F)) := by
      calc _ ≤ ∑ i ∈ Ico (J - 1) (i₁ - 1), ∑ l ∈ range K, q ^ 2 * sqB x y (cu J w) (wβ ε c K) i l := by
            rw [hshift fun i => ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 *
              (ε / 32 * a ^ 2)]
            refine sum_le_sum fun i hi => sum_le_sum fun l hl => ?_
            rw [mem_Ico] at hi; rw [mem_range] at hl
            exact edge_siteG h0 h1 hc hk hV hφ hi hl
        _ ≤ q ^ 2 * ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB x y (cu J w) (wβ ε c K) i l := by
            simp_rw [← mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg q)
            refine (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => sum_nonneg fun l hl =>
              nB i l (range_subset_range.2 (Nat.le_succ K) hl)).trans ?_
            exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ K))
              fun l hl _ => nB i l hl
        _ ≤ _ := by gcongr; linarith
    simp_rw [← sum_mul] at h2
    rw [← le_div_iff₀ (by positivity)] at h2
    refine h2.trans ?_
    have e : q ^ 2 * (C * ((a : ℝ) ^ 2 * F)) / (ε / 32 * a ^ 2) = 32 * C / ε * (q ^ 2 * F) := by field_simp
    rw [e, mul_assoc (_ + _ : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ hq2F
    have : 0 ≤ C * Γ ^ 2 := by positivity
    have : 0 ≤ 4096 * C + 800 * Γ ^ 6 * (C * Γ ^ 2) := by positivity
    linarith
  · -- the increments
    refine (sum_le_sum fun i hi => sum_le_sum fun l hl =>
      incr_siteG hΓ hk hV hφ (mem_Ico.1 hi) (mem_range.1 hl)).trans ?_
    simp_rw [sum_add_distrib, ← mul_sum]
    have hA : ∑ i ∈ Ico J i₁, ∑ l ∈ range K, sqA x y (cu J w) (wα ε J K) i l ≤ C * (a ^ 2 * F) :=
      (sum_le_sum_of_subset_of_nonneg hsub' fun i _ _ => sum_nonneg (nA i)).trans (by linarith)
    have t1 : 4096 / (a : ℝ) ^ 2 * (q ^ 2 * ∑ i ∈ Ico J i₁, ∑ l ∈ range K,
        sqA x y (cu J w) (wα ε J K) i l) ≤ 4096 * C * (q ^ 2 * F) := by
      calc _ ≤ 4096 / (a : ℝ) ^ 2 * (q ^ 2 * (C * (a ^ 2 * F))) := by gcongr
        _ = _ := by field_simp
    have t2 : 800 * Γ ^ 6 / (K : ℝ) ^ 2 * ∑ i ∈ Ico J i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 ≤
        800 * Γ ^ 6 * (C * Γ ^ 2) * (q ^ 2 * F) := by
      calc _ ≤ 800 * Γ ^ 6 / (K : ℝ) ^ 2 * (C * Γ ^ 2 * q ^ 2 * K ^ 2 * F) := by gcongr
        _ = _ := by field_simp
    have t3 : 0 ≤ (C * Γ ^ 2 + 32 * C / ε) * (q ^ 2 * F) := by positivity
    linarith

end

end SquareRootGrowth.Diam
