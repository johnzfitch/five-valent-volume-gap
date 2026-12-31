/-
"Square-root growth for four outer spins of bounded diameter", Section 6: the loss of the diagonal in the incoming
strip is absorbed by Hardy's inequality, for general links.
-/
import SquareRootGrowth.DiamTailPair

namespace SquareRootGrowth.Diam

open Finset UniformGap

section
variable {x : ℕ → ℝ} {y : ℤ → ℝ} {ε c Γ : ℝ} {K a J : ℕ} {N : Finset (ℕ × ℕ)}

open Classical in
/-- **Lemma 5.1** at one source. -/
lemma diag_lowG (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 40 ≤ K) (hΓ : 1 ≤ Γ) (hc : 4 ≤ c) {i l : ℕ} (hi : J ≤ i + 1)
    (hl : l + 1 ≤ K) (h : DiagOk K x y i l) :
    1 / 2 * (ph ε K (i + 1) * K ^ 2) - (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) -
        (if i + 1 = J then 6 * K ^ 2 * VV K i else 0) ≤
      4 * diagW x y (wα ε J K) (wβ ε c K) i l := by
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hVp := VV_pos K i
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hfull : ∀ n ≤ i, 1 / 2 * (ph ε K (i + 1) * K ^ 2) - (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) ≤
      4 * diagW x y (wα ε n K) (wβ ε c K) i l := by
    intro n hn
    split_ifs with hs
    · have h2 := diag_stripG h0 h1 hK hΓ hc hn hl h (strip_facts hc (by omega) hs).2
      have h3 : ph ε K (i + 1) * K ^ 2 ≤ Γ ^ 2 * c * lossT ε K i l := by
        have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
        have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
        have h4 : ph ε K (i + 1) * K ^ 2 ≤ lossT ε K i l := by
          unfold lossT
          rw [le_div_iff₀ hsl]
          have h5 := ph_anti h0 (by linarith) (show 1 ≤ K by omega) i
          have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
          calc _ ≤ ph ε K i * K ^ 2 * √K := by gcongr
            _ = ph ε K i * (K * √K) * K := by ring
            _ ≤ _ := by gcongr
        have h6 : 1 ≤ Γ ^ 2 * c := by nlinarith [one_le_pow₀ (n := 2) hΓ]
        exact h4.trans (le_mul_of_one_le_left (lossT_nonneg (by omega) i l) h6)
      have h7 : 0 ≤ ph ε K (i + 1) * (K : ℝ) ^ 2 := mul_nonneg (ph_pos (by omega) _).le (sq_nonneg _)
      change -(50 * Γ ^ 2 * c * lossT ε K i l) ≤ _ at h2
      linarith
    · rw [sub_zero]; exact diag_bulkG h0 h1 hK hn hl h (not_lt.1 hs)
  by_cases hiK : i + 1 = J
  · rw [ite_eq_left hiK]
    have h2 := diag_cutG (c := c) h0 (by omega) h
    rw [hiK] at h2
    linarith [hfull 0 (Nat.zero_le i)]
  · rw [ite_eq_right hiK, sub_zero]
    exact hfull J (by omega)

/-- The squares of `B` control the angular differences in the strip. -/
lemma sqB_stripG (h0 : 0 < ε) (h1 : ε ≤ 1) (hK : 40 ≤ K) (hw : Win Γ K a) (hk : Lks Γ K a J N x y) (hc : 4 ≤ c) (hKΓ : 2 * Γ ≤ √K)
    (v : ℕ → ℕ → ℝ) {i l : ℕ} (hi : J ≤ i + 1) (hl : l < K) (hs : Strip c K i l) :
    ε * c / 128 * (ph ε K i * (K ^ 2 * a ^ 2 / (K * √K * VV K i))) * (√((l : ℝ) + 1) * (v (i + 1) (l + 1) - v (i + 1) l) ^ 2) ≤
      sqB x y v (wβ ε c K) i l := by
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsK2 : √(K : ℝ) * √K = K := Real.mul_self_sqrt (by linarith)
  have hVp := VV_pos K i
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  obtain ⟨f1, f2⟩ := strip_facts hc (by omega) hs
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith
  -- the weight
  have hg : c * √((l : ℝ) + 1) / (K * √K) ≤ gb c K i l := by
    unfold gb
    rw [min_eq_right hs.le]
    gcongr; linarith
  have hf : ε * c / 4 * (ph ε K i * (K ^ 2 * √((l : ℝ) + 1) / (K * √K * VV K i))) ≤ fB ε c K i l := by
    refine le_trans ?_ (fB_low h0.le h1 (by linarith) (by omega) hl.le)
    have hV2 : VV K (i + 1) ≤ 2 * VV K i := by rw [VV_succ]; linarith
    calc _ = 2 * ε * ph ε K i * (K * (K / 4)) * (c * √((l : ℝ) + 1) / (K * √K)) / (2 * VV K i) := by field_simp
      _ ≤ _ := by
        have : (K : ℝ) / 4 ≤ K - l := by linarith
        have := VV_pos K (i + 1)
        have hg0 := gb_nonneg (c := c) (by linarith) K i l
        have hkl : (0 : ℝ) ≤ K - l := by linarith
        refine div_le_div₀ (by positivity) ?_ (by positivity) hV2
        gcongr
  -- the link
  have hx : (a : ℝ) ^ 2 / 16 ≤ x (i + l + 1) ^ 2 := by
    have hVK : VV K i ≤ K * √K := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [mul_pow, Real.sq_sqrt (by linarith)]
      have : (1 : ℝ) * 1 ≤ c ^ 2 * (l + 1) := mul_le_mul (by nlinarith) (by linarith) (by norm_num) (sq_nonneg _)
      nlinarith [mul_le_mul_of_nonneg_right this (sq_nonneg (VV K i))]
    have hΓ := hw.one
    have ha : 2 * ((K : ℝ) * √K) ≤ a := by
      have h3 : Γ * (2 * ((K : ℝ) * √K)) ≤ Γ * a := by
        refine le_trans ?_ hw.low
        calc Γ * (2 * ((K : ℝ) * √K)) = 2 * Γ * (K * √K) := by ring
          _ ≤ √K * (K * √K) := by gcongr
          _ = K * (√K * √K) := by ring
          _ = _ := by rw [hsK2]; ring
      exact le_of_mul_le_mul_left h3 (by linarith)
    have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
    have hn : 2 * ((i + l + 1 : ℕ) : ℝ) ≤ a := by push_cast; unfold VV at hVK; linarith
    have h4 := hk.big (i + l + 1) (by omega) hn
    have h5 := pow_le_pow_left₀ (by positivity) h4 2
    linarith
  have hsq : (a : ℝ) ^ 2 / 32 * (v (i + 1) (l + 1) - v (i + 1) l) ^ 2 ≤
      Bp x y v i l ^ 2 + Bm x y v (i + 1) l ^ 2 := by
    have e : Bp x y v i l - Bm x y v (i + 1) l =
        (x (i + l + 1) + y (i - l + 1)) * (v (i + 1) (l + 1) - v (i + 1) l) := by
      unfold Bp Bm
      rw [show i + 1 + l = i + l + 1 by ring, show (((i + 1 : ℕ) : ℤ) - l) = i - l + 1 by push_cast; ring]; ring
    have hx0 : 0 ≤ x (i + l + 1) := hk.x0 _
    have hy0 : 0 ≤ y (i - l + 1) := hk.y0 _
    have h3 : (a : ℝ) ^ 2 / 16 ≤ (x (i + l + 1) + y (i - l + 1)) ^ 2 := hx.trans (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v (i + 1) (l + 1) - v (i + 1) l))
    rw [← mul_pow, ← e] at h4
    nlinarith [sq_nonneg (Bp x y v i l + Bm x y v (i + 1) l)]
  have hB : sqB x y v (wβ ε c K) i l =
      fB ε c K i l * (Bp x y v i l ^ 2 + Bm x y v (i + 1) l ^ 2) := rfl
  rw [hB]
  refine le_trans (le_of_eq ?_) (mul_le_mul hf hsq (by positivity) (le_trans (by positivity) hf))
  ring

open Classical in
/-- The loss of one row is absorbed. -/
lemma row_absorbG (h0 : 0 < ε) (h1 : ε ≤ 1) (hK : 40 ≤ K) (hw : Win Γ K a) (hk : Lks Γ K a J N x y) (hc : 4 ≤ c) (hKΓ : 2 * Γ ≤ √K)
    (hcε : 417792 * Γ ^ 4 ≤ ε * c ^ 2) (v : ℕ → ℕ → ℝ) (hv : ∀ i, v i 0 = 0) {i : ℕ} (hi : J ≤ i + 1) :
    ∑ l ∈ range K, (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) * v (i + 1) (l + 1) ^ 2 ≤
      ∑ l ∈ range (K + 1), sqB x y v (wβ ε c K) i l := by
  obtain ⟨M, hNK, hN⟩ := antitone_range (Strip c K i) (strip_anti (by linarith) i) K
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsK2 : √(K : ℝ) * √K = K := Real.mul_self_sqrt (by linarith)
  have hVp := VV_pos K i
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hΓ := hw.one
  have hB0 : ∀ l ∈ range (K + 1), 0 ≤ sqB x y v (wβ ε c K) i l := by
    intro l hl
    have hf : 0 ≤ fB ε c K i l := by
      rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
      · exact (fB_pos h0 h1 (by linarith) (by omega) h).le
      · unfold fB; rw [wβ_top, wβ_top]; norm_num
    exact mul_nonneg hf (by positivity)
  have e1 : ∑ l ∈ range K, (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) * v (i + 1) (l + 1) ^ 2 =
      ∑ l ∈ range M, 51 * Γ ^ 2 * c * lossT ε K i l * v (i + 1) (l + 1) ^ 2 := by
    rw [← sum_subset (range_subset_range.2 hNK)]
    · exact sum_congr rfl fun l hl => by
        rw [mem_range] at hl; rw [ite_eq_left ((hN l (by omega)).2 hl)]
    · intro l hl hl'
      rw [mem_range] at hl hl'; rw [ite_eq_right (fun h => hl' ((hN l hl).1 h))]; ring
  rw [e1]
  set H : ℝ := ph ε K i * (K * √K * (K ^ 2 * K) / VV K i) with hH
  have hH0 : 0 ≤ H := by positivity
  have h2 : ∑ l ∈ range M, 51 * Γ ^ 2 * c * lossT ε K i l * v (i + 1) (l + 1) ^ 2 ≤
      51 * Γ ^ 2 / c * H * ∑ l ∈ range M, v (i + 1) (l + 1) ^ 2 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) := by
    rw [mul_sum]
    refine sum_le_sum fun l hl => ?_
    rw [mem_range] at hl
    obtain ⟨f1, -⟩ := strip_facts hc (by omega) ((hN l (by omega)).2 hl)
    have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h3 : c * lossT ε K i l ≤ 1 / c * H * (1 / (((l : ℝ) + 1) * √((l : ℝ) + 1))) := by
      have hc0 : 0 < c := by linarith
      have e2 : c * lossT ε K i l = ph ε K i * (K * √K) / (c * VV K i * ((l + 1) * √((l : ℝ) + 1))) *
          (c ^ 2 * (l + 1) * VV K i ^ 2) := by unfold lossT; field_simp
      rw [e2, hH]
      calc _ ≤ ph ε K i * (K * √K) / (c * VV K i * ((l + 1) * √((l : ℝ) + 1))) * (K ^ 2 * K) := by gcongr
        _ = _ := by field_simp
    calc _ = 51 * Γ ^ 2 * v (i + 1) (l + 1) ^ 2 * (c * lossT ε K i l) := by ring
      _ ≤ 51 * Γ ^ 2 * v (i + 1) (l + 1) ^ 2 * (1 / c * H * (1 / (((l : ℝ) + 1) * √((l : ℝ) + 1)))) := by gcongr
      _ = _ := by ring
  refine h2.trans ?_
  have h4 := hardy (fun l => v (i + 1) l) (hv (i + 1)) M
  have hc0 : 0 < c := by linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 : 51 * Γ ^ 2 / c * H * 64 ≤ ε * c / 128 * (ph ε K i * (K ^ 2 * a ^ 2 / (K * √K * VV K i))) := by
    have ha : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
      calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
        _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hw.low 2
        _ = _ := by ring
    have e3 : 51 * Γ ^ 2 / c * H * 64 = ph ε K i * K ^ 2 / (K * √K * VV K i * c * 128) *
        (417792 * Γ ^ 2 * K ^ 4) := by
      rw [hH]; field_simp; rw [show (√(K : ℝ)) ^ 2 = K by rw [sq, hsK2]]; ring
    have e4 : ε * c / 128 * (ph ε K i * (K ^ 2 * a ^ 2 / (K * √K * VV K i))) =
        ph ε K i * K ^ 2 / (K * √K * VV K i * c * 128) * (ε * c ^ 2 * a ^ 2) := by field_simp
    rw [e3, e4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc 417792 * Γ ^ 2 * (K : ℝ) ^ 4 ≤ 417792 * Γ ^ 2 * (Γ ^ 2 * a ^ 2) := by gcongr
      _ = 417792 * Γ ^ 4 * a ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h5 (sum_nonneg fun _ _ => by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun l hl _ => hB0 l hl)
  rw [mem_range] at hl
  exact sqB_stripG h0 h1 hK hw hk hc hKΓ v hi (by omega) ((hN l (by omega)).2 hl)

end

end SquareRootGrowth.Diam
