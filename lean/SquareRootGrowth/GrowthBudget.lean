/-
"Square-root growth on the half-step family", Section 5, Lemma 5.1: the energy above the row `K`, with the weight
`(K/U)^ε`. The loss in the incoming strip is absorbed by Hardy's inequality.
-/
import SquareRootGrowth.GrowthPairing

namespace SquareRootGrowth

open Finset UniformGap

lemma antitone_range (S : ℕ → Prop) (hS : ∀ l, S (l + 1) → S l) (K : ℕ) : ∃ N ≤ K, ∀ l < K, (S l ↔ l < N) := by
  classical
  induction K with
  | zero => exact ⟨0, le_rfl, fun l h => absurd h (Nat.not_lt_zero l)⟩
  | succ K ih =>
    obtain ⟨N, hN, h⟩ := ih
    by_cases hK : S K
    · have hall : ∀ l ≤ K, S l := fun l hl => by
        induction hl using Nat.decreasingInduction with
        | self => exact hK
        | of_succ l _ ih => exact hS l ih
      exact ⟨K + 1, le_rfl, fun l hl => ⟨fun _ => hl, fun _ => hall l (by omega)⟩⟩
    · refine ⟨N, by omega, fun l hl => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h1 | rfl
      · exact h l h1
      · exact ⟨fun h2 => absurd h2 hK, fun h2 => by omega⟩

section
variable {ε c Γ : ℝ} {K a : ℕ}

/-- The strip in which `β` is reduced. -/
def Strip (c : ℝ) (K i l : ℕ) : Prop := c * √(2 * l + 1 : ℝ) / (K * √K) < 1 / VV K i

lemma strip_anti (hc : 0 ≤ c) (i l : ℕ) (h : Strip c K i (l + 1)) : Strip c K i l := by
  refine lt_of_le_of_lt ?_ h
  gcongr; push_cast; linarith

lemma strip_facts (hc : 4 ≤ c) (hK : 1 ≤ K) {i l : ℕ} (h : Strip c K i l) :
    c ^ 2 * (l + 1) * VV K i ^ 2 ≤ K ^ 2 * K ∧ 4 * ((l : ℝ) + 1) ≤ 3 * K := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  have hVp := VV_pos K i
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  unfold Strip at h
  rw [div_lt_div_iff₀ (by positivity) hVp, one_mul] at h
  have h2 := pow_le_pow_left₀ (by positivity) h.le 2
  rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hKr.le] at h2
  have h3 : c ^ 2 * (l + 1) * VV K i ^ 2 ≤ K ^ 2 * K := by
    refine le_trans ?_ h2; gcongr; linarith
  refine ⟨h3, ?_⟩
  have h4 : 16 * ((l : ℝ) + 1) * (K : ℝ) ^ 2 ≤ K * K ^ 2 := by
    calc 16 * ((l : ℝ) + 1) * (K : ℝ) ^ 2 ≤ c ^ 2 * (l + 1) * VV K i ^ 2 := by gcongr; nlinarith
      _ ≤ _ := by linarith
  have := le_of_mul_le_mul_right h4 (by positivity)
  linarith

/-- The loss in the diagonal. -/
noncomputable def lossT (ε : ℝ) (K i l : ℕ) : ℝ := ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1)

lemma lossT_nonneg (hK : 1 ≤ K) (i l : ℕ) : 0 ≤ lossT ε K i l := by
  have := ph_pos (ε := ε) hK i; have := VV_pos K i
  unfold lossT; positivity

open Classical in
/-- **Lemma 5.1** at one source. -/
lemma diag_low (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 40 ≤ K) (hw : Win Γ K a) (hc : 4 ≤ c) {i l : ℕ} (hi : K ≤ i + 1)
    (h : (i + 1, l + 1) ∈ nodes K a) :
    ph ε K (i + 1) * K ^ 2 - (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) -
        (if i + 1 = K then 24 * Γ ^ 2 * K ^ 2 * VV K i else 0) ≤
      4 * diagW (lX a) (lY K a) (wα ε K K) (wβ ε c K) i l := by
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hVp := VV_pos K i
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hfull : ∀ n ≤ i, ph ε K (i + 1) * K ^ 2 - (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) ≤
      4 * diagW (lX a) (lY K a) (wα ε n K) (wβ ε c K) i l := by
    intro n hn
    split_ifs with hs
    · have h2 := diag_strip h0 h1 hK hw hc hi hn h hs
      have h3 : ph ε K (i + 1) * K ^ 2 ≤ Γ ^ 2 * c * lossT ε K i l := by
        have hl := (mem_nodes.1 h).2.2.1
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
        have h6 : 1 ≤ Γ ^ 2 * c := by nlinarith [one_le_pow₀ (n := 2) hw.one]
        exact h4.trans (le_mul_of_one_le_left (lossT_nonneg (by omega) i l) h6)
      have e : 50 * Γ ^ 2 * c * ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1) = 50 * Γ ^ 2 * c * lossT ε K i l := by
        unfold lossT; ring
      rw [e] at h2; linarith
    · rw [sub_zero]; exact diag_bulk h0 h1 hK hn h (not_lt.1 hs)
  by_cases hiK : i + 1 = K
  · rw [ite_eq_left hiK]
    have h2 := diag_cut (c := c) h0 hw hi h
    rw [hiK] at h2
    linarith [hfull 0 (Nat.zero_le i)]
  · rw [ite_eq_right hiK, sub_zero]
    exact hfull K (by omega)

/-- The squares of `B` control the angular differences in the strip. -/
lemma sqB_strip (h0 : 0 < ε) (h1 : ε ≤ 1) (hK : 40 ≤ K) (hw : Win Γ K a) (hc : 4 ≤ c) (hKΓ : 2 * Γ ≤ √K)
    (v : ℕ → ℕ → ℝ) {i l : ℕ} (hi : K ≤ i + 1) (hl : l < K) (hs : Strip c K i l) :
    ε * c / 64 * (ph ε K i * (K ^ 2 * a ^ 2 / (K * √K * VV K i))) * (√((l : ℝ) + 1) * (v (i + 1) (l + 1) - v (i + 1) l) ^ 2) ≤
      sqB (lX a) (lY K a) v (wβ ε c K) i l := by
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
  have hx : (a : ℝ) ^ 2 / 8 ≤ lX a (i + l + 1) ^ 2 := by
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
    have hna : i + l + 1 ≤ a := by
      have : ((i + l + 1 : ℕ) : ℝ) ≤ a := by linarith [(Nat.cast_nonneg (i + l + 1) : (0 : ℝ) ≤ ((i + l + 1 : ℕ) : ℝ))]
      exact_mod_cast this
    have h4 := four_lx_sq (a := a) (n := i + l + 1) (by omega) hna
    have h5 := cx_nonneg (a := a) (n := i + l + 1) (by omega) hna
    have h6 : (2 * ((i + l + 1 : ℕ) : ℝ)) ^ 2 ≤ (a : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
    change _ ≤ lx a (i + l + 1) ^ 2
    nlinarith [sq_nonneg (a : ℝ)]
  have hsq : (a : ℝ) ^ 2 / 16 * (v (i + 1) (l + 1) - v (i + 1) l) ^ 2 ≤
      Bp (lX a) (lY K a) v i l ^ 2 + Bm (lX a) (lY K a) v (i + 1) l ^ 2 := by
    have e : Bp (lX a) (lY K a) v i l - Bm (lX a) (lY K a) v (i + 1) l =
        (lX a (i + l + 1) + lY K a (i - l + 1)) * (v (i + 1) (l + 1) - v (i + 1) l) := by
      unfold Bp Bm
      rw [show i + 1 + l = i + l + 1 by ring, show (((i + 1 : ℕ) : ℤ) - l) = i - l + 1 by push_cast; ring]; ring
    have hx0 : 0 ≤ lX a (i + l + 1) := lx_nonneg _ _
    have hy0 : 0 ≤ lY K a (i - l + 1) := ly_nonneg _ _
    have h3 : (a : ℝ) ^ 2 / 8 ≤ (lX a (i + l + 1) + lY K a (i - l + 1)) ^ 2 := hx.trans (by nlinarith)
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (v (i + 1) (l + 1) - v (i + 1) l))
    rw [← mul_pow, ← e] at h4
    nlinarith [sq_nonneg (Bp (lX a) (lY K a) v i l + Bm (lX a) (lY K a) v (i + 1) l)]
  have hB : sqB (lX a) (lY K a) v (wβ ε c K) i l =
      fB ε c K i l * (Bp (lX a) (lY K a) v i l ^ 2 + Bm (lX a) (lY K a) v (i + 1) l ^ 2) := rfl
  rw [hB]
  refine le_trans (le_of_eq ?_) (mul_le_mul hf hsq (by positivity) (le_trans (by positivity) hf))
  ring

open Classical in
/-- The loss of one row is absorbed. -/
lemma row_absorb (h0 : 0 < ε) (h1 : ε ≤ 1) (hK : 40 ≤ K) (hw : Win Γ K a) (hc : 4 ≤ c) (hKΓ : 2 * Γ ≤ √K)
    (hcε : 208896 * Γ ^ 4 ≤ ε * c ^ 2) (v : ℕ → ℕ → ℝ) (hv : ∀ i, v i 0 = 0) {i : ℕ} (hi : K ≤ i + 1) :
    ∑ l ∈ range K, (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) * v (i + 1) (l + 1) ^ 2 ≤
      ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) v (wβ ε c K) i l := by
  obtain ⟨N, hNK, hN⟩ := antitone_range (Strip c K i) (strip_anti (by linarith) i) K
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hsK2 : √(K : ℝ) * √K = K := Real.mul_self_sqrt (by linarith)
  have hVp := VV_pos K i
  have hp := ph_pos (ε := ε) (show 1 ≤ K by omega) i
  have hΓ := hw.one
  have hB0 : ∀ l ∈ range (K + 1), 0 ≤ sqB (lX a) (lY K a) v (wβ ε c K) i l := by
    intro l hl
    have hf : 0 ≤ fB ε c K i l := by
      rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
      · exact (fB_pos h0 h1 (by linarith) (by omega) h).le
      · unfold fB; rw [wβ_top, wβ_top]; norm_num
    exact mul_nonneg hf (by positivity)
  have e1 : ∑ l ∈ range K, (if Strip c K i l then 51 * Γ ^ 2 * c * lossT ε K i l else 0) * v (i + 1) (l + 1) ^ 2 =
      ∑ l ∈ range N, 51 * Γ ^ 2 * c * lossT ε K i l * v (i + 1) (l + 1) ^ 2 := by
    rw [← sum_subset (range_subset_range.2 hNK)]
    · exact sum_congr rfl fun l hl => by
        rw [mem_range] at hl; rw [ite_eq_left ((hN l (by omega)).2 hl)]
    · intro l hl hl'
      rw [mem_range] at hl hl'; rw [ite_eq_right (fun h => hl' ((hN l hl).1 h))]; ring
  rw [e1]
  set H : ℝ := ph ε K i * (K * √K * (K ^ 2 * K) / VV K i) with hH
  have hH0 : 0 ≤ H := by positivity
  have h2 : ∑ l ∈ range N, 51 * Γ ^ 2 * c * lossT ε K i l * v (i + 1) (l + 1) ^ 2 ≤
      51 * Γ ^ 2 / c * H * ∑ l ∈ range N, v (i + 1) (l + 1) ^ 2 / (((l : ℝ) + 1) * √((l : ℝ) + 1)) := by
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
  have h4 := hardy (fun l => v (i + 1) l) (hv (i + 1)) N
  have hc0 : 0 < c := by linarith
  refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans ?_
  have h5 : 51 * Γ ^ 2 / c * H * 64 ≤ ε * c / 64 * (ph ε K i * (K ^ 2 * a ^ 2 / (K * √K * VV K i))) := by
    have ha : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
      calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
        _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hw.low 2
        _ = _ := by ring
    have e3 : 51 * Γ ^ 2 / c * H * 64 = ph ε K i * K ^ 2 / (K * √K * VV K i * c * 64) *
        (208896 * Γ ^ 2 * K ^ 4) := by
      rw [hH]; field_simp; rw [show (√(K : ℝ)) ^ 2 = K by rw [sq, hsK2]]; ring
    have e4 : ε * c / 64 * (ph ε K i * (K ^ 2 * a ^ 2 / (K * √K * VV K i))) =
        ph ε K i * K ^ 2 / (K * √K * VV K i * c * 64) * (ε * c ^ 2 * a ^ 2) := by field_simp
    rw [e3, e4]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc 208896 * Γ ^ 2 * (K : ℝ) ^ 4 ≤ 208896 * Γ ^ 2 * (Γ ^ 2 * a ^ 2) := by gcongr
      _ = 208896 * Γ ^ 4 * a ^ 2 := by ring
      _ ≤ _ := by gcongr
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right h5 (sum_nonneg fun _ _ => by positivity)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun l hl => ?_).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
    fun l hl _ => hB0 l hl)
  rw [mem_range] at hl
  exact sqB_strip h0 h1 hK hw hc hKΓ v hi (by omega) ((hN l (by omega)).2 hl)

end

end SquareRootGrowth
