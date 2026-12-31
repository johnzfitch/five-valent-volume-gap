/-
"Square-root growth on the half-step family", Section 6: what the energy gives on a range of rows, in the form used
near the two walls. The factor `q²` is the loss from the weight `(K/U)^ε`.
-/
import SquareRootGrowth.GrowthLower

namespace SquareRootGrowth

open Finset UniformGap

/-- The factor lost in the edge weight at the incoming side. -/
noncomputable def mn (K i l : ℕ) : ℝ := min 1 (√(2 * l + 1 : ℝ) * VV K i / (K * √K))

/-- The three sums on the rows `K ≤ i < i₁`; `F` is the normalised force. -/
structure Shell (C q F : ℝ) (K i₁ : ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  mass : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * q ^ 2 * K ^ 2 * F
  edge : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 ≤ C * q ^ 2 * F
  incr : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤ C * q ^ 2 * F

section
variable {Γ : ℝ} {K a : ℕ}

lemma lx_big {n : ℕ} (h1 : 1 ≤ n) (h : 2 * (n : ℝ) ≤ a) : (a : ℝ) / 4 ≤ lx a n := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have hna : n ≤ a := by exact_mod_cast (show (n : ℝ) ≤ a by linarith)
  have h4 := four_lx_sq h1 hna
  have h5 := cx_nonneg h1 hna
  refine abs_le_of_sq_le_sq' ?_ (lx_nonneg _ _) |>.2
  nlinarith

/-- The difference of the two links along the radial direction. -/
lemma xy_sq (hw : Win Γ K a) {i l : ℕ} (hi : K ≤ i) (hl : l < K) (h : 2 * VV K i ≤ a) :
    |4 * lX a (i + l + 1) ^ 2 - 4 * lY K a (i - l) ^ 2 + K * VV K i| ≤
      (2 * ((K : ℝ) - l) + 2) * VV K i + 2 * a + a ^ 2 / (i : ℝ) ^ 2 := by
  have hir : (K : ℝ) ≤ i := by exact_mod_cast hi
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hw.K1
  have hVdef : VV K i = K + 2 * i + 1 / 2 := rfl
  have hVp := VV_pos K i
  have hna : i + l + 1 ≤ a := by
    have : ((i + l + 1 : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  have hKa : K + i ≤ a := by
    have : ((K + i : ℕ) : ℝ) ≤ a := by push_cast; linarith
    exact_mod_cast this
  have hi0 : (0 : ℝ) < i := by linarith
  have e1 := four_lx_sq (a := a) (n := i + l + 1) (by omega) hna
  have e2 := four_lY_sq (K := K) (a := a) (m := i - l) (by omega) (by omega)
  have hc0 := cx_nonneg (a := a) (n := i + l + 1) (by omega) hna
  have hc1 : cx a (i + l + 1) ≤ (a : ℝ) ^ 2 / (i : ℝ) ^ 2 := by
    unfold cx; push_cast
    refine div_le_div₀ (sq_nonneg _) (by nlinarith [sq_nonneg ((i : ℝ) + l + 1)]) (by positivity) ?_
    nlinarith
  have e1' : 4 * lX a (i + l + 1) ^ 2 = (a : ℝ) ^ 2 - (i + l + 1) ^ 2 + cx a (i + l + 1) := by
    unfold lX; rw [e1]; push_cast; ring
  push_cast at e2
  rw [e1', e2]
  have ha1 : (1 : ℝ) ≤ a := by linarith
  have e : (a : ℝ) ^ 2 - (i + l + 1) ^ 2 + cx a (i + l + 1) - (((a : ℝ) - 1 / 2) ^ 2 - (K - 1 / 2 + (i - l)) ^ 2) +
      K * VV K i = (a - 1 / 4) + cx a (i + l + 1) + (2 * (K - l) - 3 / 2) * VV K i := by rw [hVdef]; ring
  rw [e, abs_of_nonneg (by have : 0 ≤ (2 * ((K : ℝ) - l) - 3 / 2) * VV K i := mul_nonneg (by linarith) hVp.le
                           linarith)]
  nlinarith

lemma ph_anti' {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hK1 : 1 ≤ K) {i j : ℕ} (hij : i ≤ j) : ph ε K j ≤ ph ε K i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (ph_anti h0 h1 hK1 j).trans ih

section
variable {ε c q : ℝ} {w : ℕ → ℕ → ℝ} {i₁ i l : ℕ}

lemma edge_site (h0 : 0 < ε) (h1 : ε ≤ 1 / 40) (hc : 4 ≤ c) (hwin : Win Γ K a) (hV : 2 * VV K i₁ ≤ a)
    (hφ : ∀ i ≤ i₁, 1 ≤ q ^ 2 * ph ε K i) (hi : K - 1 ≤ i ∧ i < i₁ - 1) (hl : l < K) :
    K * (K - l) / VV K (i + 1) ^ 2 * mn K (i + 1) l * (w (i + 1) (l + 1) - w (i + 1) l) ^ 2 * (ε / 32 * a ^ 2) ≤
      q ^ 2 * sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l := by
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ha : (0 : ℝ) < a := by have := VV_pos K i₁; linarith
  have hbig : ∀ i ≤ i₁, ∀ l < K, (a : ℝ) / 4 ≤ lX a (i + l) ∨ i + l = 0 := by
    intro i hi l hl
    rcases Nat.eq_zero_or_pos (i + l) with h | h
    · exact Or.inr h
    · refine Or.inl (lx_big h ?_)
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
  have hx := (hbig (i + 1) (by omega) l hl).resolve_right (by omega)
  have hy0 : 0 ≤ lY K a (i - l + 1) := ly_nonneg _ _
  have e : Bp (lX a) (lY K a) (cu K w) i l - Bm (lX a) (lY K a) (cu K w) (i + 1) l =
      (lX a (i + 1 + l) + lY K a (i - l + 1)) * (w (i + 1) (l + 1) - w (i + 1) l) := by
    unfold Bp Bm
    rw [cu_ge (by omega), cu_ge (by omega), show i + l + 1 = i + 1 + l by ring,
      show (((i + 1 : ℕ) : ℤ) - l) = i - l + 1 by push_cast; ring]; ring
  have hsq : (a : ℝ) ^ 2 / 32 * (w (i + 1) (l + 1) - w (i + 1) l) ^ 2 ≤
      Bp (lX a) (lY K a) (cu K w) i l ^ 2 + Bm (lX a) (lY K a) (cu K w) (i + 1) l ^ 2 := by
    have h3 : (a : ℝ) ^ 2 / 16 ≤ (lX a (i + 1 + l) + lY K a (i - l + 1)) ^ 2 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg (w (i + 1) (l + 1) - w (i + 1) l))
    rw [← mul_pow, ← e] at h4
    nlinarith [sq_nonneg (Bp (lX a) (lY K a) (cu K w) i l + Bm (lX a) (lY K a) (cu K w) (i + 1) l)]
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
  have hB : sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l =
    fB ε c K i l * (Bp (lX a) (lY K a) (cu K w) i l ^ 2 + Bm (lX a) (lY K a) (cu K w) (i + 1) l ^ 2) := rfl
  rw [hB]
  have hf0 : 0 ≤ q ^ 2 * fB ε c K i l :=
    le_trans (mul_nonneg h0.le (mul_nonneg (div_nonneg hkl (sq_nonneg _)) hm0)) hf2
  have hm := mul_le_mul hf2 hsq (by positivity) hf0
  linarith

set_option maxHeartbeats 400000 in
lemma incr_site (hΓ : 1 ≤ Γ) (hwin : Win Γ K a) (hV : 2 * VV K i₁ ≤ a)
    (hφ : ∀ i ≤ i₁, 1 ≤ q ^ 2 * ph ε K i) (hi : K ≤ i ∧ i < i₁) (hl : l < K) :
    (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤
      4096 / a ^ 2 * (q ^ 2 * sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l) + 800 * Γ ^ 6 / K ^ 2 * w i (l + 1) ^ 2 := by
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have ha : (0 : ℝ) < a := by have := VV_pos K i₁; linarith
  have hK4 : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
    calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
      _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hwin.low 2
      _ = _ := by ring
  have haK : (a : ℝ) ^ 2 ≤ Γ ^ 2 * K ^ 4 := by
    calc (a : ℝ) ^ 2 ≤ (Γ * K ^ 2) ^ 2 := pow_le_pow_left₀ ha.le hwin.up 2
      _ = _ := by ring
  have hbig : ∀ i ≤ i₁, ∀ l < K, (a : ℝ) / 4 ≤ lX a (i + l) ∨ i + l = 0 := by
    intro i hi l hl
    rcases Nat.eq_zero_or_pos (i + l) with h | h
    · exact Or.inr h
    · refine Or.inl (lx_big h ?_)
      have h3 : (i : ℝ) ≤ i₁ := by exact_mod_cast hi
      have h4 : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
      unfold VV at hV; push_cast; linarith
  have hir : (K : ℝ) ≤ i := by exact_mod_cast hi.1
  have hi0 : (0 : ℝ) < i := by linarith
  have hi1r : (i : ℝ) + 1 ≤ i₁ := by exact_mod_cast hi.2
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast hl
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have hVi : 2 * VV K i ≤ a := by unfold VV at hV ⊢; linarith
  have hVp := VV_pos K i
  have hVK : (K : ℝ) ≤ VV K i := by unfold VV; linarith
  have hx := (hbig (i + 1) (by omega) l hl).resolve_right (by omega)
  rw [show i + 1 + l = i + l + 1 by ring] at hx
  have hy0 : 0 ≤ lY K a (i - l) := ly_nonneg _ _
  have hxy := xy_sq hwin hi.1 hl hVi
  set x := lX a (i + l + 1)
  set y := lY K a (i - l)
  have hd : |x - y| * a ≤ 10 * Γ ^ 2 * (K * VV K i) := by
    have h3 : |4 * x ^ 2 - 4 * y ^ 2| ≤ 10 * Γ ^ 2 * (K * VV K i) := by
      have hΓ2 : 1 ≤ Γ ^ 2 := one_le_pow₀ hΓ
      have hKV : (K : ℝ) ^ 2 ≤ K * VV K i := by nlinarith
      have h4 : 2 * (a : ℝ) ≤ 2 * Γ ^ 2 * (K * VV K i) := by
        have : (a : ℝ) ≤ Γ ^ 2 * (K * VV K i) := hwin.up.trans (mul_le_mul (by nlinarith) hKV (by positivity) (by positivity))
        linarith
      have h5 : (a : ℝ) ^ 2 / (i : ℝ) ^ 2 ≤ Γ ^ 2 * (K * VV K i) := by
        rw [div_le_iff₀ (by positivity)]
        have : (K : ℝ) ^ 2 ≤ (i : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hir 2
        calc (a : ℝ) ^ 2 ≤ Γ ^ 2 * K ^ 4 := haK
          _ = Γ ^ 2 * K ^ 2 * K ^ 2 := by ring
          _ ≤ Γ ^ 2 * (K * VV K i) * i ^ 2 := by gcongr
      have h6 : (2 * ((K : ℝ) - l) + 2) * VV K i ≤ 4 * (K * VV K i) := by
        calc _ ≤ (4 * (K : ℝ)) * VV K i := by gcongr; linarith
          _ = _ := by ring
      have h7 : (K : ℝ) * VV K i ≤ Γ ^ 2 * (K * VV K i) := le_mul_of_one_le_left (by positivity) hΓ2
      have h8 := abs_le.1 hxy
      rw [abs_le]
      have h9 : 0 ≤ Γ ^ 2 * ((K : ℝ) * VV K i) := by positivity
      constructor <;> linarith [h8.1, h8.2]
    have e : 4 * x ^ 2 - 4 * y ^ 2 = (x - y) * (4 * (x + y)) := by ring
    rw [e, abs_mul, abs_of_nonneg (show 0 ≤ 4 * (x + y) by linarith)] at h3
    refine le_trans ?_ h3
    gcongr; linarith
  have hsqd : (x - y) ^ 2 ≤ 25 * Γ ^ 4 * K ^ 2 := by
    have h4 : |x - y| ≤ 5 * Γ ^ 2 * K := by
      refine le_of_mul_le_mul_right (hd.trans ?_) ha
      calc 10 * Γ ^ 2 * (K * VV K i) = 5 * Γ ^ 2 * K * (2 * VV K i) := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (5 * Γ ^ 2 * (K : ℝ)) ^ 2 := sq_le_of_abs' h4
      _ = _ := by ring
  have hAp : Ap (lX a) (lY K a) (cu K w) i l = x * (w (i + 1) (l + 1) - w i (l + 1)) + (x - y) * w i (l + 1) := by
    unfold Ap; rw [cu_ge (by omega), cu_ge hi.1]; ring
  have h5 : (a : ℝ) ^ 2 / 16 * (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤
      2 * Ap (lX a) (lY K a) (cu K w) i l ^ 2 + 50 * Γ ^ 4 * K ^ 2 * w i (l + 1) ^ 2 := by
    have h6 : (a : ℝ) ^ 2 / 16 ≤ x ^ 2 := by nlinarith
    have h7 := mul_le_mul_of_nonneg_right h6 (sq_nonneg (w (i + 1) (l + 1) - w i (l + 1)))
    have h8 := mul_le_mul_of_nonneg_right hsqd (sq_nonneg (w i (l + 1)))
    rw [hAp]
    set d := w (i + 1) (l + 1) - w i (l + 1)
    nlinarith [sq_nonneg (x * d + 2 * ((x - y) * w i (l + 1)))]
  have h6 : Ap (lX a) (lY K a) (cu K w) i l ^ 2 ≤ 128 * (q ^ 2 * sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l) := by
    have hq0 := qq_pos hl
    have hqle := qq_le hl
    have hφi := hφ i (by omega)
    have hc1 : 1 ≤ 128 * (q ^ 2 * ((wα ε K K i l - wα ε K K i (l + 1)) / 2)) := by
      rw [wα_diff hl hi.1]; unfold eA
      have h7 : (1 : ℝ) / 128 ≤ K / 64 / qq K l := by
        rw [le_div_iff₀ hq0]; linarith
      have h8 := mul_le_mul hφi h7 (by norm_num) (by linarith)
      calc (1 : ℝ) = 128 * (1 * (1 / 128)) := by norm_num
        _ ≤ 128 * (q ^ 2 * ph ε K i * (K / 64 / qq K l)) := by gcongr
        _ = _ := by ring
    unfold sqA
    calc _ ≤ 1 * (Ap (lX a) (lY K a) (cu K w) i l ^ 2 + Am (lX a) (lY K a) (cu K w) i (l + 1) ^ 2) := by
          rw [one_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
      _ ≤ 128 * (q ^ 2 * ((wα ε K K i l - wα ε K K i (l + 1)) / 2)) *
          (Ap (lX a) (lY K a) (cu K w) i l ^ 2 + Am (lX a) (lY K a) (cu K w) i (l + 1) ^ 2) := by gcongr
      _ = _ := by ring
  have h7 : (w (i + 1) (l + 1) - w i (l + 1)) ^ 2 ≤
      16 / a ^ 2 * (256 * (q ^ 2 * sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l) + 50 * Γ ^ 4 * K ^ 2 * w i (l + 1) ^ 2) := by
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
  have e : 16 / (a : ℝ) ^ 2 * (256 * (q ^ 2 * sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l)) =
    4096 / a ^ 2 * (q ^ 2 * sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l) := by ring
  rw [e]; linarith

end

set_option maxHeartbeats 400000 in
/-- **The energy on a range of rows.** -/
theorem shell_of_energy {Γ ε : ℝ} (hΓ : 1 ≤ Γ) (h0 : 0 < ε) (h1 : ε ≤ 1 / 40) : ∃ C : ℝ, 0 < C ∧ ∃ K₀ : ℕ,
    ∀ (K a : ℕ) (w : ℕ → ℕ → ℝ), K₀ ≤ K → Win Γ K a → OnNodes K a w → ∀ (i₁ : ℕ) (q : ℝ), 2 * VV K i₁ ≤ a →
      0 < q → 1 ≤ q ^ 2 * ph ε K i₁ → Shell C q (forceN K a w / a ^ 2) K i₁ w := by
  obtain ⟨c, C, hc, hC, K₀, h⟩ := energy_bound hΓ h0 h1
  refine ⟨C * Γ ^ 2 + 32 * C / ε + (4096 * C + 800 * Γ ^ 6 * (C * Γ ^ 2)), by positivity, K₀ + 1,
    fun K a w hK hwin hw i₁ q hV hq hqφ => ?_⟩
  have hK1 := hwin.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK1
  have hF := forceN_nonneg K a w
  have ha : (0 : ℝ) < a := by have := VV_pos K i₁; linarith
  have hKa : K + i₁ < a := by
    have : ((K + i₁ : ℕ) : ℝ) < a := by push_cast; unfold VV at hV; linarith [(Nat.cast_nonneg i₁ : (0 : ℝ) ≤ i₁)]
    exact_mod_cast this
  have hE := h K a w (by omega) hwin hw
  set F : ℝ := forceN K a w / a ^ 2 with hFd
  have hF0 : 0 ≤ F := by positivity
  have hFa : forceN K a w = a ^ 2 * F := by rw [hFd]; field_simp
  have hK4 : (K : ℝ) ^ 4 ≤ Γ ^ 2 * a ^ 2 := by
    calc (K : ℝ) ^ 4 = (K ^ 2) ^ 2 := by ring
      _ ≤ (Γ * a) ^ 2 := pow_le_pow_left₀ (by positivity) hwin.low 2
      _ = _ := by ring
  have haK : (a : ℝ) ^ 2 ≤ Γ ^ 2 * K ^ 4 := by
    calc (a : ℝ) ^ 2 ≤ (Γ * K ^ 2) ^ 2 := pow_le_pow_left₀ ha.le hwin.up 2
      _ = _ := by ring
  -- the three sums of the energy
  have nA : ∀ i, ∀ l ∈ range K, 0 ≤ sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l := fun i l hl =>
    mul_nonneg (dα_nonneg hK1 (mem_range.1 hl)) (by positivity)
  have nB : ∀ i, ∀ l ∈ range (K + 1), 0 ≤ sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l := by
    intro i l hl
    refine mul_nonneg ?_ (by positivity)
    rcases (show l ≤ K by rw [mem_range] at hl; omega).lt_or_eq with h | rfl
    · exact (fB_pos h0 (by linarith) (by linarith) hK1 h).le
    · rw [wβ_top, wβ_top]; norm_num
  have nM : ∀ i, ∀ l ∈ range K, 0 ≤ ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 := fun i l _ => by
    have := ph_pos (ε := ε) hK1 (i + 1); positivity
  have sA : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l :=
    sum_nonneg fun i _ => sum_nonneg (nA i)
  have sB : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l :=
    sum_nonneg fun i _ => sum_nonneg (nB i)
  have sM : 0 ≤ ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 :=
    sum_nonneg fun i _ => sum_nonneg (nM i)
  rw [hFa] at hE
  -- the common factor
  have hφ : ∀ i ≤ i₁, 1 ≤ q ^ 2 * ph ε K i := fun i hi =>
    hqφ.trans (mul_le_mul_of_nonneg_left (ph_anti' h0.le (by linarith) hK1 hi) (sq_nonneg q))
  -- rows as shifted rows
  have hshift : ∀ (g : ℕ → ℝ), ∑ i ∈ Ico K i₁, g i = ∑ i ∈ Ico (K - 1) (i₁ - 1), g (i + 1) := by
    intro g
    rw [sum_Ico_add' (fun i => g i) (K - 1) (i₁ - 1) 1]
    rcases Nat.eq_zero_or_pos i₁ with h | h
    · subst h; rw [Ico_eq_empty (by omega), Ico_eq_empty (by omega)]
    · rw [show K - 1 + 1 = K by omega, show i₁ - 1 + 1 = i₁ by omega]
  have hsub : Ico (K - 1) (i₁ - 1) ⊆ range a := fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega
  have hsub' : Ico K i₁ ⊆ range a := fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega
  -- the mass
  have hmass : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 ≤ C * Γ ^ 2 * q ^ 2 * K ^ 2 * F := by
    have h2 : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 * K ^ 2 ≤ q ^ 2 * (C * (a ^ 2 * F)) := by
      calc _ ≤ ∑ i ∈ Ico (K - 1) (i₁ - 1), ∑ l ∈ range K,
            q ^ 2 * (ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2) := by
            rw [hshift fun i => ∑ l ∈ range K, w i (l + 1) ^ 2 * K ^ 2]
            refine sum_le_sum fun i hi => sum_le_sum fun l _ => ?_
            rw [mem_Ico] at hi
            rw [cu_ge (by omega)]
            have := mul_le_mul_of_nonneg_right (hφ (i + 1) (by omega))
              (show 0 ≤ (K : ℝ) ^ 2 * w (i + 1) (l + 1) ^ 2 by positivity)
            linarith
        _ ≤ q ^ 2 * ∑ i ∈ range a, ∑ l ∈ range K, ph ε K (i + 1) * K ^ 2 * cu K w (i + 1) (l + 1) ^ 2 := by
            rw [mul_sum]
            refine le_trans (le_of_eq (sum_congr rfl fun i _ => (mul_sum _ _ _).symm)) ?_
            exact sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => mul_nonneg (sq_nonneg q) (sum_nonneg (nM i))
        _ ≤ _ := by gcongr; linarith
    simp_rw [← sum_mul] at h2
    have h3 : (∑ i ∈ Ico K i₁, ∑ l ∈ range K, w i (l + 1) ^ 2) * (K : ℝ) ^ 2 ≤ C * Γ ^ 2 * q ^ 2 * K ^ 2 * F * K ^ 2 := by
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
    have h2 : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 *
        (ε / 32 * a ^ 2) ≤ q ^ 2 * (C * (a ^ 2 * F)) := by
      calc _ ≤ ∑ i ∈ Ico (K - 1) (i₁ - 1), ∑ l ∈ range K, q ^ 2 * sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l := by
            rw [hshift fun i => ∑ l ∈ range K, K * (K - l) / VV K i ^ 2 * mn K i l * (w i (l + 1) - w i l) ^ 2 *
              (ε / 32 * a ^ 2)]
            refine sum_le_sum fun i hi => sum_le_sum fun l hl => ?_
            rw [mem_Ico] at hi; rw [mem_range] at hl
            exact edge_site h0 h1 hc hwin hV hφ hi hl
        _ ≤ q ^ 2 * ∑ i ∈ range a, ∑ l ∈ range (K + 1), sqB (lX a) (lY K a) (cu K w) (wβ ε c K) i l := by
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
      incr_site hΓ hwin hV hφ (mem_Ico.1 hi) (mem_range.1 hl)).trans ?_
    simp_rw [sum_add_distrib, ← mul_sum]
    have hA : ∑ i ∈ Ico K i₁, ∑ l ∈ range K, sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l ≤ C * (a ^ 2 * F) :=
      (sum_le_sum_of_subset_of_nonneg hsub' fun i _ _ => sum_nonneg (nA i)).trans (by linarith)
    have t1 : 4096 / (a : ℝ) ^ 2 * (q ^ 2 * ∑ i ∈ Ico K i₁, ∑ l ∈ range K,
        sqA (lX a) (lY K a) (cu K w) (wα ε K K) i l) ≤ 4096 * C * (q ^ 2 * F) := by
      calc _ ≤ 4096 / (a : ℝ) ^ 2 * (q ^ 2 * (C * (a ^ 2 * F))) := by gcongr
        _ = _ := by field_simp
    have t2 : 800 * Γ ^ 6 / (K : ℝ) ^ 2 * ∑ i ∈ Ico K i₁, ∑ l ∈ range K, w i (l + 1) ^ 2 ≤
        800 * Γ ^ 6 * (C * Γ ^ 2) * (q ^ 2 * F) := by
      calc _ ≤ 800 * Γ ^ 6 / (K : ℝ) ^ 2 * (C * Γ ^ 2 * q ^ 2 * K ^ 2 * F) := by gcongr
        _ = _ := by field_simp
    have t3 : 0 ≤ (C * Γ ^ 2 + 32 * C / ε) * (q ^ 2 * F) := by positivity
    linarith

end

end SquareRootGrowth
