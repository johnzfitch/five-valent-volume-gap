/-
"Square-root growth on the half-step family", Section 5, Lemma 5.1: the diagonal of the identity for the links of the
family and the weights of `GrowthWeights`.
-/
import SquareRootGrowth.GrowthWeights

namespace SquareRootGrowth

open Finset UniformGap

/-- The links of the family, indexed by `i + l` and `i - l`. -/
noncomputable def lX (a : ℕ) : ℕ → ℝ := lx a
noncomputable def lY (K a : ℕ) (m : ℤ) : ℝ := ly a (K - 1 / 2 + m)

lemma cellZ_A (K a : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) :
    cellZ K a w i l = Ap (lX a) (lY K a) w i l + Am (lX a) (lY K a) w i l := by
  unfold cellZ Ap Am lX lY kk; push_cast
  rw [show (K : ℝ) - 1 / 2 + (i - l) = K - 1 / 2 + i - l by ring,
    show (K : ℝ) - 1 / 2 + (i - l + 1) = K - 1 / 2 + i - l + 1 by ring]; ring

lemma cellZ_B (K a : ℕ) (w : ℕ → ℕ → ℝ) (i l : ℕ) :
    cellZ K a w i l = Bp (lX a) (lY K a) w i l + Bm (lX a) (lY K a) w i l := by
  unfold cellZ Bp Bm lX lY kk; push_cast
  rw [show (K : ℝ) - 1 / 2 + (i - l) = K - 1 / 2 + i - l by ring,
    show (K : ℝ) - 1 / 2 + (i - l + 1) = K - 1 / 2 + i - l + 1 by ring]; ring

/-- The singular part of `4 x²`. -/
noncomputable def cx (a n : ℕ) : ℝ := ((a : ℝ) ^ 2 - n ^ 2) / (4 * (n : ℝ) ^ 2 - 1)

lemma four_lx_sq {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) : 4 * lx a n ^ 2 = (a : ℝ) ^ 2 - n ^ 2 + cx a n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h3 : 4 * (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  rw [lx_sq h1 h2]; unfold cx; field_simp

lemma cx_nonneg {a n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ a) : 0 ≤ cx a n := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) ≤ a := by exact_mod_cast h2
  exact div_nonneg (by nlinarith) (by nlinarith)

lemma cx_anti {a n : ℕ} (h1 : 1 ≤ n) (h2 : n + 1 ≤ a) : cx a (n + 1) ≤ cx a n := by
  have h1' : (1 : ℝ) ≤ n := by exact_mod_cast h1
  have h2' : (n : ℝ) + 1 ≤ a := by exact_mod_cast h2
  unfold cx
  exact div_le_div₀ (by nlinarith) (by push_cast; nlinarith) (by nlinarith) (by push_cast; nlinarith)

lemma four_lY_sq {K a : ℕ} {m : ℤ} (h1 : -(a : ℤ) ≤ K + m - 1) (h2 : (K : ℤ) + m ≤ a) :
    4 * lY K a m ^ 2 = ((a : ℝ) - 1 / 2) ^ 2 - (K - 1 / 2 + m) ^ 2 := by
  have h1' : -(a : ℝ) ≤ K + m - 1 := by exact_mod_cast h1
  have h2' : (K : ℝ) + m ≤ a := by exact_mod_cast h2
  unfold lY; rw [ly_sq (by nlinarith)]; ring

/-- The means of the common factor times the capped bulk value. -/
noncomputable def GG (ε c : ℝ) (K i l : ℕ) : ℝ := (ph ε K i * gb c K i l + ph ε K (i + 1) * gb c K (i + 1) l) / 2

/-- The part of the diagonal coming from `β`, and the row above. -/
lemma diag_eq {ε c : ℝ} {n K a i l : ℕ} (hn : n ≤ i + 1) (h : (i + 1, l + 1) ∈ nodes K a) :
    4 * diagW (lX a) (lY K a) (wα ε n K) (wβ ε c K) i l =
      (AA K l + AA K (l + 1)) / 2 * ((if i < n then 0 else ph ε K i) *
        ((a - 1 / 4) + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * (VV K i + 1 - 1) + cx a (i + l + 1)) -
          ph ε K (i + 1) * ((a - 1 / 4) + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * (VV K i + 1 + 1) + cx a (i + l + 2)))
      + 2 * K * (K - ((l : ℝ) + 1) + 1) * GG ε c K i l *
          ((a - 1 / 4) + (K + 1 / 2 - 2 * ((l : ℝ) + 1) + 1) * (VV K i + 1) + cx a (i + l + 1))
      - 2 * K * (K - ((l : ℝ) + 1)) * GG ε c K i (l + 1) *
          ((a - 1 / 4) + (K + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1) + cx a (i + l + 2)) := by
  rw [mem_nodes] at h
  have e1 := four_lx_sq (a := a) (show 1 ≤ i + l + 1 by omega) (by omega)
  have e2 := four_lx_sq (a := a) (show 1 ≤ i + l + 2 by omega) (by omega)
  have e3 := four_lY_sq (K := K) (a := a) (m := i - l) (by omega) (by omega)
  have e4 := four_lY_sq (K := K) (a := a) (m := i - l + 1) (by omega) (by omega)
  unfold diagW am bm wα wβ
  simp only [show ¬ (i + 1 < n) by omega, ite_false]
  have e1' : 4 * lX a (i + l + 1) ^ 2 = (a : ℝ) ^ 2 - (i + l + 1) ^ 2 + cx a (i + l + 1) := by
    unfold lX; rw [e1]; push_cast; ring
  have e2' : 4 * lX a (i + l + 2) ^ 2 = (a : ℝ) ^ 2 - (i + l + 2) ^ 2 + cx a (i + l + 2) := by
    unfold lX; rw [e2]; push_cast; ring
  push_cast at e3 e4
  unfold GG VV
  generalize cx a (i + l + 1) = c0 at *
  generalize cx a (i + l + 2) = c1 at *
  have f1 : lX a (i + l + 1) ^ 2 = ((a : ℝ) ^ 2 - (i + l + 1) ^ 2 + c0) / 4 := by linarith
  have f2 : lX a (i + l + 2) ^ 2 = ((a : ℝ) ^ 2 - (i + l + 2) ^ 2 + c1) / 4 := by linarith
  have f3 : lY K a (i - l) ^ 2 = (((a : ℝ) - 1 / 2) ^ 2 - (K - 1 / 2 + (i - l)) ^ 2) / 4 := by linarith
  have f4 : lY K a (i - l + 1) ^ 2 = (((a : ℝ) - 1 / 2) ^ 2 - (K - 1 / 2 + (i - l + 1)) ^ 2) / 4 := by linarith
  rw [f1, f2, f3, f4]
  split_ifs <;> (push_cast; ring)

section
variable {ε c Γ : ℝ} {n K a i l : ℕ}

lemma ph_he (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 1 ≤ K) (i : ℕ) :
    (ph ε K i - ph ε K (i + 1)) * (VV K i + 1 - 1) ≤ 1 / 20 * ph ε K (i + 1) := by
  have h := (ph_step h0 (by linarith) hK i).1
  have := ph_pos (ε := ε) hK (i + 1)
  rw [add_sub_cancel_right]; nlinarith

/-- **Lemma 5.1**, the bulk. -/
lemma diag_bulk (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 40 ≤ K) (hn : n ≤ i) (h : (i + 1, l + 1) ∈ nodes K a)
    (hb : 1 / VV K i ≤ c * √(2 * l + 1 : ℝ) / (K * √K)) :
    ph ε K (i + 1) * K ^ 2 ≤ 4 * diagW (lX a) (lY K a) (wα ε n K) (wβ ε c K) i l := by
  rw [diag_eq (by omega) h, ite_eq_right (by omega)]
  rw [mem_nodes] at h
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast h.2.2.1
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hV1 : VV K i ≤ VV K (i + 1) := by rw [VV_succ]; linarith
  have hb' : c * √(2 * l + 1 : ℝ) / (K * √K) ≤ c * √(2 * (l + 1 : ℕ) + 1 : ℝ) / (K * √K) := by
    have hc : 0 ≤ c := by
      by_contra hc
      have h3 : c * √(2 * l + 1 : ℝ) / (K * √K) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Real.sqrt_nonneg _)) (by positivity)
      have : 0 < 1 / VV K i := one_div_pos.2 (VV_pos K i)
      linarith
    gcongr; push_cast; linarith
  have hinv : 1 / VV K (i + 1) ≤ 1 / VV K i := one_div_le_one_div_of_le (VV_pos K i) hV1
  have g1 : gb c K i l = 1 / VV K i := min_eq_left hb
  have g2 : gb c K (i + 1) l = 1 / VV K (i + 1) := min_eq_left (hinv.trans hb)
  have g3 : gb c K i (l + 1) = 1 / VV K i := min_eq_left (hb.trans hb')
  have g4 : gb c K (i + 1) (l + 1) = 1 / VV K (i + 1) := min_eq_left ((hinv.trans hb).trans hb')
  have hG0 : GG ε c K i l = (ph ε K i / (VV K i + 1 - 1) + ph ε K (i + 1) / (VV K i + 1 + 1)) / 2 := by
    unfold GG; rw [g1, g2, VV_succ, show VV K i + 1 - 1 = VV K i by ring, show VV K i + 1 + 1 = VV K i + 2 by ring]; ring
  have hG1 : GG ε c K i (l + 1) = GG ε c K i l := by unfold GG; rw [g1, g2, g3, g4]
  rw [hG1]
  have hA := AA_bounds (K := K) (by omega) l
  have hA' := AA_bounds (K := K) (by omega) (l + 1)
  exact bulk_real (by linarith) (by linarith) hlr (by linarith) (ph_pos (by omega) _).le
    (ph_anti h0 (by linarith) (by omega) i) (ph_he h0 h1 (by omega) i) (by linarith [hA.1, hA'.1])
    (by linarith [hA.2, hA'.2]) (by linarith) (cx_nonneg (by omega) (by omega)) (cx_anti (by omega) (by omega)) hG0

lemma cx_le (hw : Win Γ K a) (hi : K ≤ i + 1) :
    cx a (i + l + 1) ≤ 6 * Γ ^ 2 * K ^ 2 := by
  have hi1 : (1 : ℝ) ≤ (i : ℝ) + l + 1 := by
    linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l), (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hw.K1
  have hir : (K : ℝ) ≤ i + 1 := by exact_mod_cast hi
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hq : (0 : ℝ) < 4 * (i + l + 1) ^ 2 - 1 := by nlinarith
  unfold cx; push_cast
  rw [div_le_iff₀ hq]
  have h1 : (a : ℝ) ^ 2 ≤ (Γ * K ^ 2) ^ 2 := pow_le_pow_left₀ ha0 hw.up 2
  have h2 : (K : ℝ) ^ 2 ≤ (i + l + 1) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have h3 : (3 : ℝ) * K ^ 2 ≤ 4 * (i + l + 1) ^ 2 - 1 := by nlinarith
  have h4 : 6 * Γ ^ 2 * K ^ 2 * (3 * (K : ℝ) ^ 2) ≤ 6 * Γ ^ 2 * K ^ 2 * (4 * (i + l + 1) ^ 2 - 1) := by gcongr
  nlinarith [mul_nonneg (sq_nonneg Γ) (sq_nonneg ((K : ℝ) ^ 2)), sq_nonneg ((i : ℝ) + l + 1)]

/-- The size of the terms in the diagonal. -/
lemma size_P (hw : Win Γ K a) (hi : K ≤ i + 1) (h : (i + 1, l + 1) ∈ nodes K a) :
    (a - 1 / 4 : ℝ) + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i + cx a (i + l + 1) ≤ 8 * Γ ^ 2 * (K * VV K i) := by
  have h1 := cx_le (l := l) hw hi
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hw.K1
  have hΓ := hw.one
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have h2 : (K : ℝ) ^ 2 ≤ K * VV K i := by nlinarith
  have h3 : 0 ≤ (K : ℝ) * VV K i := mul_nonneg (by linarith) (VV_pos K i).le
  have h4 : (a : ℝ) ≤ Γ ^ 2 * (K * VV K i) := by
    calc (a : ℝ) ≤ Γ * K ^ 2 := hw.up
      _ ≤ Γ ^ 2 * (K * VV K i) := mul_le_mul (by nlinarith) h2 (sq_nonneg _) (sq_nonneg _)
  have h5 : (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i ≤ Γ ^ 2 * (K * VV K i) := by
    calc _ ≤ K * VV K i := mul_le_mul_of_nonneg_right (by linarith) (VV_pos K i).le
      _ ≤ _ := le_mul_of_one_le_left h3 (one_le_pow₀ hΓ)
  have h6 : 6 * Γ ^ 2 * (K : ℝ) ^ 2 ≤ 6 * Γ ^ 2 * (K * VV K i) := by gcongr
  linarith

set_option maxHeartbeats 600000 in
/-- **Lemma 5.1**, the incoming strip. -/
lemma diag_strip (h0 : 0 ≤ ε) (h1 : ε ≤ 1 / 40) (hK : 40 ≤ K) (hw : Win Γ K a) (hc : 4 ≤ c) (hi : K ≤ i + 1) (hn : n ≤ i)
    (h : (i + 1, l + 1) ∈ nodes K a) (hb : c * √(2 * l + 1 : ℝ) / (K * √K) < 1 / VV K i) :
    -(50 * Γ ^ 2 * c * ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1)) ≤
      4 * diagW (lX a) (lY K a) (wα ε n K) (wβ ε c K) i l := by
  rw [diag_eq (by omega) h, ite_eq_right (by omega)]
  have hs := size_P hw hi h
  have h' := h
  rw [mem_nodes] at h
  have hKr : (40 : ℝ) ≤ K := by exact_mod_cast hK
  have hsK : 0 < √(K : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hlr : (l : ℝ) + 1 ≤ K := by exact_mod_cast h.2.2.1
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast (by omega : 1 ≤ a)
  have hV : (K : ℝ) ≤ VV K i := by unfold VV; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hVp := VV_pos K i
  have hΓ := hw.one
  -- the strip is short
  have hL : 4 * ((l : ℝ) + 1) ≤ 3 * K := by
    rw [div_lt_div_iff₀ (by positivity) hVp, one_mul] at hb
    have h3 : c * √(2 * l + 1 : ℝ) * K ≤ c * √(2 * l + 1 : ℝ) * VV K i := by gcongr
    have h4 : c * √(2 * l + 1 : ℝ) ≤ √K := by
      have : c * √(2 * l + 1 : ℝ) * K < √K * K := by linarith
      exact (lt_of_mul_lt_mul_right this (by linarith)).le
    have h5 : 4 * √(2 * l + 1 : ℝ) ≤ √K := le_trans (by gcongr) h4
    have h6 := pow_le_pow_left₀ (by positivity) h5 2
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by linarith)] at h6
    linarith
  have hφ := ph_anti h0 (by linarith) (show 1 ≤ K by omega) i
  have hφ0 := (ph_pos (ε := ε) (show 1 ≤ K by omega) (i + 1)).le
  have hD : GG ε c K i (l + 1) - GG ε c K i l ≤ ph ε K i * (c / (√((l : ℝ) + 1) * (K * √K))) := by
    have d1 := gb_diff (c := c) (by linarith) K i l
    have d2 := gb_diff (c := c) (by linarith) K (i + 1) l
    have d0 : 0 ≤ c / (√((l : ℝ) + 1) * (K * √K)) := by positivity
    have e1 := mul_le_mul_of_nonneg_left d1 (hφ0.trans hφ)
    have e2 := (mul_le_mul_of_nonneg_left d2 hφ0).trans (mul_le_mul_of_nonneg_right hφ d0)
    unfold GG; linarith
  have hG0 : 0 ≤ GG ε c K i l := by
    unfold GG
    have := mul_nonneg (hφ0.trans hφ) (gb_nonneg (c := c) (by linarith) K i l)
    have := mul_nonneg hφ0 (gb_nonneg (c := c) (by linarith) K (i + 1) l)
    linarith
  have hGm : GG ε c K i l ≤ GG ε c K i (l + 1) := by
    unfold GG
    have := mul_le_mul_of_nonneg_left (gb_mono (c := c) (by linarith) K i l) (hφ0.trans hφ)
    have := mul_le_mul_of_nonneg_left (gb_mono (c := c) (by linarith) K (i + 1) l) hφ0
    linarith
  have hA := AA_bounds (K := K) (by omega) l
  have hA' := AA_bounds (K := K) (by omega) (l + 1)
  have hc1 := cx_anti (a := a) (n := i + l + 1) (by omega) (by omega)
  have hP : (a - 1 / 4 : ℝ) + (K + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1) + cx a (i + l + 2) ≤
      8 * Γ ^ 2 * (K * VV K i) := by
    refine le_trans ?_ hs
    have : (K + 1 / 2 - 2 * ((l : ℝ) + 1) - 1) * (VV K i + 1) ≤ (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i := by
      nlinarith
    linarith [hc1]
  have hmain := strip_real (K := K) (L := (l : ℝ) + 1) (U := VV K i + 1) (m := (AA K l + AA K (l + 1)) / 2)
    (a' := a - 1 / 4) (c0 := cx a (i + l + 1)) (c1 := cx a (i + l + 2)) (by linarith) (by linarith) hlr (by linarith)
    hφ0 hφ (ph_he h0 h1 (by omega) i) (by linarith [hA.1, hA'.1]) (by linarith [hA.2, hA'.2]) (by linarith)
    (cx_nonneg (by omega) (by omega)) hc1 hG0 hGm hD hL (by positivity) hP
  refine le_trans (neg_le_neg ?_) hmain
  have hsl : 0 < √((l : ℝ) + 1) := Real.sqrt_pos.2 (by linarith)
  have hsl2 : √((l : ℝ) + 1) ≤ √K := Real.sqrt_le_sqrt hlr
  have hK2 : √(K : ℝ) * √K = K := Real.mul_self_sqrt (by linarith)
  set T : ℝ := ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1) with hT
  have hφi : 0 ≤ ph ε K i := hφ0.trans hφ
  have hT0 : 0 ≤ T := by positivity
  have h7 : (K : ℝ) ^ 2 * ph ε K (i + 1) ≤ T := by
    rw [hT, le_div_iff₀ hsl]
    calc (K : ℝ) ^ 2 * ph ε K (i + 1) * √((l : ℝ) + 1) ≤ K ^ 2 * ph ε K i * √K := by gcongr
      _ = ph ε K i * (K * √K) * K := by ring
      _ ≤ _ := by gcongr
  have h8 : 2 * (K : ℝ) ^ 2 * (ph ε K i * (c / (√((l : ℝ) + 1) * (K * √K)))) * (8 * Γ ^ 2 * (K * VV K i)) =
      16 * Γ ^ 2 * c * T := by
    rw [hT]
    have : (K : ℝ) * (K * K) = (K * √K) * (K * √K) := by
      calc (K : ℝ) * (K * K) = K * K * (√K * √K) := by rw [hK2]; ring
        _ = _ := by ring
    field_simp
    rw [show (√(K : ℝ)) ^ 2 = K by rw [sq, hK2]]
    ring
  have h9 : 5 * T ≤ 34 * Γ ^ 2 * c * T := by
    refine mul_le_mul_of_nonneg_right ?_ hT0
    have := mul_le_mul (one_le_pow₀ (n := 2) hΓ) hc (by norm_num) (sq_nonneg Γ)
    linarith
  have e : 50 * Γ ^ 2 * c * ph ε K i * (K * √K) * VV K i / √((l : ℝ) + 1) = 50 * Γ ^ 2 * c * T := by rw [hT]; ring
  rw [h8, e]; linarith

/-- The row in which `α` starts. -/
lemma diag_cut (h0 : 0 ≤ ε) (hw : Win Γ K a) (hi : K ≤ i + 1) (h : (i + 1, l + 1) ∈ nodes K a) :
    4 * diagW (lX a) (lY K a) (wα ε 0 K) (wβ ε c K) i l - 24 * Γ ^ 2 * K ^ 2 * VV K i ≤
      4 * diagW (lX a) (lY K a) (wα ε (i + 1) K) (wβ ε c K) i l := by
  rw [diag_eq (n := 0) (by omega) h, diag_eq (n := i + 1) le_rfl h, ite_eq_right (by omega), ite_eq_left (by omega)]
  have hs := size_P hw hi h
  have hK := hw.K1
  have hKr : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hA := AA_bounds hK l
  have hA' := AA_bounds hK (l + 1)
  have hφ := (ph_pos (ε := ε) hK i).le
  have hφ1 := ph_le_one h0 K i
  have hVp := VV_pos K i
  rw [add_sub_cancel_right]
  have hm0 : 0 ≤ (AA K l + AA K (l + 1)) / 2 := by linarith [hA.1, hA'.1]
  have hm : (AA K l + AA K (l + 1)) / 2 ≤ 3 * K := by linarith [hA.2, hA'.2]
  have h1 : (AA K l + AA K (l + 1)) / 2 * (ph ε K i * ((a - 1 / 4) + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i +
      cx a (i + l + 1))) ≤ 24 * Γ ^ 2 * K ^ 2 * VV K i := by
    have h2 : ph ε K i * ((a - 1 / 4) + (K + 1 / 2 - 2 * ((l : ℝ) + 1)) * VV K i + cx a (i + l + 1)) ≤
        1 * (8 * Γ ^ 2 * (K * VV K i)) :=
      (mul_le_mul_of_nonneg_left hs hφ).trans (mul_le_mul_of_nonneg_right hφ1 (by positivity))
    calc _ ≤ (AA K l + AA K (l + 1)) / 2 * (1 * (8 * Γ ^ 2 * (K * VV K i))) := mul_le_mul_of_nonneg_left h2 hm0
      _ ≤ 3 * K * (1 * (8 * Γ ^ 2 * (K * VV K i))) := mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring
  linarith

end

end SquareRootGrowth
