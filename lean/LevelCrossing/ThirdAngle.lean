/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the angles of the waves of the two ends stay apart for every frequency.
-/
import LevelCrossing.ThirdSlope
import LevelCrossing.ThirdFin

namespace LevelCrossing.ThirdAngle

open Filter Topology PhaseRule PhaseRule.Connection ThirdBasis ThirdPhase ThirdSlope ThirdFin ComplexConjugate

theorem delta_eq (j : ℕ) : delta 0 3 (-1) (2 * j + 1) = if j % 2 = 1 then 1 else 0 := by
  have h1 : ¬FreeEnd.leftFree 0 3 (2 * j + 1) := by rintro ⟨i, hi, -⟩; omega
  have h2 : FreeEnd.rightFree (-1) (2 * j + 1) ↔ j % 2 = 1 := by
    unfold FreeEnd.rightFree
    rw [if_pos (by norm_num)]
    constructor
    · rintro ⟨l, h, h'⟩; norm_num at h'; omega
    · intro h; exact ⟨j, rfl, Or.inr ⟨by norm_num; omega, by omega⟩⟩
  unfold delta Xor
  simp only [h1, h2]
  simp

/-- The square of the sine of the difference of the angles. -/
theorem sine_sq (L : ℝ) {σ : ℝ} (hσ : 0 < σ) (j : ℕ) : Real.sin (thL σ j - thR L σ j) ^ 2 =
    (1 - (-1) ^ delta 0 3 (-1) (2 * j + 1) * Real.cos (2 * (σ / (2 * fr j) * L + phase D3 ((2 * j + 1 : ℕ) / 2) (σ / (2 * fr j))))) / 2 := by
  have hr : 0 < fr j := by linarith [fr_ge j]
  set p := σ / (2 * fr j) with hp
  have hp0 : 0 < p := by positivity
  set φ := phase D3 ((2 * j + 1 : ℕ) / 2) p with hφ
  set κ := kap σ j with hκ
  have hκ' : κ = ((2 * j + 1 : ℕ) : ℂ) / 2 + p * Complex.I := by rw [hκ, kap, ← hp, fr]; push_cast; ring
  have him : κ.im ≠ 0 := by
    have : κ.im = p := by rw [hκ, kap, ← hp]; simp
    rw [this]; exact hp0.ne'
  have him' : (-κ).im ≠ 0 := by simpa using him
  have hG : ∀ z : ℂ, z.im ≠ 0 → gz (-1 / 2) z * Tz 0 (3 / 2) z = calG D3 z ∧ gz (-1 / 2) z ≠ 0 ∧ Tz 0 (3 / 2) z ≠ 0 := fun z hz => by
    have h := gT 0 3 (-1) z
    have h' : gz (-1 / 2) z * Tz 0 (3 / 2) z = calG D3 z := by
      refine mul_left_cancel₀ (cL_ne_zero 0) ?_
      push_cast at h
      rw [← h]; ring
    have h2 : gz (-1 / 2) z * Tz 0 (3 / 2) z ≠ 0 := by rw [h']; exact PhaseAux.calG_ne_zero D3 hz
    exact ⟨h', left_ne_zero_of_mul h2, right_ne_zero_of_mul h2⟩
  obtain ⟨g1, g2, g3⟩ := hG κ him
  obtain ⟨g1', g2', g3'⟩ := hG (-κ) him'
  set u := Tz 0 (3 / 2) κ / Tz 0 (3 / 2) (-κ) with hu
  set v := gz (-1 / 2) (-κ) / gz (-1 / 2) κ with hv
  have hu0 : u ≠ 0 := div_ne_zero g3 g3'
  have hv0 : v ≠ 0 := div_ne_zero g2' g2
  have hQ : bigQ D3 κ = u / v := by
    unfold bigQ
    rw [← g1, ← g1', hu, hv]; field_simp
  set x := Complex.arg u - Complex.arg v with hx
  have hW : bigQ D3 κ = (‖u‖ / ‖v‖ : ℝ) * Complex.exp (x * Complex.I) := by
    rw [hQ, hx]
    push_cast
    rw [sub_mul, Complex.exp_sub]
    nth_rewrite 1 [← Complex.norm_mul_exp_arg_mul_I u, ← Complex.norm_mul_exp_arg_mul_I v]
    rw [mul_div_mul_comm]
  have hc : ((‖u‖ / ‖v‖ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (norm_pos_iff.2 hu0) (norm_pos_iff.2 hv0)).ne'
  have h1 := Rule.bigQ_reflect (m := 0) (dn := 3) (lam := -1) (by norm_num) (by decide) (show 0 < 2 * j + 1 by omega) (by omega) hp0
  rw [← hκ', hW, map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at h1
  have h2 : Complex.exp (x * Complex.I) = (-1) ^ delta 0 3 (-1) (2 * j + 1) * Complex.exp (2 * φ * Complex.I) * Complex.exp (conj (x * Complex.I)) := by
    refine mul_left_cancel₀ hc (h1.trans ?_)
    ring
  have h3 : Complex.exp ((2 * (p * L + x) : ℝ) * Complex.I) = ((-1) ^ delta 0 3 (-1) (2 * j + 1) : ℝ) * Complex.exp ((2 * (p * L + φ) : ℝ) * Complex.I) := by
    have e1 : ((2 * (p * L + x) : ℝ) : ℂ) * Complex.I = (2 * (p * L) : ℝ) * Complex.I + (x * Complex.I + x * Complex.I) := by push_cast; ring
    have e2 : ((2 * (p * L + φ) : ℝ) : ℂ) * Complex.I = (2 * (p * L) : ℝ) * Complex.I + 2 * φ * Complex.I := by push_cast; ring
    have e3 : conj ((x : ℂ) * Complex.I) = -(x * Complex.I) := by simp
    rw [e1, e2, Complex.exp_add, Complex.exp_add, Complex.exp_add]
    nth_rewrite 1 [h2]
    rw [e3]
    have e4 : Complex.exp (-(x * Complex.I)) * Complex.exp (x * Complex.I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    push_cast
    linear_combination (Complex.exp (2 * (p * L) * Complex.I) * (-1) ^ delta 0 3 (-1) (2 * j + 1) * Complex.exp (2 * φ * Complex.I)) * e4
  have h4 := congrArg Complex.re h3
  rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re] at h4
  have e5 : thL σ j - thR L σ j = p * L + x := by unfold thL thR; rw [← hp, hx]; ring
  rw [e5, ← h4, Real.sin_sq_eq_half_sub]; ring

theorem sin_low {x : ℝ} (h1 : 0 ≤ x) (h2 : x ≤ 1.8) : x / 2 ≤ Real.sin x := by
  have hpi := Real.pi_gt_d4
  rcases le_total x (Real.pi / 2) with h | h
  · have := Real.mul_le_sin h1 h
    have h3 : 1 / 2 ≤ 2 / Real.pi := by rw [div_le_div_iff₀ (by norm_num) Real.pi_pos]; linarith [Real.pi_lt_four]
    nlinarith
  · have h3 := Real.mul_le_sin (x := Real.pi - x) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h3
    have h4 := Real.sin_gt_sub_cube (x := 1) one_pos
    have h5 : Real.sin (Real.pi - x) ≥ Real.sin 1.24 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    rw [Real.sin_pi_sub] at h5
    have h6 : Real.cos (Real.pi / 2 - 1.24) = Real.sin 1.24 := Real.cos_pi_div_two_sub _
    have h7 := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 2 - 1.24)
    have h8 := Real.pi_lt_d4
    rw [h6] at h7
    have h9 : (Real.pi / 2 - 1.24) ^ 2 ≤ 0.11 := by nlinarith
    linarith

/-- **The angles stay apart.** -/
theorem angle_piece : AnglePiece := by
  intro L σ ⟨hL, h1, h2⟩ j
  have hL0 : 0 < L := by linarith
  have hσ : 0 < σ := by by_contra h; nlinarith [not_lt.1 h]
  have hσ2 : σ ≤ 0.4907 := by nlinarith
  have hr : 0 < fr j := by linarith [fr_ge j]
  have key := sine_sq L hσ j
  rw [delta_eq] at key
  set p := σ / (2 * fr j) with hp
  have hp0 : 0 < p := by positivity
  have hpr : p * (2 * fr j) = σ := div_mul_cancel₀ _ (by positivity)
  have hpL : p * L * (2 * fr j) = σ * L := by rw [← hpr]; ring
  set φ := phase D3 ((2 * j + 1 : ℕ) / 2) p with hφ
  set α := p * L + φ with hα
  set s := Real.sin (thL σ j - thR L σ j) with hs
  have hcast : (((2 * j + 1 : ℕ) : ℝ) / 2) = fr j := by unfold fr; push_cast; ring
  have fin : ∀ y : ℝ, s ^ 2 = y ^ 2 → 1 / 4 ≤ fr j * |y| → 1 / 4 ≤ fr j * |s| := fun y e h => by rw [(sq_eq_sq_iff_abs_eq_abs _ _).1 e]; exact h
  have odd : j % 2 = 1 → s ^ 2 = Real.cos α ^ 2 := fun h => by rw [key, if_pos h, Real.cos_sq]; ring
  have even : j % 2 = 0 → s ^ 2 = Real.sin α ^ 2 := fun h => by rw [key, if_neg (by omega), Real.sin_sq_eq_half_sub]; ring
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  have lin : ∀ a : ℝ, ∀ x, HasDerivAt (fun x => a * x) a x := fun a x => by simpa using (hasDerivAt_id x).const_mul a
  obtain rfl | rfl | h3 : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  · have hf : fr 0 = 1 / 2 := by norm_num [fr]
    rw [hf] at hpr hpL fin ⊢
    have hp1 : p ≤ 0.491 := by linarith
    have hb := phase_between 0 hp0 (u := fun x => -1.96 * x + 20 / 3 * x ^ 3) (u' := fun x => -1.96 + 20 * x ^ 2) (l := fun x => -3.1 * x) (l' := fun _ => -3.1)
      (fun x => by
        have := (lin (-1.96) x).fun_add ((hasDerivAt_pow 3 x).const_mul (20 / 3))
        refine this.congr_deriv ?_; norm_num; ring) (lin _) (by norm_num) (by norm_num) fun x hx hxp => by
        rw [hcast, hf]; exact S_one_b hx (by linarith)
    simp only [← hφ] at hb
    have q1 : φ ≤ 0 := hb.2.trans (by nlinarith [mul_pos hp0 hp0])
    have q2 : p * 11.3525 ≤ p * L := mul_le_mul_of_nonneg_left hL hp0.le
    have a1 : 3.86 ≤ α := by rw [hα]; linarith [hb.1]
    have a2 : α ≤ 5.571 := by rw [hα]; linarith
    refine fin _ (even rfl) ?_
    have h4 : 1 / 2 ≤ Real.sin (α - Real.pi) := by
      have h5 : 1 / 2 ≤ Real.sin 0.7 := by have := Real.sin_gt_sub_cube (x := 0.7) (by norm_num); norm_num at this ⊢; linarith
      rcases le_total (α - Real.pi) (Real.pi / 2) with h | h
      · exact h5.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h (by linarith))
      · rw [← Real.sin_pi_sub]
        exact h5.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith))
    rw [Real.sin_sub_pi] at h4
    have := neg_le_abs (Real.sin α)
    linarith
  · have hf : fr 1 = 3 / 2 := by norm_num [fr]
    rw [hf] at hpr hpL fin ⊢
    have hp1 : p ≤ 0.164 := by linarith
    have hb := phase_between 1 hp0 (u := fun x => 3.7 * x) (u' := fun _ => 3.7) (l := fun x => 0 * x) (l' := fun _ => 0) (lin _) (lin _) (by norm_num) (by norm_num)
      fun x hx hxp => by rw [hcast, hf]; exact S_three_b hx (by linarith)
    simp only [← hφ, zero_mul] at hb
    have a1 : 1.7766 ≤ α := by rw [hα]; linarith [hb.1]
    have a2 : α ≤ 2.47 := by rw [hα]; linarith [hb.2]
    refine fin _ (odd rfl) ?_
    have h4 := Real.sin_gt_sub_cube (x := α - Real.pi / 2) (by linarith)
    rw [Real.sin_sub_pi_div_two] at h4
    have h5 : 0.2 ≤ (α - Real.pi / 2) - (α - Real.pi / 2) ^ 3 / 6 := by
      set x := α - Real.pi / 2
      have x1 : 0.2057 ≤ x := by simp only [x]; linarith
      have x2 : x ≤ 0.9 := by simp only [x]; linarith
      nlinarith [mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2), mul_nonneg (mul_nonneg (sub_nonneg.2 x1) (sub_nonneg.2 x2)) (by linarith : (0 : ℝ) ≤ x)]
    have := neg_le_abs (Real.cos α)
    linarith
  · have hfr : 5 / 2 ≤ fr j := by unfold fr; have : (2 : ℝ) ≤ j := by exact_mod_cast h3
                                  linarith
    have hp1 : p ≤ 0.2454 / fr j := by rw [le_div_iff₀ hr]; linarith
    have hS : ∀ x, 0 < x → x < p → 0 ≤ S (fr j) x ∧ S (fr j) x ≤ 2.6 * fr j := fun x hx hxp => by
      obtain ⟨k, hk | hk⟩ : ∃ k, j = 2 + 2 * k ∨ j = 3 + 2 * k := ⟨(j - 2) / 2, by omega⟩
      · exact (S_b hx k).1 _ (by rw [hk]; unfold fr; push_cast; ring) (hxp.le.trans hp1)
      · exact (S_b hx k).2 _ (by rw [hk]; unfold fr; push_cast; ring) (hxp.le.trans hp1)
    have hb := phase_between j hp0 (u := fun x => 2.6 * fr j * x) (u' := fun _ => 2.6 * fr j) (l := fun x => 0 * x) (l' := fun _ => 0) (lin _) (lin _) (by norm_num) (by norm_num)
      fun x hx hxp => by rw [hcast]; exact hS x hx hxp
    simp only [← hφ, zero_mul] at hb
    have b2 : φ ≤ 0.6381 := by nlinarith [hb.2]
    have b3 : 0 ≤ p * L := by positivity
    have a1 : 2.665 ≤ fr j * α := by rw [hα, mul_add]; linarith [mul_nonneg hr.le hb.1]
    have b4 : fr j * (p * L) ≤ 2.785 := by linarith
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · refine fin _ (even h) ?_
      have b5 : p * L ≤ 1.114 := by linarith [mul_nonneg (sub_nonneg.2 hfr) b3]
      have h4 := sin_low (x := α) (by rw [hα]; linarith [hb.1]) (by rw [hα]; linarith)
      have h5 := (mul_le_mul_of_nonneg_left h4 hr.le).trans (mul_le_mul_of_nonneg_left (le_abs_self (Real.sin α)) hr.le)
      linarith
    · refine fin _ (odd h) ?_
      have hfr' : 7 / 2 ≤ fr j := by
        unfold fr; have : (3 : ℝ) ≤ j := by exact_mod_cast (show 3 ≤ j by omega)
        linarith
      have b5 : p * L ≤ 0.7958 := by linarith [mul_nonneg (sub_nonneg.2 hfr') b3]
      have h4 := Real.one_sub_mul_le_cos (x := α) (by rw [hα]; linarith [hb.1]) (by rw [hα]; linarith)
      have h6 : 2 / Real.pi ≤ 0.6367 := by rw [div_le_iff₀ Real.pi_pos]; linarith
      have h7 : 0.08 ≤ Real.cos α := by
        refine le_trans ?_ h4
        have : α ≤ 1.434 := by rw [hα]; linarith
        have h0 : 0 ≤ α := by rw [hα]; linarith [hb.1]
        have h9 := mul_le_mul h6 this h0 (by norm_num)
        linarith
      have h8 := mul_le_mul hfr' (h7.trans (le_abs_self (Real.cos α))) (by norm_num) hr.le
      linarith

end LevelCrossing.ThirdAngle
