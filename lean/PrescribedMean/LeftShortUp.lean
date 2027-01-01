/-
The left end, part 42: the upper bound of the cost on short intervals.
-/
import PrescribedMean.LeftSmall
import PrescribedMean.LeftRep

namespace PrescribedMean.LeftShortUp

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftRange LeftSeq LeftSharp LeftCost LeftRep
open scoped ENNReal

variable {m n : ℕ}

theorem upper_aux (hmn : m ≤ n) : ∃ C, 0 ≤ C ∧ ∀ L δ, Par L δ → C * (sC m δ + sC n δ + 1) * Real.exp (-L) ≤ 1 / 2 →
    cost (leftGraph m (2 * n)) (Ioo 0 (Real.exp (-L))) ≤ ENNReal.ofReal (1 + C * (sC m δ + sC n δ + 1) * Real.exp (-L)) := by
  obtain ⟨C, hC, h⟩ := LeftSmall.mean_small hmn
  refine ⟨C, hC, fun L δ hL hβ => ?_⟩
  have q1 := sC_nonneg (m := m) hL.d0
  have q2 := sC_nonneg (m := n) hL.d0
  set β := C * (sC m δ + sC n δ + 1) * Real.exp (-L) with hβd
  have hβ0 : 0 ≤ β := by positivity
  set Y := Real.exp (-L) with hY
  have hK : Ioo (0 : ℝ) Y ⊆ Ioi 0 := fun _ hx => hx.1
  obtain ⟨E, e1, e2, e3⟩ := exists_ex measurableSet_Ioo hK
  obtain ⟨R, r1⟩ := exists_rs hK
  have hc : 0 < √(1 - β) := Real.sqrt_pos.2 (by linarith)
  have key : ∀ y : Rad (Ioo 0 Y), √(1 - β) * ‖y‖ ≤ ‖pz m (2 * n) (LeftMean.jm (E y))‖ := fun y => by
    set G := (rng m (2 * n)).starProjection (LeftMean.jm (E y)) with hG
    have hGm : G ∈ rng m (2 * n) := Submodule.starProjection_apply_mem _ _
    have g1 : ‖G‖ ^ 2 = inner ℝ (R (LeftMean.tm G)) y := by
      rw [e3 R r1, real_inner_comm, ← LeftMean.inner_jm, ← real_inner_self_eq_norm_sq]
      have : inner ℝ (LeftMean.jm (E y) - G) G = 0 := by
        have := Submodule.sub_starProjection_mem_orthogonal (K := rng m (2 * n)) (LeftMean.jm (E y))
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal _ _).1 this G hGm
      rw [inner_sub_left] at this
      linarith
    have g2 : ‖R (LeftMean.tm G)‖ ^ 2 ≤ β * ‖G‖ ^ 2 := by
      have hle : (volume.restrict (Ioo 0 Y) : Measure ℝ) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono hK le_rfl
      have e5 : ENNReal.ofReal (‖R (LeftMean.tm G)‖ ^ 2) ≤ ENNReal.ofReal (β * ‖G‖ ^ 2) := by
        rw [rad_sq, ofReal_integral_eq_lintegral_ofReal (rad_int _) (.of_forall fun _ => sq_nonneg _)]
        refine le_trans (lintegral_mono_ae ?_) (h L δ hL G hGm)
        filter_upwards [r1 (LeftMean.tm G), ae_mono hle (LeftMean.tm_ae G)] with s a1 a2
        rw [a1, a2]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_pow, Real.sq_sqrt Real.pi_pos.le]
        exact div_le_self (sq_nonneg _) (by linarith [Real.pi_gt_three])
      exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 e5
    have g3 : ‖G‖ ^ 2 ≤ β * ‖y‖ ^ 2 := by
      have a1 : ‖G‖ ^ 2 ≤ ‖R (LeftMean.tm G)‖ * ‖y‖ := by rw [g1]; exact real_inner_le_norm _ _
      rcases (sq_nonneg ‖G‖).eq_or_lt with h0 | h0
      · rw [← h0]; positivity
      have a2 : (‖G‖ ^ 2) ^ 2 ≤ (β * ‖y‖ ^ 2) * ‖G‖ ^ 2 := by
        calc _ ≤ (‖R (LeftMean.tm G)‖ * ‖y‖) ^ 2 := pow_le_pow_left₀ h0.le a1 2
          _ = ‖R (LeftMean.tm G)‖ ^ 2 * ‖y‖ ^ 2 := by ring
          _ ≤ β * ‖G‖ ^ 2 * ‖y‖ ^ 2 := mul_le_mul_of_nonneg_right g2 (sq_nonneg _)
          _ = _ := by ring
      rw [pow_two (‖G‖ ^ 2)] at a2
      exact le_of_mul_le_mul_right a2 h0
    refine abs_le_of_sq_le_sq' ?_ (norm_nonneg _) |>.2
    rw [pz_sq, mul_pow, Real.sq_sqrt (by linarith), e2]; linarith
  refine (cost_le measurableSet_Ioo hK e1 hc key).2.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_le_iff₀ hc]
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  have := mul_nonneg hβ0 (show 0 ≤ 1 - β - β ^ 2 by nlinarith)
  nlinarith

/-- The size of the correction. -/
noncomputable def ell (n : ℕ) (Y : ℝ) : ℝ := if n = 0 then Y else Y * |Real.log Y|

theorem ell_tendsto (n : ℕ) : Tendsto (ell n) (𝓝[>] 0) (𝓝 0) := by
  unfold ell
  split_ifs
  · exact tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  · have h : Tendsto (fun Y => |Y * Real.log Y|) (𝓝[>] 0) (𝓝 0) := by
      have := (Real.continuous_mul_log.abs.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
      simpa using this
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with Y hY
    rw [abs_mul, abs_of_pos (show 0 < Y from hY)]

/-- **The upper bound on short intervals.** -/
theorem upper (hmn : m ≤ n) : ∃ b > 0, ∀ᶠ Y in 𝓝[>] (0 : ℝ), cost (leftGraph m (2 * n)) (Ioo 0 Y) ≤ ENNReal.ofReal (1 + b * ell n Y) := by
  obtain ⟨C, hC, h⟩ := upper_aux hmn
  have hK := K0_nonneg
  set b := C * (6721 + 3072 * n ^ 2 * K0) + 1 with hb
  have hb0 : 0 < b := by positivity
  refine ⟨b, hb0, ?_⟩
  have h1 : ∀ᶠ Y in 𝓝[>] (0 : ℝ), b * ell n Y < 1 / 2 := by
    have := (ell_tendsto n).const_mul b
    rw [mul_zero] at this
    exact this.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [h1, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (Real.exp_pos (-1)))] with Y a1 a2 a3
  have hY : 0 < Y := a2
  have hL1 : 1 < -Real.log Y := by
    have := Real.log_lt_log hY a3
    rw [Real.log_exp] at this; linarith
  set L := -Real.log Y with hLd
  have hYe : Real.exp (-L) = Y := by rw [hLd, neg_neg, Real.exp_log hY]
  set δ := 1 / (4 * (1 + L)) with hδ
  have hpar : Par L δ := by
    refine ⟨by linarith, by positivity, ?_, ?_⟩
    · rw [hδ]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    · rw [hδ]
      have : 2 * (1 / (4 * (1 + L))) * L = L / (2 * (1 + L)) := by field_simp; ring
      rw [this, div_le_one (by positivity)]; linarith
  have hbd : C * (sC m δ + sC n δ + 1) * Real.exp (-L) ≤ b * ell n Y := by
    rw [hYe]
    have e0 : ∀ j : ℕ, sC j δ = 3360 + 768 * j ^ 2 * K0 * (1 + L) := fun j => by rw [sC, hδ]; field_simp; ring
    unfold ell
    split_ifs with hn
    · have hm : m = 0 := by omega
      rw [e0, e0, hn, hm]; push_cast
      refine mul_le_mul_of_nonneg_right ?_ hY.le
      rw [hb, hn]; push_cast; nlinarith
    · have hab : |Real.log Y| = L := by rw [hLd, abs_of_neg (by linarith)]
      rw [hab, e0, e0, mul_comm Y L, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hY.le
      have hm : (m : ℝ) ^ 2 ≤ n ^ 2 := by exact_mod_cast Nat.pow_le_pow_left hmn 2
      have t1 : 768 * (m : ℝ) ^ 2 * K0 * (1 + L) ≤ 768 * n ^ 2 * K0 * (2 * L) := by gcongr; linarith
      have t2 : 768 * (n : ℝ) ^ 2 * K0 * (1 + L) ≤ 768 * n ^ 2 * K0 * (2 * L) := by gcongr; linarith
      have t3 : 3360 + 768 * (m : ℝ) ^ 2 * K0 * (1 + L) + (3360 + 768 * n ^ 2 * K0 * (1 + L)) + 1 ≤ (6721 + 3072 * n ^ 2 * K0) * L := by nlinarith
      calc _ ≤ C * ((6721 + 3072 * n ^ 2 * K0) * L) := mul_le_mul_of_nonneg_left t3 hC
        _ ≤ _ := by rw [hb]; nlinarith
  have := h L δ hpar (hbd.trans a1.le)
  rw [hYe] at this hbd
  exact this.trans (ENNReal.ofReal_le_ofReal (by linarith))

end PrescribedMean.LeftShortUp
