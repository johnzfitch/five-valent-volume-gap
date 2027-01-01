/-
The left end, part 43: the lower bound of the cost from a pair with a large mean, and the pair for `n = 0`.
-/
import PrescribedMean.LeftShortUp

namespace PrescribedMean.LeftTrial

open MeasureTheory Set Filter Topology HalfStrip HalfStrip.Corner LeftDom LeftRange LeftSol LeftSeq LeftNorm LeftCost LeftRep LeftBack LeftFlip
open scoped ENNReal ContDiff

variable {m n : ℕ}

theorem lower_of {G : H} (hG : G ∈ rng m (2 * n)) {Y : ℝ} {a : ℝ} (ha : 0 < a) (ha1 : a ≤ 1 / 2) (hG0 : 0 < ‖G‖)
    (h : Real.pi * a * ‖G‖ ^ 2 ≤ ∫ s in Ioo 0 Y, mn G s ^ 2) : ENNReal.ofReal (1 + a / 2) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) := by
  have hpi := Real.pi_pos
  have hK : Ioo (0 : ℝ) Y ⊆ Ioi 0 := fun _ hx => hx.1
  obtain ⟨E, e1, e2, e3⟩ := exists_ex measurableSet_Ioo hK
  obtain ⟨R, r1⟩ := exists_rs hK
  set w := R (LeftMean.tm G) with hw
  have h1 : a * ‖G‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    have hle : (volume.restrict (Ioo 0 Y) : Measure ℝ) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono hK le_rfl
    have e : ‖w‖ ^ 2 = (∫ s in Ioo 0 Y, mn G s ^ 2) / Real.pi := by
      rw [rad_sq, ← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [r1 (LeftMean.tm G), ae_mono hle (LeftMean.tm_ae G)] with s a1 a2
      rw [hw, a1, a2, div_pow, Real.sq_sqrt hpi.le]; rfl
    rw [e, le_div_iff₀ hpi]; linarith
  have hw0 : 0 < ‖w‖ := by
    refine (norm_nonneg w).lt_of_ne fun h0 => ?_
    rw [← h0] at h1
    have : 0 < a * ‖G‖ ^ 2 := by positivity
    norm_num at h1; linarith
  have hr : 0 < √(1 - a) := Real.sqrt_pos.2 (by linarith)
  set y := ‖w‖⁻¹ • w with hy
  have hy1 : ‖y‖ = 1 := by rw [hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw0.ne']
  have h2 : ‖pz m (2 * n) (LeftMean.jm (E y))‖ ≤ √(1 - a) := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [pz_sq, e2, hy1]
    have g1 : ‖w‖ = inner ℝ (LeftMean.jm (E y)) G := by
      rw [LeftMean.inner_jm, real_inner_comm, ← e3 R r1, hy, inner_smul_right, real_inner_self_eq_norm_sq, pow_two, inv_mul_cancel_left₀ hw0.ne']
    have g2 : inner ℝ (LeftMean.jm (E y)) G = inner ℝ ((rng m (2 * n)).starProjection (LeftMean.jm (E y))) G := by
      have := Submodule.sub_starProjection_mem_orthogonal (K := rng m (2 * n)) (LeftMean.jm (E y))
      have h0 := (Submodule.mem_orthogonal _ _).1 this G hG
      rw [real_inner_comm, inner_sub_left] at h0; linarith
    have g3 : ‖w‖ ≤ ‖(rng m (2 * n)).starProjection (LeftMean.jm (E y))‖ * ‖G‖ := by rw [g1, g2]; exact real_inner_le_norm _ _
    have g4 := pow_le_pow_left₀ hw0.le g3 2
    rw [mul_pow] at g4
    have g5 := le_of_mul_le_mul_right (h1.trans g4) (by positivity)
    linarith
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) (le_cost measurableSet_Ioo hK e1 hy1 hr h2)
  rw [le_div_iff₀ hr]
  refine abs_le_of_sq_le_sq' ?_ zero_le_one |>.2
  rw [mul_pow, Real.sq_sqrt (by linarith)]
  nlinarith [mul_nonneg ha.le (sq_nonneg a)]

/-- The lower bound from a pair. -/
theorem trial_low {F g : ℝ × ℝ → ℝ} (hS : Sol m (2 * n) F g) {Y u v c B : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv : v ≤ Y) (hc : 0 < c) (hB : 0 < B)
    (hmean : ∀ s ∈ Ioo u v, c ≤ |mn (fun p => V m n p * F p) s|) (hg : ∫ p in strip, g p ^ 2 ≤ B) (hsm : c ^ 2 * (v - u) / (Real.pi * B) ≤ 1 / 2) :
    ENNReal.ofReal (1 + c ^ 2 * (v - u) / (2 * Real.pi * B)) ≤ cost (leftGraph m (2 * n)) (Ioo 0 Y) := by
  have hpi := Real.pi_pos
  have hSG := hS.1.img
  set G : H := hSG.toLp g with hG
  have hGr : G ∈ rng m (2 * n) := LeftApri.Sol.img_mem (Or.inl (ev2 n)) hS
  have hGn : ‖G‖ ^ 2 ≤ B := by rw [hG, LeftHom.norm_toLp_sq]; exact hg
  have hmG : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), mn G s = mn (fun p => V m n p * F p) s := by
    filter_upwards [mn_congr hSG.coeFn_toLp, mn_img (ev2 n) hS] with s a1 a2
    rw [a1, a2, hf2]
  have hint : IntegrableOn (fun s => mn G s ^ 2) (Ioo 0 Y) := by
    have h1 := (rad_int (LeftMean.tm G)).const_mul Real.pi
    refine IntegrableOn.mono_set (t := Ioi 0) (h1.congr ?_) fun _ hx => hx.1
    filter_upwards [LeftMean.tm_ae G] with s a1
    rw [a1, div_pow, Real.sq_sqrt hpi.le, mul_div_cancel₀ _ hpi.ne']; rfl
  have hlow : c ^ 2 * (v - u) ≤ ∫ s in Ioo 0 Y, mn G s ^ 2 := by
    have hsub : Ioo u v ⊆ Ioo 0 Y := Ioo_subset_Ioo hu hv
    refine le_trans ?_ (setIntegral_mono_set hint (.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hsub))
    have e : c ^ 2 * (v - u) = ∫ _ in Ioo u v, c ^ 2 := by
      rw [setIntegral_const, measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith), smul_eq_mul, mul_comm]
    rw [e]
    refine integral_mono_ae (integrableOn_const (by simp)) (hint.mono_set hsub) ?_
    have hs2 : Ioo u v ⊆ Ioi 0 := fun x hx => hu.trans_lt hx.1
    filter_upwards [ae_mono (Measure.restrict_mono hs2 le_rfl) hmG, ae_restrict_mem measurableSet_Ioo] with s a1 a2
    rw [a1, ← sq_abs (mn _ s)]; exact pow_le_pow_left₀ hc.le (hmean s a2) 2
  have hG0 : 0 < ‖G‖ := by
    refine (norm_nonneg G).lt_of_ne fun h0 => ?_
    have h1 : G = 0 := norm_eq_zero.1 h0.symm
    have h2 : ∫ s in Ioo 0 Y, mn G s ^ 2 = 0 := by
      have h3 : LeftMean.tm G = 0 := by rw [h1, map_zero]
      refine integral_eq_zero_of_ae ?_
      have hle : (volume.restrict (Ioo 0 Y) : Measure ℝ) ≤ volume.restrict (Ioi 0) := Measure.restrict_mono (fun _ hx => hx.1) le_rfl
      filter_upwards [ae_mono hle (LeftMean.tm_ae G), ae_mono hle (Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi (0 : ℝ))))] with s a1 a2
      rw [h3, a2] at a1
      have h4 : mn G s = 0 := by
        have := a1.symm
        rw [Pi.zero_apply, div_eq_zero_iff] at this
        exact this.resolve_right (Real.sqrt_pos.2 hpi).ne'
      simp [h4]
    have : 0 < c ^ 2 * (v - u) := mul_pos (by positivity) (by linarith)
    linarith
  have hd : 0 < v - u := by linarith
  have := lower_of (m := m) (n := n) hGr (Y := Y) (a := c ^ 2 * (v - u) / (Real.pi * B)) (by positivity) hsm hG0 (by
    refine le_trans ?_ hlow
    have : Real.pi * (c ^ 2 * (v - u) / (Real.pi * B)) * ‖G‖ ^ 2 = c ^ 2 * (v - u) * (‖G‖ ^ 2 / B) := by field_simp
    rw [this]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one hB).2 hGn))
  refine le_trans (le_of_eq ?_) this
  congr 2; field_simp

end PrescribedMean.LeftTrial
