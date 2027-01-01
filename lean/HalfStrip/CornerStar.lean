/-
The corner with two zero traces, part 11: the main estimate for one function. Let `h = g + κ W₀ I h` on `B = (0, ρ₀]²` with `g ∈ L²(B)`, and let
`W₀ I h` be `O((s t)^{a-1})` for some `a > 0`. Then `∫_B (s t)^{2/N} h² ≤ K N²` for all `N ≥ 8`.
-/
import HalfStrip.CornerDense

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal

theorem den_le {ε γ₁ γ₂ : ℝ} (hε : 0 ≤ ε) {p : ℝ × ℝ} (hp : p ∈ quad) : den (wt ε γ₁ γ₂) p ≤ (p.1 * p.2) ^ (1 - 2 * γ₂) := by
  have h12 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
  rw [den, Real.rpow_sub h12, Real.rpow_one, mul_comm, div_eq_mul_inv, wt]
  gcongr
  exact le_add_of_nonneg_right (by positivity)

theorem den_le' {ε γ₁ γ₂ : ℝ} (hε : 0 < ε) {p : ℝ × ℝ} (hp : p ∈ quad) : den (wt ε γ₁ γ₂) p ≤ ε⁻¹ * (p.1 * p.2) ^ (1 - 2 * γ₁) := by
  have h12 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
  rw [den, Real.rpow_sub h12, Real.rpow_one, mul_comm, div_eq_mul_inv, wt, mul_left_comm, ← mul_inv]
  gcongr
  exact le_add_of_nonneg_left (by positivity)

theorem den_zero {γ₁ γ₂ : ℝ} {p : ℝ × ℝ} (hp : p ∈ quad) : den (wt 0 γ₁ γ₂) p = (p.1 * p.2) ^ (1 - 2 * γ₂) := by
  have h12 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
  rw [den, Real.rpow_sub h12, Real.rpow_one, mul_comm, div_eq_mul_inv, wt, zero_mul, add_zero]

/-- The function that dominates outside a box is integrable. -/
theorem lintegral_tail_lt_top : ∫⁻ p in quad, ENNReal.ofReal (((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) < ⊤ := by
  have h1 : IntegrableOn (fun x : ℝ => (x + 1) ^ (-(3 / 2) : ℝ)) (Ioi 0) := integrableOn_add_rpow_Ioi_of_lt (by norm_num) (by norm_num)
  have h2 : Integrable (fun p : ℝ × ℝ => (p.1 + 1) ^ (-(3 / 2) : ℝ) * (p.2 + 1) ^ (-(3 / 2) : ℝ)) (volume.restrict quad) := by
    have : volume.restrict quad = (volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioi (0 : ℝ))) := by rw [Measure.prod_restrict]; rfl
    rw [this]; exact h1.mul_prod h1
  refine (setLIntegral_congr_fun measurableSet_quad fun p hp => ?_).trans_lt h2.lintegral_lt_top
  have h3 : (0 : ℝ) < p.1 := hp.1
  have h4 : (0 : ℝ) < p.2 := hp.2
  rw [Real.mul_rpow (by positivity) (by positivity), add_comm 1 p.1, add_comm 1 p.2]

theorem tail_point {ρ e : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (he : 0 ≤ e) (he1 : e ≤ 1 / 2) {p : ℝ × ℝ} (hp : p ∈ quad) (hpB : p ∉ box ρ ρ) :
    (p.1 * p.2) ^ e * cw p ^ 2 ≤ (2 / ρ) ^ 4 * ((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ) := by
  have h1 : (0 : ℝ) < p.1 := hp.1
  have h2 : (0 : ℝ) < p.2 := hp.2
  have h12 := mul_pos h1 h2
  set R := √(p.1 ^ 2 + p.2 ^ 2) with hR
  have hR2 : R ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
  have hR0 : 0 < R := Real.sqrt_pos.2 (by positivity)
  have a1 : p.1 ≤ R := Real.le_sqrt_of_sq_le (by nlinarith)
  have a2 : p.2 ≤ R := Real.le_sqrt_of_sq_le (by nlinarith)
  have a3 : ρ ≤ R := by
    by_contra h
    exact hpB ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  have a4 : 1 + R ≤ 2 / ρ * R := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hρ]; nlinarith
  have b1 : p.1 * p.2 ≤ R ^ 2 := by rw [hR2]; nlinarith [sq_nonneg (p.1 - p.2)]
  have b2 : (p.1 * p.2) ^ e ≤ 1 + R := by
    rcases le_total (p.1 * p.2) 1 with h | h
    · exact (Real.rpow_le_one h12.le h he).trans (by linarith)
    · calc (p.1 * p.2) ^ e ≤ (p.1 * p.2) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le h he1
        _ ≤ (R ^ 2) ^ (1 / 2 : ℝ) := by gcongr
        _ = R := by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hR0.le]
        _ ≤ _ := by linarith
  have b3 : cw p ^ 2 ≤ 1 / R ^ 4 := by
    have : cw p = p.1 * p.2 / R ^ 4 := by rw [cw, ← hR2]; ring
    rw [this, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (p.1 * p.2) ^ 2 * R ^ 4 ≤ (R ^ 2) ^ 2 * R ^ 4 := by gcongr
      _ = _ := by ring
  have b4 : ((1 + p.1) * (1 + p.2)) ^ (3 / 2 : ℝ) ≤ (2 / ρ * R) ^ 3 := by
    calc ((1 + p.1) * (1 + p.2)) ^ (3 / 2 : ℝ) ≤ ((2 / ρ * R) ^ 2) ^ (3 / 2 : ℝ) := by
          refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
          rw [sq]; exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
      _ = _ := by
          rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
  calc _ ≤ (2 / ρ * R) * (1 / R ^ 4) * (2 / ρ * R) ^ 3 := by gcongr; exact b2.trans a4
    _ = _ := by field_simp

theorem aC_le {m : ℕ} {γ₁ N : ℝ} (hN : 8 ≤ N) :
    aC m γ₁ (1 / 2 - 1 / N) ≤ (2 + 2 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2 * (1 / γ₁ ^ 4 + 4 * m)) * N ^ 2 := by
  have hN2 : 1 ≤ N ^ 2 := by nlinarith
  have e : 4 / (1 / 2 - (1 / 2 - 1 / N)) ^ 2 = 4 * N ^ 2 := by
    have : N ≠ 0 := by linarith
    field_simp; norm_num
  rw [aC, e]
  have h1 : 1 / γ₁ ^ 4 + m * (4 * N ^ 2) ≤ (1 / γ₁ ^ 4 + 4 * m) * N ^ 2 := by
    have : 0 ≤ 1 / γ₁ ^ 4 := by positivity
    nlinarith
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2)
  linarith

/-- **The main estimate** `(*)`. -/
theorem star (m : ℕ) {ρ a C : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (ha : 0 < a) {h g F : ℝ × ℝ → ℝ} (hi : IntegrableOn h (box ρ ρ))
    (hF : ∀ p ∈ box ρ ρ, F p = dprim h p) (hg : MemLp g 2 (volume.restrict (box ρ ρ)))
    (he : ∀ᵐ p ∂volume.restrict (box ρ ρ), h p = g p + (4 * (m : ℝ) ^ 2 - 1) * (cw p * F p))
    (hd : ∀ p ∈ box ρ ρ, |cw p * F p| ≤ C * (p.1 * p.2) ^ (a - 1)) :
    ∃ γ₁, 0 < γ₁ ∧ γ₁ ≤ 1 / 8 ∧ ∃ K, 0 ≤ K ∧ ∀ N, 8 ≤ N →
      ∫⁻ p in quad, ENNReal.ofReal (den (wt 0 γ₁ (1 / 2 - 1 / N)) p * (box ρ ρ).indicator h p ^ 2) ≤ ENNReal.ofReal (K * N ^ 2) := by
  set B := box ρ ρ with hB
  have hBm : MeasurableSet B := measurableSet_box _ _
  have hBq : B ⊆ quad := box_subset_quad _ _
  have hp1 : ∀ p ∈ B, p.1 * p.2 ≤ 1 := fun p hp => by nlinarith [hp.1.1, hp.1.2, hp.2.1, hp.2.2]
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  set γ₁ : ℝ := min a (1 / 4) / 2 with hγ
  have hγ0 : 0 < γ₁ := by have : 0 < min a (1 / 4) := lt_min ha (by norm_num); positivity
  have hγ1 : γ₁ ≤ 1 / 8 := by have := min_le_right a (1 / 4); linarith
  have hγa : γ₁ < a := by have := min_le_left a (1 / 4); linarith
  set hh := B.indicator h with hhd
  have mh : AEStronglyMeasurable hh (volume.restrict quad) := by
    rw [hhd, aestronglyMeasurable_indicator_iff hBm, Measure.restrict_restrict hBm, inter_eq_self_of_subset_left hBq]
    exact hi.aestronglyMeasurable
  set M := ∫ q in B, |h q| with hM
  have hhi : ∀ p, |dprim hh p| ≤ M := fun p => by
    refine abs_integral_le_integral_abs.trans ?_
    have h1 : Integrable fun q => |hh q| := ((integrable_indicator_iff hBm).2 hi).abs
    refine (setIntegral_le_integral h1 (.of_forall fun _ => abs_nonneg _)).trans_eq ?_
    rw [hM, ← integral_indicator hBm]
    refine integral_congr_ae (.of_forall fun q => ?_)
    by_cases hq : q ∈ B
    · simp only [hhd, indicator_of_mem hq]
    · simp only [hhd, indicator_of_notMem hq, abs_zero]
  have hdF : ∀ p ∈ B, dprim hh p = F p := fun p hp => by
    rw [hF p hp]
    exact setIntegral_congr_fun (measurableSet_box _ _) fun q hq => indicator_of_mem (box_subset hp hq) h
  have hgi : Integrable (fun p => g p ^ 2) (volume.restrict B) := hg.integrable_sq
  set R1 : ℝ≥0∞ := ∫⁻ p in B, ENNReal.ofReal (g p ^ 2) with hR1
  have hR1' : R1 < ⊤ := hgi.lintegral_lt_top
  set R2 : ℝ≥0∞ := ENNReal.ofReal (κ ^ 2 * M ^ 2 * (2 / ρ) ^ 4) * ∫⁻ p in quad, ENNReal.ofReal (((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) with hR2
  have hR2' : R2 < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top lintegral_tail_lt_top
  -- the right side
  have hright : ∀ ε γ₂ : ℝ, 0 ≤ ε → 1 / 4 ≤ γ₂ → γ₂ < 1 / 2 →
      ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * (hh p - κ * (cw p * dprim hh p)) ^ 2) ≤ R1 + R2 := by
    intro ε γ₂ hε h1 h2
    rw [← lintegral_inter_add_sdiff _ quad hBm, inter_eq_self_of_subset_right hBq]
    refine add_le_add ?_ ?_
    · refine lintegral_mono_ae ?_
      filter_upwards [he, ae_restrict_mem hBm] with p h3 h4
      refine ENNReal.ofReal_le_ofReal ?_
      have e1 : hh p - κ * (cw p * dprim hh p) = g p := by rw [hdF p h4, hhd, indicator_of_mem h4, h3]; ring
      rw [e1]
      refine mul_le_of_le_one_left (sq_nonneg _) ((den_le hε (hBq h4)).trans (Real.rpow_le_one ?_ ?_ (by linarith)))
      · exact (mul_pos h4.1.1 h4.2.1).le
      · exact hp1 p h4
    · rw [hR2, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (setLIntegral_mono' (measurableSet_quad.diff hBm) fun p hp => ?_).trans (lintegral_mono_set sdiff_subset)
      have h12 : 0 < p.1 * p.2 := mul_pos hp.1.1 hp.1.2
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hhd, indicator_of_notMem hp.2, zero_sub, neg_sq, mul_pow, mul_pow]
      have h3 := den_le (γ₁ := γ₁) (γ₂ := γ₂) hε hp.1
      have h4 := tail_point hρ hρ1 (e := 1 - 2 * γ₂) (by linarith) (by linarith) hp.1 hp.2
      have h5 : dprim hh p ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hhi p) 2
      calc _ ≤ (p.1 * p.2) ^ (1 - 2 * γ₂) * (κ ^ 2 * (cw p ^ 2 * M ^ 2)) := by gcongr
        _ = κ ^ 2 * M ^ 2 * ((p.1 * p.2) ^ (1 - 2 * γ₂) * cw p ^ 2) := by ring
        _ ≤ κ ^ 2 * M ^ 2 * ((2 / ρ) ^ 4 * ((1 + p.1) * (1 + p.2)) ^ (-(3 / 2) : ℝ)) := by gcongr
        _ = _ := by ring
  -- the left side is finite
  have hleft : ∀ ε γ₂ : ℝ, 0 < ε → ∫⁻ p in quad, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * hh p ^ 2) < ⊤ := by
    intro ε γ₂ hε
    have i1 : Integrable (fun p => ε⁻¹ * (2 * g p ^ 2 + 2 * κ ^ 2 * C ^ 2 * (p.1 * p.2) ^ (2 * a - 1 - 2 * γ₁))) (volume.restrict B) :=
      ((hgi.const_mul 2).add ((integrableOn_rpow_mul (a := 2 * a - 1 - 2 * γ₁) (by linarith) ρ ρ).const_mul _)).const_mul _
    rw [← lintegral_inter_add_sdiff _ quad hBm, inter_eq_self_of_subset_right hBq]
    have z : ∫⁻ p in quad \ B, ENNReal.ofReal (den (wt ε γ₁ γ₂) p * hh p ^ 2) = 0 := by
      rw [setLIntegral_congr_fun (g := fun _ => 0) (measurableSet_quad.diff hBm) fun p hp => ?_, lintegral_zero]
      simp only [hhd, indicator_of_notMem hp.2]; simp
    rw [z, add_zero]
    refine (lintegral_mono_ae ?_).trans_lt i1.lintegral_lt_top
    filter_upwards [he, ae_restrict_mem hBm] with p h3 h4
    have h12 : 0 < p.1 * p.2 := mul_pos h4.1.1 h4.2.1
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hhd, indicator_of_mem h4, h3]
    have e1 : (κ * (cw p * F p)) ^ 2 ≤ κ ^ 2 * (C ^ 2 * (p.1 * p.2) ^ (2 * a - 2)) := by
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
      have : (p.1 * p.2) ^ (2 * a - 2) = ((p.1 * p.2) ^ (a - 1)) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h12.le]; ring_nf
      rw [this, ← mul_pow, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hd p h4) 2
    have e2 : (p.1 * p.2) ^ (1 - 2 * γ₁) * (p.1 * p.2) ^ (2 * a - 2) = (p.1 * p.2) ^ (2 * a - 1 - 2 * γ₁) := by
      rw [← Real.rpow_add h12]; ring_nf
    have e3 : (p.1 * p.2) ^ (1 - 2 * γ₁) ≤ 1 :=
      Real.rpow_le_one h12.le (hp1 p h4) (by linarith)
    calc _ ≤ ε⁻¹ * (p.1 * p.2) ^ (1 - 2 * γ₁) * (2 * g p ^ 2 + 2 * (κ ^ 2 * (C ^ 2 * (p.1 * p.2) ^ (2 * a - 2)))) := by
          refine mul_le_mul (den_le' hε (hBq h4)) ?_ (sq_nonneg _) (by positivity)
          linarith [add_sq_le (a := g p) (b := κ * (cw p * F p))]
      _ = ε⁻¹ * ((p.1 * p.2) ^ (1 - 2 * γ₁) * (2 * g p ^ 2) + 2 * κ ^ 2 * C ^ 2 * ((p.1 * p.2) ^ (1 - 2 * γ₁) * (p.1 * p.2) ^ (2 * a - 2))) := by ring
      _ ≤ _ := by
          rw [e2]
          exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_of_le_one_left (by positivity) e3) le_rfl) (by positivity)
  set A := 2 + 2 * ((m : ℝ) ^ 2 - 1 / 4) ^ 2 * (1 / γ₁ ^ 4 + 4 * m) with hA
  have hA0 : 0 ≤ A := by positivity
  refine ⟨γ₁, hγ0, hγ1, A * (R1 + R2).toReal, by positivity, fun N hN => ?_⟩
  have hN0 : 0 < N := by linarith
  have hN1 : 1 / N ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) hN
  have hN2 : 0 < 1 / N := by positivity
  set γ₂ := 1 / 2 - 1 / N with hγ2
  have hε : ∀ n : ℕ, (0 : ℝ) < 1 / ((n : ℝ) + 1) := fun n => by positivity
  have hbd : ∀ n : ℕ, ∫⁻ p in quad, ENNReal.ofReal (den (wt (1 / ((n : ℝ) + 1)) γ₁ γ₂) p * hh p ^ 2) ≤ ENNReal.ofReal (A * (R1 + R2).toReal * N ^ 2) := fun n => by
    refine (apriori m (hε n) hγ0 (by linarith) (by linarith) mh (hleft _ _ (hε n))).trans ?_
    calc _ ≤ ENNReal.ofReal (A * N ^ 2) * (R1 + R2) := by
          gcongr
          · exact aC_le hN
          · exact hright _ _ (hε n).le (by linarith) (by linarith)
      _ = _ := by
          rw [← ENNReal.ofReal_toReal (ENNReal.add_lt_top.2 ⟨hR1', hR2'⟩).ne, ← ENNReal.ofReal_mul (by positivity), ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          congr 1; ring
  have hmh := mh.aemeasurable
  calc _ = ∫⁻ p in quad, liminf (fun n : ℕ => ENNReal.ofReal (den (wt (1 / ((n : ℝ) + 1)) γ₁ γ₂) p * hh p ^ 2)) atTop := by
        refine setLIntegral_congr_fun measurableSet_quad fun p hp => ?_
        have h12 : 0 < p.1 * p.2 := mul_pos hp.1 hp.2
        have t1 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have t2 : Tendsto (fun n : ℕ => den (wt (1 / ((n : ℝ) + 1)) γ₁ γ₂) p * hh p ^ 2) atTop (𝓝 (den (wt 0 γ₁ γ₂) p * hh p ^ 2)) := by
          unfold den wt
          refine ((Tendsto.inv₀ (tendsto_const_nhds.add (t1.mul_const _)) ?_).mul_const _).mul_const _
          have : 0 < (p.1 * p.2) ^ (2 * γ₂) := by positivity
          simpa using this.ne'
        exact ((ENNReal.tendsto_ofReal t2).liminf_eq).symm
    _ ≤ liminf (fun n : ℕ => ∫⁻ p in quad, ENNReal.ofReal (den (wt (1 / ((n : ℝ) + 1)) γ₁ γ₂) p * hh p ^ 2)) atTop := by
        refine lintegral_liminf_le' fun n => ?_
        have := (wt_isWt2 (hε n).le hγ0 (by linarith : γ₁ ≤ γ₂) (by linarith)).meas_den
        fun_prop
    _ ≤ _ := liminf_le_of_frequently_le' (Frequently.of_forall hbd)

end HalfStrip.Corner
