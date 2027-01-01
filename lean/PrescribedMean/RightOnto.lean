/-
The right end, part 20: the approximate solutions behind `right_interior`.
-/
import PrescribedMean.RightInterior

namespace PrescribedMean.Right

open MeasureTheory Set Filter Topology
open scoped ContDiff ENNReal

variable {σ : ℝ} {k : ℕ}

set_option maxHeartbeats 1000000 in
/-- The approximate solution for a continuous mean `φ` that vanishes for `s ≥ b₁`. -/
theorem approx_cont (hσ : |σ| = 1) {a b₁ : ℝ} (hab : a < b₁) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ φ : ℝ → ℝ, Continuous φ → MemLp φ 2 volume → (∀ s, b₁ ≤ s → φ s = 0) →
    ∃ g : ℝ → ℝ, Continuous g ∧ MemLp (ZZ σ k g 0) 2 μc ∧ ∫ p, ZZ σ k g 0 p ^ 2 ∂μc ≤ C ^ 2 * ∫ s, φ s ^ 2 ∧
      ∀ s ∈ Icc a b₁, |φ s - mn σ k g 0 (xx s) / √Real.pi| ≤ ε * √(∫ s, φ s ^ 2) := by
  set c := xx b₁ with hc
  have hc0 : 0 < c := xx_pos _
  set X₁ := xx a with hX₁
  set X := xx (a - 1) with hX
  have h1 : c < X₁ := xx_strict hab
  have h2 : X₁ < X := xx_strict (by linarith)
  have hX0 : 0 < X := by linarith
  set X' := (X₁ + X) / 2 with hX'
  -- the cut-off
  obtain ⟨χ₀, -, hχ₀, hχ1, hχ0, hχb, -⟩ := exists_cut
  have hδ : 0 < (X - X₁) / 4 := by linarith
  let χ : ℝ → ℝ := fun y => χ₀ ((y - (X₁ + (X - X₁) / 4)) / ((X - X₁) / 4))
  have hχ : ContDiff ℝ ∞ χ := hχ₀.comp ((contDiff_id.sub contDiff_const).div_const _)
  have χ1 : ∀ y ≤ X₁ + (X - X₁) / 4, χ y = 1 := fun y hy => hχ1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have χ0 : ∀ y, X' ≤ y → χ y = 0 := fun y hy => hχ0 _ (by rw [le_div_iff₀ hδ]; linarith)
  -- the constants
  have hwp : Continuous fun q : ℝ × ℝ => (co σ k (max q.1 c))⁻¹ * pp σ k √(2 * q.1) (q.1 - q.2) :=
    ((continuous_wt hσ hc0).comp continuous_fst).mul ((continuous_pp σ k).comp (by fun_prop : Continuous fun q : ℝ × ℝ => (√(2 * q.1), q.1 - q.2)))
  have h0I : (0 : ℝ) ∈ Icc 0 X := ⟨le_rfl, hX0.le⟩
  obtain ⟨P, hP⟩ := ((isCompact_Icc (a := 0) (b := X)).prod (isCompact_Icc (a := 0) (b := X))).exists_bound_of_continuousOn hwp.continuousOn
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP (0, 0) ⟨h0I, h0I⟩)
  obtain ⟨W, hW⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn (continuous_wt (k := k) hσ hc0).continuousOn
  have hW0 : 0 ≤ W := (norm_nonneg _).trans (hW 0 h0I)
  obtain ⟨A, hA⟩ := (isCompact_Icc (a := 0) (b := X)).exists_bound_of_continuousOn (continuous_co σ k).continuousOn
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0 h0I)
  obtain ⟨C₁, hC₁, hcut⟩ := cut_bound hX0.le (MM k) χ hχ
  obtain ⟨C₂, hC₂, hZb⟩ := ZZ_bound (k := k) hσ hc0 (show c < X' by linarith) (show X' < X by linarith)
  set W' := W * √Real.pi with hW'
  have hW'0 : 0 ≤ W' := by positivity
  set B := uu (a - 1) ^ 2 * W' * √(b₁ - (a - 1)) with hB
  have hB0 : 0 ≤ B := by positivity
  -- the number of steps
  obtain ⟨n, hn⟩ : ∃ n : ℕ, A * (P * B * ((P * X) ^ n / n.factorial)) ≤ ε := by
    have ht : Tendsto (fun n : ℕ => A * (P * B * ((P * X) ^ n / n.factorial))) atTop (𝓝 (A * (P * B * 0))) :=
      ((FloorSemiring.tendsto_pow_div_factorial_atTop _).const_mul _).const_mul _
    rw [mul_zero, mul_zero] at ht
    exact (ht.eventually_le_const hε).exists
  set R := ∑ j ∈ Finset.range n, (P * X) ^ j / j.factorial with hR
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun j _ => by positivity
  set m := MM k - 1 with hm
  have hmM : MM k = m + 1 := by simp only [hm, MM]; omega
  set G₁ := (1 + X * (P * R)) * B with hG₁
  have hG₁0 : 0 ≤ G₁ := by positivity
  set Q₁ := X ^ m * G₁ + (1 + X * C₁) * G₁ with hQ₁
  have hQ₁0 : 0 ≤ Q₁ := by positivity
  set L₁ := (P * R * B + C₁ * G₁) * X + Q₁ with hL₁
  have hL₁0 : 0 ≤ L₁ := by positivity
  set r := ∫ s, (Iic b₁).indicator (fun s => (xx s)⁻¹) s ^ 2 with hr
  have hr0 : 0 ≤ r := integral_nonneg fun s => sq_nonneg _
  refine ⟨√(2 * (C₂ * (W' + 1)) ^ 2 * Real.pi * (1 + L₁ ^ 2 * r)), Real.sqrt_nonneg _, fun φ hφ hφ2 hφ0 => ?_⟩
  set N := √(∫ s, φ s ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hNs : N ^ 2 = ∫ s, φ s ^ 2 := Real.sq_sqrt (integral_nonneg fun s => sq_nonneg _)
  -- the function of `x`
  let H : ℝ → ℝ := fun x => √Real.pi * φ (-(Real.log (8 * max x c) / 2))
  have hHc : Continuous H := by
    refine continuous_const.mul (hφ.comp (Continuous.neg (Continuous.div_const (Continuous.log (by fun_prop) fun x => ?_) _)))
    have := le_max_right x c
    have : 0 < max x c := by linarith
    positivity
  have hHx : ∀ s, c ≤ xx s → H (xx s) = √Real.pi * φ s := fun s hs => by
    simp only [H]
    rw [max_eq_left hs, xx_eq, show 8 * (Real.exp (-2 * s) / 8) = Real.exp (-2 * s) by ring, Real.log_exp]
    congr 2; ring
  let φ₀ : ℝ → ℝ := fun x => (co σ k (max x c))⁻¹ * H x
  have hφ₀c : Continuous φ₀ := (continuous_wt hσ hc0).mul hHc
  have hφ₀z : ∀ y ∈ Iic c, φ₀ y = 0 := fun y hy => by
    have e : H y = H (xx b₁) := by simp only [H]; rw [max_eq_right hy, ← hc, max_self]
    simp only [φ₀]
    rw [e, hHx b₁ le_rfl, hφ0 b₁ le_rfl]; ring
  have hφ₀b : ∀ s ∈ Icc (a - 1) b₁, |φ₀ (xx s)| ≤ W' * |φ s| := fun s hs => by
    have hx : c ≤ xx s := xx_anti hs.2
    simp only [φ₀]
    rw [abs_mul, hHx s hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hW', mul_assoc]
    gcongr
    exact hW _ ⟨(xx_pos s).le, xx_anti hs.1⟩
  have hL : ∫ y in (0 : ℝ)..X, |φ₀ y| ≤ B * N := int_xx_le hφ₀c hφ hφ2 (by linarith) hW'0 hφ₀z hφ₀b
  -- the steps
  have h0c : (0 : ℝ) ∈ Iic c := hc0.le
  have hφ₁ : ∀ x ∈ Icc 0 X, |stp σ k c 0 φ₀ x| ≤ P * (B * N) := fun x hx => by
    rw [stp, ← intervalIntegral.integral_const_mul]
    calc _ ≤ ∫ y in (0 : ℝ)..x, |(co σ k (max x c))⁻¹ * (pp σ k √(2 * x) (x - y) * φ₀ y)| := intervalIntegral.abs_integral_le_integral_abs hx.1
      _ ≤ ∫ y in (0 : ℝ)..x, P * |φ₀ y| := by
          refine intervalIntegral.integral_mono_on hx.1 ((continuous_const.mul (((continuous_pp σ k).comp (by fun_prop : Continuous fun y : ℝ => (√(2 * x), x - y))).mul hφ₀c)).abs.intervalIntegrable _ _)
            ((hφ₀c.abs.const_mul P).intervalIntegrable _ _) fun y hy => ?_
          rw [← mul_assoc, abs_mul]
          gcongr
          exact hP (x, y) ⟨hx, hy.1, hy.2.trans hx.2⟩
      _ = P * ∫ y in (0 : ℝ)..x, |φ₀ y| := intervalIntegral.integral_const_mul _ _
      _ ≤ P * ∫ y in (0 : ℝ)..X, |φ₀ y| := by
          gcongr
          exact intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2 (Eventually.of_forall fun _ => abs_nonneg _) (hφ₀c.abs.intervalIntegrable _ _)
      _ ≤ _ := by gcongr
  have hst : ∀ j, ∀ x ∈ Icc 0 X, |(stp σ k c 0)^[j + 1] φ₀ x| ≤ P * (B * N) * ((P * X) ^ j / j.factorial) := fun j x hx => by
    rw [Function.iterate_succ_apply]
    refine (stpn_le (σ := σ) (k := k) (c := c) (e := 0) (I := Icc 0 X) ordConnected_Icc h0I hP0 (by positivity) (fun x hx y hy => hP (x, y) ⟨hx, hy⟩) hφ₁ j x hx).trans ?_
    rw [sub_zero, abs_of_nonneg hx.1]
    have := hx.1; have := hx.2
    gcongr
  set G := neu σ k c 0 φ₀ (n + 1) with hG
  have hGc : Continuous G := continuous_neu hσ hc0 hφ₀c _
  have hGz : ∀ y ∈ Iic c, G y = 0 := neu_zero ordConnected_Iic h0c hφ₀z _
  have hGb : ∀ x ∈ Icc 0 X, |G x| ≤ |φ₀ x| + P * R * B * N := fun x hx => by
    rw [hG, neu, Finset.sum_range_succ']
    refine (abs_add_le _ _).trans ?_
    rw [add_comm]
    refine add_le_add le_rfl ((Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hst j x hx).trans (le_of_eq ?_)))
    rw [← Finset.mul_sum]; ring
  have hGi : ∫ y in (0 : ℝ)..X, |G y| ≤ G₁ * N := by
    calc _ ≤ ∫ y in (0 : ℝ)..X, (|φ₀ y| + P * R * B * N) := intervalIntegral.integral_mono_on hX0.le (hGc.abs.intervalIntegrable _ _)
          ((hφ₀c.abs.add continuous_const).intervalIntegrable _ _) hGb
      _ = (∫ y in (0 : ℝ)..X, |φ₀ y|) + X * (P * R * B * N) := by
          rw [intervalIntegral.integral_add (hφ₀c.abs.intervalIntegrable _ _) intervalIntegrable_const]; simp; ring
      _ ≤ B * N + X * (P * R * B * N) := by gcongr
      _ = _ := by rw [hG₁]; ring
  have hGi0 : 0 ≤ ∫ y in (0 : ℝ)..X, |G y| := intervalIntegral.integral_nonneg hX0.le fun _ _ => abs_nonneg _
  -- the source
  let γ : ℝ → ℝ := fun y => χ y * (pr 0)^[MM k] G y
  have hγ : ContDiff ℝ (MM k) γ := (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hGc _)
  have g1 : ∀ y ≤ c, γ y = 0 := fun y hy => by simp only [γ]; rw [prM_zero ordConnected_Iic h0c hGz _ y hy, mul_zero]
  have g2 : ∀ y, X' ≤ y → γ y = 0 := fun y hy => by simp only [γ]; rw [χ0 y hy, zero_mul]
  set g := iteratedDeriv (MM k) γ with hg
  have hgc : Continuous g := hγ.continuous_iteratedDeriv _ le_rfl
  obtain ⟨z1, z2⟩ := iter_zero_of g1 g2 (MM k)
  have hgG : ∀ y ≤ X₁, g y = G y := fun y hy => iter_eq hGc _ (by filter_upwards [Iio_mem_nhds (show y < X₁ + (X - X₁) / 4 by linarith)] with z hz using χ1 z (le_of_lt hz))
  have hgb : ∀ y ∈ Icc 0 X, |g y| ≤ |G y| + C₁ * (G₁ * N) := fun y hy => by
    have h3 := (hcut G hGc y hy).trans (mul_le_mul_of_nonneg_left hGi hC₁)
    have h4 : |χ y * G y| ≤ |G y| := by rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hχb _)
    have h5 := abs_sub_abs_le_abs_sub (g y) (χ y * G y)
    linarith
  have q1 : ∀ y ∈ Icc 0 X, |γ y| ≤ Q₁ * N := fun y hy => by
    have h3 := prM_bound hX0.le m G hGc y hy
    rw [← hmM] at h3
    have h4 : |γ y| ≤ X ^ m * (G₁ * N) := by
      simp only [γ]; rw [abs_mul]
      calc _ ≤ 1 * (X ^ m * ∫ x in (0 : ℝ)..X, |G x|) := mul_le_mul (hχb _) h3 (abs_nonneg _) zero_le_one
        _ ≤ _ := by rw [one_mul]; gcongr
    have h5 : 0 ≤ (1 + X * C₁) * G₁ * N := by positivity
    rw [hQ₁]; linarith
  have q2 : ∫ y in (0 : ℝ)..X, |g y| ≤ Q₁ * N := by
    calc _ ≤ ∫ y in (0 : ℝ)..X, (|G y| + C₁ * (G₁ * N)) := intervalIntegral.integral_mono_on hX0.le (hgc.abs.intervalIntegrable _ _)
          ((hGc.abs.add continuous_const).intervalIntegrable _ _) hgb
      _ = (∫ y in (0 : ℝ)..X, |G y|) + X * (C₁ * (G₁ * N)) := by
          rw [intervalIntegral.integral_add (hGc.abs.intervalIntegrable _ _) intervalIntegrable_const]; simp; ring
      _ ≤ G₁ * N + X * (C₁ * (G₁ * N)) := by gcongr
      _ ≤ _ := by have : 0 ≤ X ^ m * G₁ * N := by positivity
                  rw [hQ₁]; linarith
  have hZ := hZb γ (Q₁ * N) hγ g1 g2 q1 q2
  refine ⟨g, hgc, ZZ_memLp hσ hc0 hγ g1 g2, ?_, fun s hs => ?_⟩
  · -- the norm
    have hmaj : ∀ p : ℝ × ℝ, |ZZ σ k g 0 p| ≤ C₂ * (W' + 1) * (|φ p.1| + L₁ * N * (Iic b₁).indicator (fun s => (xx s)⁻¹) p.1) := by
      intro p
      by_cases hp : p.1 ≤ b₁
      · rw [indicator_of_mem (show p.1 ∈ Iic b₁ from hp)]
        have hx := xx_pos p.1
        have h6 : |g (xx p.1)| ≤ W' * |φ p.1| + (P * R * B + C₁ * G₁) * X * N * (xx p.1)⁻¹ := by
          have h9 : 0 ≤ (P * R * B + C₁ * G₁) * N := by positivity
          by_cases hpX : xx p.1 ≤ X
          · have h7 := hgb _ ⟨hx.le, hpX⟩
            have h8 := hGb _ ⟨hx.le, hpX⟩
            have h10 := hφ₀b p.1 ⟨le_of_xx hpX, hp⟩
            have h11 : (P * R * B + C₁ * G₁) * N ≤ (P * R * B + C₁ * G₁) * X * N * (xx p.1)⁻¹ := by
              rw [← div_eq_mul_inv, le_div_iff₀ hx]
              calc _ ≤ (P * R * B + C₁ * G₁) * N * X := by gcongr
                _ = _ := by ring
            linarith
          · have h7 : g (xx p.1) = 0 := z2 _ (by linarith [not_le.1 hpX])
            rw [h7, abs_zero]; positivity
        refine (hZ p).trans ?_
        have hinv : 0 < (xx p.1)⁻¹ := inv_pos.2 hx
        have h12 : 0 ≤ |φ p.1| := abs_nonneg _
        have h13 : 0 ≤ L₁ * N * (xx p.1)⁻¹ := by positivity
        calc _ ≤ C₂ * (W' * |φ p.1| + (P * R * B + C₁ * G₁) * X * N * (xx p.1)⁻¹ + Q₁ * N / xx p.1) := by gcongr
          _ = C₂ * (W' * |φ p.1| + L₁ * N * (xx p.1)⁻¹) := by rw [hL₁]; ring
          _ ≤ C₂ * ((W' + 1) * (|φ p.1| + L₁ * N * (xx p.1)⁻¹)) := by
              gcongr
              nlinarith [mul_nonneg hW'0 h13]
          _ = _ := by ring
      · rw [ZZ_zero z1 (xx_strict (not_le.1 hp)), abs_zero]
        have : 0 ≤ (Iic b₁).indicator (fun s => (xx s)⁻¹) p.1 := indicator_nonneg (fun s _ => (inv_pos.2 (xx_pos s)).le) _
        positivity
    refine (int_sq_le hφ2 hmaj).trans (le_of_eq ?_)
    rw [Real.sq_sqrt (by positivity), ← hr, ← hNs]; ring
  · -- the mean
    have hx1 : xx s ≤ X₁ := xx_anti hs.1
    have hx2 : c ≤ xx s := xx_anti hs.2
    have hxI : xx s ∈ Icc 0 X := ⟨(xx_pos s).le, hx1.trans h2.le⟩
    have e3 : mn σ k g 0 (xx s) = mn σ k G 0 (xx s) := by
      rw [mn, mn, hgG _ hx1]; congr 1
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [uIcc_of_le hxI.1] at hy
      rw [hgG y (hy.2.trans hx1)]
    have h4 : co σ k (xx s) * φ₀ (xx s) = √Real.pi * φ s := by
      have := co_ne (k := k) hσ hc0 (xx s)
      simp only [φ₀]; rw [hHx s hx2, ← mul_assoc]
      rw [max_eq_left hx2] at this ⊢
      rw [mul_inv_cancel₀ this, one_mul]
    have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    have e5 : φ s - mn σ k g 0 (xx s) / √Real.pi = 1 / √Real.pi * (co σ k (xx s) * (stp σ k c 0)^[n + 1] φ₀ (xx s)) := by
      rw [e3, hG, mn_neu hσ hc0 hφ₀c _ hx2, h4]; field_simp; ring
    rw [e5, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 1 / √Real.pi)]
    calc _ ≤ 1 * (A * (P * (B * N) * ((P * X) ^ n / n.factorial))) := by
          gcongr
          exacts [inv_sqrt_pi_le, hA _ hxI, hst n _ hxI]
      _ = A * (P * B * ((P * X) ^ n / n.factorial)) * N := by ring
      _ ≤ ε * N := by gcongr

end PrescribedMean.Right
