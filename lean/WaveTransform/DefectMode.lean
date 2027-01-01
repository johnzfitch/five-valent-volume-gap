/-
The defect of the mean map, part 5: the right end. The zero mode near the lift of `f`, with the error `C sup |∫ W f|`.
-/
import WaveTransform.DefectRight

namespace WaveTransform.Defect

open MeasureTheory Set Filter Topology PrescribedMean PrescribedMean.Right
open scoped ContDiff

variable {σ : ℝ} {k : ℕ}

/-- The weight. -/
noncomputable def ww (σ : ℝ) (k : ℕ) (s : ℝ) : ℝ := uu s ^ 2 * √Real.pi * (co σ k (xx s))⁻¹

theorem co_xx_ne (hσ : |σ| = 1) (s : ℝ) : co σ k (xx s) ≠ 0 := by
  have := co_ne (k := k) hσ (xx_pos s) (xx s); rwa [max_self] at this

theorem continuous_ww (hσ : |σ| = 1) : Continuous (ww σ k) :=
  ((continuous_uu.pow 2).mul continuous_const).mul (((continuous_co σ k).comp continuous_xx).inv₀ fun s => co_xx_ne hσ s)

/-- The source of a function `f` of `s`, as a function of `x`. -/
theorem exists_source_x (hσ : |σ| = 1) {b₁ : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (h1 : ∀ s, b₁ ≤ s → f s = 0) {S : ℝ} (hS : ∀ s, |∫ r in s..b₁, ww σ k r * f r| ≤ S) :
    ∃ G : ℝ → ℝ, Continuous G ∧ (∀ y ≤ xx b₁, G y = 0) ∧ (∀ s, (-σ * uu s / 2) ^ k * G (xx s) = f s / √Real.pi) ∧ ∀ y, |pr 0 G y| ≤ S := by
  set c := xx b₁ with hc
  have hc0 : 0 < c := xx_pos _
  have hsp : √Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  let H : ℝ → ℝ := fun x => f (-(Real.log (8 * max x c) / 2))
  have hHc : Continuous H := by
    refine hf.comp (Continuous.neg (Continuous.div_const (Continuous.log (by fun_prop) fun x => ?_) _))
    have := le_max_right x c
    have : 0 < max x c := by linarith
    positivity
  have hHx : ∀ s, c ≤ xx s → H (xx s) = f s := fun s hs => by
    simp only [H]
    rw [max_eq_left hs, xx_eq, show 8 * (Real.exp (-2 * s) / 8) = Real.exp (-2 * s) by ring, Real.log_exp]
    congr 1; ring
  let G : ℝ → ℝ := fun x => (co σ k (max x c))⁻¹ * (√Real.pi * H x)
  have hG : Continuous G := (continuous_wt hσ hc0).mul (continuous_const.mul hHc)
  have hGz : ∀ y ≤ c, G y = 0 := fun y hy => by
    have e : H y = H (xx b₁) := by simp only [H]; rw [max_eq_right hy, ← hc, max_self]
    simp only [G]
    rw [e, hHx b₁ le_rfl, h1 b₁ le_rfl]; ring
  have hGx : ∀ s, c ≤ xx s → G (xx s) = (co σ k (xx s))⁻¹ * (√Real.pi * f s) := fun s hs => by simp only [G]; rw [hHx s hs, max_eq_left hs]
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS b₁)
  have hz : ∀ y ≤ c, pr 0 G y = 0 := fun y hy => prM_zero (I := Iic c) ordConnected_Iic (show (0 : ℝ) ∈ Iic c from hc0.le) hGz 1 y hy
  refine ⟨G, hG, hGz, fun s => ?_, fun y => ?_⟩
  · by_cases hs : c ≤ xx s
    · rw [hGx s hs]
      have h2 := co_xx_ne (k := k) hσ s
      have h3 : co σ k (xx s) = Real.pi * (-σ * uu s / 2) ^ k := by rw [co, sqrt_xx]
      rw [h3] at h2 ⊢
      have h4 : (-σ * uu s / 2) ^ k ≠ 0 := right_ne_zero_of_mul h2
      have h0 : √Real.pi * √Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      rw [mul_inv, eq_div_iff hsp]
      calc _ = ((-σ * uu s / 2) ^ k * ((-σ * uu s / 2) ^ k)⁻¹) * (Real.pi⁻¹ * (√Real.pi * √Real.pi)) * f s := by ring
        _ = _ := by rw [mul_inv_cancel₀ h4, h0, inv_mul_cancel₀ Real.pi_ne_zero]; ring
    · have : b₁ ≤ s := by by_contra h; exact hs (xx_anti (not_le.1 h).le)
      rw [hGz _ (not_le.1 hs).le, h1 s this]; simp
  · by_cases hy : y ≤ c
    · rw [hz y hy, abs_zero]; exact hS0
    · obtain ⟨s, rfl⟩ := exists_xx (hc0.trans (not_le.1 hy))
      have hsb : s ≤ b₁ := le_of_xx (not_le.1 hy).le
      have e1 : pr 0 G (xx s) = ∫ y in c..xx s, G y := by
        have := intervalIntegral.integral_add_adjacent_intervals (hG.intervalIntegrable (μ := volume) 0 c) (hG.intervalIntegrable c (xx s))
        have h2 := hz c le_rfl
        rw [pr] at h2 ⊢
        rw [← this, h2, zero_add]
      have hu : Continuous fun s => -uu s ^ 2 := (continuous_uu.pow 2).neg
      have e2 := intervalIntegral.integral_comp_mul_deriv (a := b₁) (b := s) (f := xx) (f' := fun s => -uu s ^ 2) (g := G) (fun s _ => xx_deriv s) hu.continuousOn hG
      rw [e1, ← e2, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
      refine le_trans (le_of_eq ?_) (hS s)
      congr 1
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [uIcc_of_le hsb] at hr
      simp only [Function.comp, ww]
      rw [hGx r (xx_anti hr.2)]; ring

set_option maxHeartbeats 1000000 in
/-- The zero mode near a lift. -/
theorem exists_near (hσ : |σ| = 1) {a₀ b₁ : ℝ} (hab : a₀ < b₁) : ∃ C, 0 ≤ C ∧ ∀ (f : ℝ → ℝ) (S : ℝ), Continuous f → (∀ s ≤ a₀, f s = 0) → (∀ s, b₁ ≤ s → f s = 0) →
    (∀ s, |∫ r in s..b₁, ww σ k r * f r| ≤ S) →
    ∃ g : ℝ → ℝ, Continuous g ∧ MemLp (ZZ σ k g 0) 2 μc ∧ ∀ p : ℝ × ℝ, |f p.1 / √Real.pi - ZZ σ k g 0 p| ≤ C * (|(0 : ℝ)| + S * (Iic b₁).indicator (fun s => (xx s)⁻¹) p.1) := by
  set c := xx b₁ with hc
  have hc0 : 0 < c := xx_pos _
  set X₁ := xx a₀ with hX₁
  set X := xx (a₀ - 1) with hX
  have h1 : c < X₁ := xx_strict hab
  have h2 : X₁ < X := xx_strict (by linarith)
  have hX0 : 0 < X := by linarith
  set X' := (X₁ + X) / 2 with hX'
  obtain ⟨χ₀, -, hχ₀, hχ1, hχ0, hχb, -⟩ := exists_cut
  have hδ : 0 < (X - X₁) / 4 := by linarith
  let χ : ℝ → ℝ := fun y => χ₀ ((y - (X₁ + (X - X₁) / 4)) / ((X - X₁) / 4))
  have hχ : ContDiff ℝ ∞ χ := hχ₀.comp ((contDiff_id.sub contDiff_const).div_const _)
  have χ1 : ∀ y ≤ X₁, χ y = 1 := fun y hy => hχ1 _ (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  have χ0 : ∀ y, X' ≤ y → χ y = 0 := fun y hy => hχ0 _ (by rw [le_div_iff₀ hδ]; linarith)
  set U := uu (a₀ - 1) with hU
  have hU0 : 0 < U := uu_pos _
  obtain ⟨C₁, hC₁, hc1⟩ := cut_bound hX0.le (3 * k + 1) χ hχ
  obtain ⟨C₂, hC₂, hc2⟩ := cut_bound' hX0.le (MM k) χ hχ
  obtain ⟨C₃, hC₃, hc3⟩ := near_bound σ k hX0.le hU0.le
  obtain ⟨E, hE, hK⟩ := KK_bound (k := k) hσ hX0.le
  have hMM : MM k = (3 * k + 1) + 1 := by simp only [MM]; ring
  refine ⟨((1 + U) ^ k * C₂ + C₃ * (C₁ * X + 1)) * X + E * (X ^ (3 * k) * X) * X, by positivity, fun f S hf hf0 hf1 hS => ?_⟩
  obtain ⟨G, hG, hGz, hGf, hGS⟩ := exists_source_x hσ hf hf1 hS
  have hS0 : 0 ≤ S := (abs_nonneg _).trans (hS b₁)
  let γ : ℝ → ℝ := fun y => χ y * (pr 0)^[MM k] G y
  have hγ : ContDiff ℝ (MM k) γ := (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hG _)
  have g1 : ∀ y ≤ c, γ y = 0 := fun y hy => by simp only [γ]; rw [prM_zero ordConnected_Iic (show (0 : ℝ) ∈ Iic c from hc0.le) hGz _ y hy, mul_zero]
  have g2 : ∀ y, X' ≤ y → γ y = 0 := fun y hy => by simp only [γ]; rw [χ0 y hy, zero_mul]
  have hgc : Continuous (iteratedDeriv (MM k) γ) := hγ.continuous_iteratedDeriv _ le_rfl
  obtain ⟨z1, z2⟩ := iter_zero_of g1 g2 (MM k)
  have hP : ∫ x in (0 : ℝ)..X, |pr 0 G x| ≤ X * S := by
    calc _ ≤ ∫ x in (0 : ℝ)..X, S := intervalIntegral.integral_mono_on hX0.le ((continuous_pr hG).abs.intervalIntegrable _ _) intervalIntegrable_const fun y _ => hGS y
      _ = X * S := by simp
  have eγ : γ = fun y => χ y * (pr 0)^[3 * k + 1] (pr 0 G) y := by funext y; simp only [γ]; rw [hMM, Function.iterate_succ_apply]
  -- the bounds of the source
  have q1 : ∀ y ∈ Icc 0 X, |γ y| ≤ X ^ (3 * k) * X * S := fun y hy => by
    rw [eγ]
    simp only; rw [abs_mul]
    calc _ ≤ 1 * (X ^ (3 * k) * ∫ x in (0 : ℝ)..X, |pr 0 G x|) := mul_le_mul (hχb _) (prM_bound hX0.le _ _ (continuous_pr hG) y hy) (abs_nonneg _) zero_le_one
      _ ≤ 1 * (X ^ (3 * k) * (X * S)) := by gcongr
      _ = _ := by ring
  have q2 : ∀ y ∈ Icc 0 X, |iteratedDeriv (3 * k + 1) γ y| ≤ (C₁ * X + 1) * S := fun y hy => by
    have b1 := hc1 (pr 0 G) (continuous_pr hG) y hy
    rw [← eγ] at b1
    have b2 : |χ y * pr 0 G y| ≤ 1 * S := by rw [abs_mul]; exact mul_le_mul (hχb _) (hGS y) (abs_nonneg _) zero_le_one
    have b3 := abs_sub_abs_le_abs_sub (iteratedDeriv (3 * k + 1) γ y) (χ y * pr 0 G y)
    have b4 : C₁ * ∫ x in (0 : ℝ)..X, |pr 0 G x| ≤ C₁ * (X * S) := by gcongr
    linarith
  have q3 : ∀ y, HasDerivAt (iteratedDeriv (3 * k + 1) γ) (iteratedDeriv (MM k) γ y) y := fun y => by
    have : Differentiable ℝ (iteratedDeriv (3 * k + 1) γ) := hγ.differentiable_iteratedDeriv _ (by rw [hMM]; exact_mod_cast Nat.lt_succ_self _)
    rw [hMM, show iteratedDeriv (3 * k + 1 + 1) γ = deriv (iteratedDeriv (3 * k + 1) γ) from iteratedDeriv_succ]; exact (this y).hasDerivAt
  have q4 : iteratedDeriv (3 * k + 1) γ 0 = 0 := iter_zero _ (by filter_upwards [Iio_mem_nhds hc0] with y hy using g1 y (le_of_lt hy))
  refine ⟨iteratedDeriv (MM k) γ, hgc, ZZ_memLp hσ hc0 hγ g1 g2, fun p => ?_⟩
  rw [abs_zero, zero_add]
  have hx := xx_pos p.1
  have hv : -Real.cos p.2 ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_cos_neg_le p.2)
  by_cases hp : p.1 ≤ b₁
  · rw [indicator_of_mem (show p.1 ∈ Iic b₁ from hp)]
    have hinv : 0 < (xx p.1)⁻¹ := inv_pos.2 hx
    by_cases hpX : a₀ - 1 ≤ p.1
    · -- near
      have hxX : xx p.1 ≤ X := xx_anti hpX
      have huU : uu p.1 ≤ U := by rw [hU]; unfold uu; have := Real.exp_le_exp.2 (show -p.1 ≤ -(a₀ - 1) by linarith); linarith
      have b1 := hc2 G S hG (fun y _ => hGS y) (xx p.1) ⟨hx.le, hxX⟩
      have b2 := hc3 _ _ _ q3 hgc q4 q2 (uu p.1) ⟨(uu_pos _).le, huU⟩ _ hv (xx p.1) ⟨hx.le, hxX⟩
      have b3 : f p.1 / √Real.pi = (-σ * uu p.1 / 2) ^ k * (χ (xx p.1) * G (xx p.1)) := by
        by_cases ha : p.1 ≤ a₀
        · have := hGf p.1
          rw [hf0 _ ha, zero_div] at this ⊢
          rw [mul_left_comm, this, mul_zero]
        · rw [χ1 _ (xx_anti (not_le.1 ha).le), one_mul, hGf]
      have b4 : |(-σ * uu p.1 / 2) ^ k| ≤ (1 + U) ^ k := by
        rw [abs_pow]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ k
        rw [abs_div, abs_mul, abs_neg, hσ, abs_of_pos (uu_pos _), abs_two]; linarith [uu_pos p.1]
      have b5 : |f p.1 / √Real.pi - ZZ σ k (iteratedDeriv (MM k) γ) 0 p| ≤ ((1 + U) ^ k * C₂ + C₃ * (C₁ * X + 1)) * S := by
        have e : f p.1 / √Real.pi - ZZ σ k (iteratedDeriv (MM k) γ) 0 p = (∫ y in (0 : ℝ)..xx p.1, TT σ 1 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * iteratedDeriv (MM k) γ y) -
            (-σ * uu p.1 / 2) ^ k * (iteratedDeriv (MM k) γ (xx p.1) - χ (xx p.1) * G (xx p.1)) := by rw [b3, ZZ]; ring
        rw [e]
        refine (abs_sub _ _).trans ?_
        rw [abs_mul]
        have b6 : |(-σ * uu p.1 / 2) ^ k| * |iteratedDeriv (MM k) γ (xx p.1) - χ (xx p.1) * G (xx p.1)| ≤ (1 + U) ^ k * (C₂ * S) :=
          mul_le_mul b4 b1 (abs_nonneg _) (by positivity)
        linarith
      have b7 : 1 ≤ X * (xx p.1)⁻¹ := by rw [← div_eq_mul_inv, le_div_iff₀ hx]; linarith
      have b8 : 0 ≤ ((1 + U) ^ k * C₂ + C₃ * (C₁ * X + 1)) * S := by positivity
      have b9 : 0 ≤ E * (X ^ (3 * k) * X) * X * (S * (xx p.1)⁻¹) := by positivity
      nlinarith [mul_le_mul_of_nonneg_left b7 b8]
    · -- far
      have hxX : X < xx p.1 := xx_strict (not_le.1 hpX)
      have b1 : f p.1 / √Real.pi - ZZ σ k (iteratedDeriv (MM k) γ) 0 p = (-1) ^ MM k * ∫ y in (0 : ℝ)..X, KK σ k (1 + (MM k : ℤ)) p y * γ y := by
        have e1 := ibp (σ := σ) (a := 0) (b := xx p.1) (by filter_upwards [Iio_mem_nhds hc0] with y hy using g1 y (le_of_lt hy))
          (by filter_upwards [Ioi_mem_nhds (show X' < xx p.1 by linarith)] with y hy using g2 y (le_of_lt hy)) k (uu p.1) (-Real.cos p.2) (xx p.1) (MM k) 1 hγ
        have hKc : Continuous fun y => KK σ k (1 + (MM k : ℤ)) p y * γ y := ((continuous_KK _).comp (by fun_prop : Continuous fun y : ℝ => (p, y))).mul hγ.continuous
        have e2 : ∫ y in (0 : ℝ)..xx p.1, KK σ k (1 + (MM k : ℤ)) p y * γ y = ∫ y in (0 : ℝ)..X, KK σ k (1 + (MM k : ℤ)) p y * γ y := by
          rw [← intervalIntegral.integral_add_adjacent_intervals (hKc.intervalIntegrable 0 X) (hKc.intervalIntegrable X (xx p.1)),
            intervalIntegral.integral_congr (a := X) (g := fun _ => 0) fun y hy => ?_, intervalIntegral.integral_zero, add_zero]
          rw [uIcc_of_le hxX.le] at hy
          simp only; rw [g2 y (by linarith [hy.1]), mul_zero]
        rw [← e2, hf0 _ (by linarith [not_le.1 hpX]), ZZ, z2 _ (by linarith), e1]; simp only [KK]; ring
      rw [b1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have b2 : |∫ y in (0 : ℝ)..X, KK σ k (1 + (MM k : ℤ)) p y * γ y| ≤ E * (xx p.1)⁻¹ * (X ^ (3 * k) * X * S) * |X - 0| := by
        rw [← Real.norm_eq_abs]
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
        rw [uIoc_of_le hX0.le] at hy
        rw [norm_mul]
        exact mul_le_mul (hK _ p y le_rfl (by rw [abs_of_pos hy.1]; exact hy.2)) (q1 y ⟨hy.1.le, hy.2⟩) (norm_nonneg _) (by positivity)
      rw [sub_zero, abs_of_pos hX0] at b2
      have b3 : 0 ≤ ((1 + U) ^ k * C₂ + C₃ * (C₁ * X + 1)) * X * (S * (xx p.1)⁻¹) := by positivity
      linarith
  · rw [indicator_of_notMem (show p.1 ∉ Iic b₁ from hp), ZZ_zero z1 (xx_strict (not_le.1 hp)), hf1 _ (not_le.1 hp).le]; simp

end WaveTransform.Defect
