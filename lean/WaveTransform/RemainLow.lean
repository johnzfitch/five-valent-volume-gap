/-
Theorem 8.1, right end, part 2: a solution is changed for `s < s₂` to a zero mode, by a cut of the primitive of order `M = 3k + 2` of its source. The change is bounded by the functions `P i g`,
`M ≤ i ≤ 2M`, on `s ≥ s₁`, with a weight `u²` beyond `s₂`.
-/
import WaveTransform.RemainTower

namespace WaveTransform.RLow

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.Right RTow
open scoped ContDiff

variable {σ : ℝ} {k : ℕ}

theorem pr_iter {g : ℝ → ℝ} (hg : Continuous g) (m : ℕ) (y : ℝ) : HasDerivAt ((pr 0)^[m + 1] g) ((pr 0)^[m] g y) y := by
  rw [Function.iterate_succ_apply']; exact pr_deriv (continuous_prM hg m) y

/-- The derivatives of a cut primitive. -/
theorem leibniz (a b : ℝ) (j : ℕ) : ∀ χ : ℝ → ℝ, ContDiff ℝ ∞ χ → ∃ C, 0 ≤ C ∧ ∀ (m : ℕ), j ≤ m → ∀ {g : ℝ → ℝ}, Continuous g → ∀ {x S : ℝ}, x ∈ Icc a b → (∀ i ≤ m, |(pr 0)^[i] g x| ≤ S) →
    |iteratedDeriv j (fun y => χ y * (pr 0)^[m] g y) x| ≤ C * S := by
  induction j with
  | zero =>
    intro χ hχ
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hχ.continuous.continuousOn
    refine ⟨|C|, abs_nonneg _, fun m _ g _ x S hx h => ?_⟩
    rw [iteratedDeriv_zero, abs_mul]
    exact mul_le_mul ((hC x hx).trans (le_abs_self C)) (h m le_rfl) (abs_nonneg _) (abs_nonneg _)
  | succ j ih =>
    intro χ hχ
    have hd : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
    obtain ⟨C, hC, hc⟩ := ih χ hχ
    obtain ⟨D, hD, hd'⟩ := ih (deriv χ) hd
    refine ⟨D + C, by positivity, fun m hm g hg x S hx h => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e : deriv (fun y => χ y * (pr 0)^[m + 1] g y) = (fun y => deriv χ y * (pr 0)^[m + 1] g y) + fun y => χ y * (pr 0)^[m] g y := by
      funext y
      exact (((hχ.differentiable (by simp)) y).hasDerivAt.mul (pr_iter hg m y)).deriv
    have s1 : ContDiff ℝ j (fun y => deriv χ y * (pr 0)^[m + 1] g y) := (hd.of_le (by exact_mod_cast le_top)).mul ((contDiff_prM hg (m + 1)).of_le (by exact_mod_cast (by omega : j ≤ m + 1)))
    have s2 : ContDiff ℝ j (fun y => χ y * (pr 0)^[m] g y) := (hχ.of_le (by exact_mod_cast le_top)).mul ((contDiff_prM hg m).of_le (by exact_mod_cast (by omega : j ≤ m)))
    rw [iteratedDeriv_succ', e, iteratedDeriv_add s1.contDiffAt s2.contDiffAt, add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hd' (m + 1) (by omega) hg hx h) (hc m (by omega) hg hx fun i hi => h i (by omega)))

/-- Integration by parts, `M` times, with the terms at the upper end. -/
theorem parts {φ : ℝ → ℝ} (h0 : ∀ᶠ y in 𝓝 (0 : ℝ), φ y = 0) (u v x : ℝ) (M : ℕ) : ∀ ν : ℤ, ContDiff ℝ M φ →
    ∫ y in (0 : ℝ)..x, TT σ ν 0 k u v (x - y) * iteratedDeriv M φ y =
      (∑ j ∈ Finset.range M, (-1) ^ j * TT σ (ν + j) 0 k u v 0 * iteratedDeriv (M - 1 - j) φ x) + (-1) ^ M * ∫ y in (0 : ℝ)..x, TT σ (ν + M) 0 k u v (x - y) * φ y := by
  induction M with
  | zero => intro ν _; simp
  | succ M ih =>
    intro ν hφ
    have h1 : ∀ y, HasDerivAt (fun y => TT σ ν 0 k u v (x - y)) (TT σ (ν + 1) 0 k u v (x - y)) y := fun y => by
      have := (TT_xi (σ := σ) k ν 0 u v (x - y)).comp y ((hasDerivAt_id y).const_sub x)
      exact this.congr_deriv (by ring)
    have hφ' : ContDiff ℝ M φ := hφ.of_le (by exact_mod_cast Nat.le_succ M)
    have h2 : ∀ y, HasDerivAt (iteratedDeriv M φ) (iteratedDeriv (M + 1) φ y) y := fun y => by
      rw [iteratedDeriv_succ]
      exact (hφ.differentiable_iteratedDeriv M (by exact_mod_cast Nat.lt_succ_self M) y).hasDerivAt
    rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul (fun y _ => h1 y) (fun y _ => h2 y) ((ker σ _ _ _ u v x).intervalIntegrable _ _)
      ((hφ.continuous_iteratedDeriv (M + 1) le_rfl).intervalIntegrable _ _), iter_zero M h0, ih (ν + 1) hφ', Finset.sum_range_succ', pow_succ]
    push_cast
    rw [show ν + 1 + (M : ℤ) = ν + (M + 1) by ring]
    have e : ∀ j ∈ Finset.range M, (-1 : ℝ) ^ (j + 1) * TT σ (ν + (j + 1)) 0 k u v 0 * iteratedDeriv (M - (j + 1)) φ x = -((-1) ^ j * TT σ (ν + 1 + j) 0 k u v 0 * iteratedDeriv (M - 1 - j) φ x) := fun j _ => by
      rw [show M - (j + 1) = M - 1 - j by omega, show ν + ((j : ℤ) + 1) = ν + 1 + j by ring, pow_succ]; ring
    rw [Finset.sum_congr rfl e, Finset.sum_neg_distrib]
    simp only [sub_self, add_zero, Nat.add_sub_cancel, Nat.sub_zero, pow_zero, one_mul]
    ring

/-- The decay of the kernel. -/
theorem kern (hσ : |σ| = 1) (k : ℕ) {X : ℝ} (hX : 0 ≤ X) : ∃ D, 0 ≤ D ∧ ∀ s v y : ℝ, |v| ≤ 1 → 0 ≤ y → y ≤ xx s → y ≤ X → |TT σ (1 + (MM k : ℕ)) 0 k (uu s) v (xx s - y)| ≤ D * (xx s)⁻¹ := by
  obtain ⟨D, hD, hd⟩ := TT_bound hσ (k + 1) k (le_refl (0 : ℝ))
  refine ⟨D * (2 ^ k * (1 + X) ^ (k + 1)), by positivity, fun s v y hv hy hyx hyX => ?_⟩
  have hx := xx_pos s; have hu := uu_pos s
  have h1 := hd (1 + (MM k : ℕ)) (uu s) v (xx s - y) (by rw [MM]; push_cast; linarith) hu.le hv (by linarith)
  rw [abs_of_nonneg (by linarith : 0 ≤ xx s - y)] at h1
  refine h1.trans ?_
  have h2 : 1 + uu s ≤ 2 * (1 + xx s) := by linarith [uu_le s]
  have h3 : 1 + xx s ≤ (1 + X) * (1 + (xx s - y)) := by
    rcases le_total (xx s) X with h | h
    · nlinarith
    · nlinarith
  rw [div_le_iff₀ (by have : 0 < 1 + (xx s - y) := by linarith
                      positivity)]
  have h4 : (1 + uu s) ^ k ≤ 2 ^ k * (1 + xx s) ^ k := by rw [← mul_pow]; gcongr
  have h5 : (1 + xx s) ^ (k + 1) ≤ (1 + X) ^ (k + 1) * (1 + (xx s - y)) ^ (k + 1) := by rw [← mul_pow]; gcongr
  have h6 : (1 + xx s) ^ k ≤ (xx s)⁻¹ * (1 + xx s) ^ (k + 1) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hx, pow_succ]; gcongr; linarith
  calc D * (1 + uu s) ^ k ≤ D * (2 ^ k * ((xx s)⁻¹ * ((1 + X) ^ (k + 1) * (1 + (xx s - y)) ^ (k + 1)))) := by
        gcongr; exact h4.trans (by gcongr; exact h6.trans (by gcongr))
    _ = _ := by ring

/-- The integral of the primitive over `x < xx s₂`. -/
theorem sub_int {f : ℝ → ℝ} (hf : Continuous f) {c : ℝ} (hc : 0 < c) (h0 : ∀ y ≤ c, f y = 0) {s₂ C e : ℝ} (hC : 0 ≤ C) {N : ℝ → ℝ} (hN : Continuous N) (h : ∀ s, s₂ ≤ s → |f (xx s)| ≤ C * N s)
    (he : ∀ b ≥ s₂, ∫ s in s₂..b, N s * uu s ^ 2 ≤ e) : ∫ y in (0 : ℝ)..xx s₂, |f y| ≤ C * e := by
  have hcu := continuous_uu; have hcx := continuous_xx
  obtain ⟨b', hb'⟩ := exists_xx hc
  set b := max b' s₂
  have hb : xx b ≤ c := hb' ▸ xx_anti (le_max_left _ _)
  have hbs : s₂ ≤ b := le_max_right _ _
  have i : ∀ p q : ℝ, IntervalIntegrable (fun y => |f y|) volume p q := fun p q => hf.abs.intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (i 0 (xx b)) (i (xx b) (xx s₂)),
    intervalIntegral.integral_congr (a := 0) (b := xx b) (g := fun _ => 0) (fun y hy => by
      rw [uIcc_of_le (xx_pos b).le] at hy; simp only; rw [h0 y (hy.2.trans hb), abs_zero]), intervalIntegral.integral_zero, zero_add,
    ← intervalIntegral.integral_comp_mul_deriv (fun s _ => xx_deriv s) (by fun_prop) hf.abs, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  calc _ ≤ ∫ s in s₂..b, C * (N s * uu s ^ 2) := by
        refine intervalIntegral.integral_mono_on hbs (Continuous.intervalIntegrable (by simp only [Function.comp_def]; fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
        have := mul_le_mul_of_nonneg_right (h s hs.1) (sq_nonneg (uu s))
        simp only [Function.comp_apply]; linarith
    _ ≤ _ := by rw [intervalIntegral.integral_const_mul]; exact mul_le_mul_of_nonneg_left (he b hbs) hC

/-- The cut of the source. -/
noncomputable def cutS (k : ℕ) (χ : ℝ → ℝ) (g : ℝ → ℝ) : ℝ → ℝ := iteratedDeriv (MM k) fun y => χ y * (pr 0)^[MM k] g y

set_option maxHeartbeats 800000 in
theorem low (hσ : |σ| = 1) (k : ℕ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ ∃ C, 0 ≤ C ∧ ∀ {g : ℝ → ℝ} {c : ℝ}, Continuous g → 0 < c → (∀ y ≤ c, g y = 0) →
    Continuous (cutS k χ g) ∧ MemLp (ZZ σ k (cutS k χ g) 0) 2 μc ∧ (∀ p : ℝ × ℝ, s₂ ≤ p.1 → ZZ σ k (cutS k χ g) 0 p = ZZ σ k g 0 p) ∧
    ∀ {N : ℝ → ℝ} {e : ℝ}, Continuous N → (∀ s ≥ s₁, ∀ i, MM k ≤ i → i ≤ 2 * MM k → ∀ w, |w| ≤ 1 → |P σ i g (uu s) (xx s) w| ≤ N s) → (∀ s ∈ Icc s₁ s₂, N s ≤ e) →
      (∀ b ≥ s₂, ∫ s in s₂..b, N s * uu s ^ 2 ≤ e) → ∀ p : ℝ × ℝ, p.1 ≤ s₂ → |ZZ σ k (cutS k χ g) 0 p| ≤ C * e * (xx p.1)⁻¹ := by
  set M := MM k with hM
  have hx := xx_strict hs
  have hx2 := xx_pos s₂
  set a := xx s₂ + (xx s₁ - xx s₂) / 3
  set b := xx s₂ + 2 * (xx s₁ - xx s₂) / 3
  have hab : a < b := by simp only [a, b]; linarith
  let χ : ℝ → ℝ := fun y => Real.smoothTransition ((b - y) / (b - a))
  have hχ : ContDiff ℝ ∞ χ := Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _)
  have χ1 : ∀ y ≤ a, χ y = 1 := fun y hy => Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))
  have χ0 : ∀ y, b ≤ y → χ y = 0 := fun y hy => Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have χb : ∀ y, |χ y| ≤ 1 := fun y => by rw [abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _
  choose L hL hl using fun j => leibniz (xx s₂) (xx s₁) j χ hχ
  obtain ⟨A, hA, hA'⟩ := prim_all hσ M (uu_pos s₂) (uu s₁)
  obtain ⟨B, hB, hB'⟩ := prim_bd hσ M (uu s₁)
  obtain ⟨D, hD, hD'⟩ := kern hσ k (xx_pos s₁).le
  have uanti : ∀ {s s' : ℝ}, s ≤ s' → uu s' ≤ uu s := fun {s s'} h => by simp only [uu]; gcongr
  -- the kernel at zero
  have hT : ∀ j : ℕ, ∃ T, 0 ≤ T ∧ ∀ u ∈ Icc 0 (uu s₁), ∀ v ∈ Icc (-1 : ℝ) 1, |TT σ (1 + j) 0 k u v 0| ≤ T := fun j => by
    obtain ⟨T, hT⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := uu s₁)).prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).exists_bound_of_continuousOn
      ((continuous_TT (σ := σ) k (1 + j) 0).comp (by fun_prop : Continuous fun p : ℝ × ℝ => (p.1, p.2, (0 : ℝ)))).continuousOn
    exact ⟨|T|, abs_nonneg _, fun u hu v hv => (hT (u, v) ⟨hu, hv⟩).trans (le_abs_self _)⟩
  choose T hT0 hT1 using hT
  set C₁ := uu s₁ ^ k * (L M * A) + ∑ j ∈ Finset.range M, T j * (L (M - 1 - j) * A)
  have hC₁ : 0 ≤ C₁ := by have := uu_pos s₁; have := Finset.sum_nonneg (s := Finset.range M) fun j _ => mul_nonneg (hT0 j) (mul_nonneg (hL (M - 1 - j)) hA)
                          have := hL M; positivity
  refine ⟨χ, hχ, C₁ * xx s₁ + D * (B + (xx s₁ - xx s₂) * B), by {
        have := xx_pos s₁
        have : 0 ≤ xx s₁ - xx s₂ := by linarith
        positivity }, fun {g c} hg hc h0 => ?_⟩
  have m0 : ∀ m, ∀ y ≤ c, (pr 0)^[m] g y = 0 := fun m => prM_zero ordConnected_Iic (show (0 : ℝ) ∈ Iic c from hc.le) h0 m
  set φ : ℝ → ℝ := fun y => χ y * (pr 0)^[M] g y with hφ
  have sφ : ContDiff ℝ M φ := (hχ.of_le (by exact_mod_cast le_top)).mul (contDiff_prM hg M)
  have φ0 : ∀ y ≤ c, φ y = 0 := fun y hy => by simp only [hφ]; rw [m0 M y hy, mul_zero]
  have φ1 : ∀ y, b ≤ y → φ y = 0 := fun y hy => by simp only [hφ]; rw [χ0 y hy, zero_mul]
  have hc' : Continuous (cutS k χ g) := sφ.continuous_iteratedDeriv M le_rfl
  have eq1 : ∀ y ≤ xx s₂, cutS k χ g y = g y := fun y hy => iter_eq hg M (by
    filter_upwards [Iio_mem_nhds (show y < a by simp only [a]; linarith)] with z hz using χ1 z (le_of_lt hz))
  refine ⟨hc', ZZ_memLp hσ hc sφ φ0 φ1, fun p hp => ?_, fun {N e} hN h1 h2 h3 p hp => ?_⟩
  · have hxp := xx_anti hp
    rw [ZZ, ZZ, eq1 _ hxp]
    congr 1
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le (xx_pos p.1).le] at hy
    rw [eq1 y (hy.2.trans hxp)]
  · have he : 0 ≤ e := (abs_nonneg _).trans ((h1 s₂ hs.le M le_rfl (by omega) 0 (by simp)).trans (h2 s₂ ⟨hs.le, le_rfl⟩))
    have hv := abs_cos_neg_le p.2
    have hv' := abs_le.1 hv
    have hxp := xx_anti hp
    have hxp0 := xx_pos p.1
    have pc := continuous_prM (e := 0) hg M
    have hc2 : 0 < xx s₁ - xx s₂ := by linarith
    -- the integral of the primitive
    have I1 : ∫ y in (0 : ℝ)..xx s₂, |(pr 0)^[M] g y| ≤ B * e := sub_int pc hc (m0 M) hB hN
      (fun s hs' => hB' hg (uu_pos s).le (uanti (hs.le.trans hs')) fun i hi hi' w hw => h1 s (hs.le.trans hs') i hi hi' w hw) h3
    have I2 : ∫ y in xx s₂..xx s₁, |(pr 0)^[M] g y| ≤ (xx s₁ - xx s₂) * (B * e) := by
      refine (intervalIntegral.integral_mono_on hx.le (pc.abs.intervalIntegrable _ _) (intervalIntegrable_const (c := B * e)) fun y hy => ?_).trans (le_of_eq (by rw [intervalIntegral.integral_const, smul_eq_mul]))
      obtain ⟨s, rfl⟩ := exists_xx (hx2.trans_le hy.1)
      have hs' : s ∈ Icc s₁ s₂ := ⟨le_of_xx hy.2, le_of_xx hy.1⟩
      exact hB' hg (uu_pos s).le (uanti hs'.1) fun i hi hi' w hw => (h1 s hs'.1 i hi hi' w hw).trans (h2 s hs')
    have I3 : ∀ x, xx s₂ ≤ x → ∫ y in (0 : ℝ)..x, |φ y| ≤ (B + (xx s₁ - xx s₂) * B) * e := fun x hx' => by
      have ip : ∀ p q : ℝ, IntervalIntegrable (fun y => |(pr 0)^[M] g y|) volume p q := fun p q => pc.abs.intervalIntegrable _ _
      have iφ : ∀ p q : ℝ, IntervalIntegrable (fun y => |φ y|) volume p q := fun p q => sφ.continuous.abs.intervalIntegrable _ _
      have j1 : ∫ y in (0 : ℝ)..x, |φ y| ≤ ∫ y in (0 : ℝ)..xx s₁, |φ y| := by
        rcases le_total x (xx s₁) with h | h
        · rw [← intervalIntegral.integral_add_adjacent_intervals (iφ 0 x) (iφ x (xx s₁))]
          linarith [intervalIntegral.integral_nonneg (μ := volume) (f := fun y => |φ y|) h fun y _ => abs_nonneg _]
        · rw [← intervalIntegral.integral_add_adjacent_intervals (iφ 0 (xx s₁)) (iφ (xx s₁) x), intervalIntegral.integral_congr (a := xx s₁) (b := x) (g := fun _ => 0) (fun y hy => by
            rw [uIcc_of_le h] at hy; simp only; rw [φ1 y (by simp only [b]; linarith [hy.1]), abs_zero]), intervalIntegral.integral_zero, add_zero]
      have j2 : ∫ y in (0 : ℝ)..xx s₁, |φ y| ≤ ∫ y in (0 : ℝ)..xx s₁, |(pr 0)^[M] g y| := intervalIntegral.integral_mono_on (xx_pos s₁).le (iφ _ _) (ip _ _) fun y _ => by
        simp only [hφ]; rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (χb y)
      rw [← intervalIntegral.integral_add_adjacent_intervals (ip 0 (xx s₂)) (ip (xx s₂) (xx s₁))] at j2
      linarith
    have I4 : |∫ y in (0 : ℝ)..xx p.1, TT σ (1 + (M : ℕ)) 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * φ y| ≤ D * (xx p.1)⁻¹ * ((B + (xx s₁ - xx s₂) * B) * e) := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (I3 _ hxp) (by positivity))
      rw [← intervalIntegral.integral_const_mul]
      refine (intervalIntegral.abs_integral_le_integral_abs hxp0.le).trans (intervalIntegral.integral_mono_on hxp0.le (((ker σ _ _ _ _ _ _).mul sφ.continuous).abs.intervalIntegrable _ _) ((sφ.continuous.abs.const_mul _).intervalIntegrable _ _) fun y hy => ?_)
      rw [abs_mul]
      by_cases hyX : y ≤ xx s₁
      · exact mul_le_mul_of_nonneg_right (hD' p.1 _ y hv hy.1 hy.2 hyX) (abs_nonneg _)
      · rw [φ1 y (by simp only [b]; linarith [not_le.1 hyX]), abs_zero, mul_zero, mul_zero]
    have hφ0 : ∀ᶠ y in 𝓝 (0 : ℝ), φ y = 0 := by filter_upwards [Iio_mem_nhds hc] with y hy using φ0 y (le_of_lt hy)
    -- the terms at the upper end
    have I5 : |(-σ * uu p.1 / 2) ^ k * iteratedDeriv M φ (xx p.1)| + ∑ j ∈ Finset.range M, |(-1) ^ j * TT σ (1 + j) 0 k (uu p.1) (-Real.cos p.2) 0 * iteratedDeriv (M - 1 - j) φ (xx p.1)| ≤ C₁ * xx s₁ * e * (xx p.1)⁻¹ := by
      by_cases hp1 : s₁ ≤ p.1
      · have hx1 := xx_anti hp1
        have hall := hA' hg (uanti hp) (uanti hp1) fun i hi hi' w hw => (h1 p.1 hp1 i hi hi' w hw).trans (h2 p.1 ⟨hp1, hp⟩)
        have hder : ∀ j ≤ M, |iteratedDeriv j φ (xx p.1)| ≤ L j * A * e := fun j hj => by
          have := hl j M hj hg (x := xx p.1) ⟨hxp, hx1⟩ hall; rwa [← mul_assoc] at this
        have hle : |(-σ * uu p.1 / 2) ^ k * iteratedDeriv M φ (xx p.1)| + ∑ j ∈ Finset.range M, |(-1) ^ j * TT σ (1 + j) 0 k (uu p.1) (-Real.cos p.2) 0 * iteratedDeriv (M - 1 - j) φ (xx p.1)| ≤ C₁ * e := by
          rw [add_mul, Finset.sum_mul]
          refine add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)
          · rw [abs_mul, abs_pow, mul_assoc]
            have hb1 : |-σ * uu p.1 / 2| ≤ uu s₁ := by
              rw [abs_div, abs_mul, abs_neg, hσ, one_mul, abs_of_pos (uu_pos _), abs_two]; linarith [uanti hp1, uu_pos p.1]
            exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hb1 k) (hder M le_rfl) (abs_nonneg _) (by have := uu_pos s₁; positivity)
          · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, mul_assoc]
            exact mul_le_mul (hT1 j _ ⟨(uu_pos _).le, uanti hp1⟩ _ hv') (hder _ (by omega)) (abs_nonneg _) (hT0 j)
        refine hle.trans ?_
        have : 1 ≤ xx s₁ * (xx p.1)⁻¹ := by rw [← div_eq_mul_inv, one_le_div hxp0]; exact hx1
        calc C₁ * e ≤ C₁ * e * (xx s₁ * (xx p.1)⁻¹) := le_mul_of_one_le_right (by positivity) this
          _ = _ := by ring
      · have hz : ∀ j, iteratedDeriv j φ (xx p.1) = 0 := fun j => iter_zero j (by
          have := xx_strict (not_le.1 hp1)
          filter_upwards [Ioi_mem_nhds (show b < xx p.1 by simp only [b]; linarith)] with y hy using φ1 y (le_of_lt hy))
        simp only [hz, mul_zero, abs_zero, Finset.sum_const_zero, add_zero]
        have := xx_pos s₁; positivity
    have key : ZZ σ k (cutS k χ g) 0 p = (-σ * uu p.1 / 2) ^ k * iteratedDeriv M φ (xx p.1) - ((∑ j ∈ Finset.range M, (-1) ^ j * TT σ (1 + j) 0 k (uu p.1) (-Real.cos p.2) 0 * iteratedDeriv (M - 1 - j) φ (xx p.1)) +
        (-1) ^ M * ∫ y in (0 : ℝ)..xx p.1, TT σ (1 + (M : ℕ)) 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * φ y) := by
      rw [← parts hφ0 _ _ _ M 1 sφ]; rfl
    rw [key]
    refine (abs_sub _ _).trans ((add_le_add le_rfl (abs_add_le _ _)).trans ?_)
    have h6 := Finset.abs_sum_le_sum_abs (fun j : ℕ => (-1) ^ j * TT σ (1 + j) 0 k (uu p.1) (-Real.cos p.2) 0 * iteratedDeriv (M - 1 - j) φ (xx p.1)) (Finset.range M)
    have h7 : |(-1 : ℝ) ^ M * ∫ y in (0 : ℝ)..xx p.1, TT σ (1 + (M : ℕ)) 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * φ y| = |∫ y in (0 : ℝ)..xx p.1, TT σ (1 + (M : ℕ)) 0 k (uu p.1) (-Real.cos p.2) (xx p.1 - y) * φ y| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [h7]
    have : (C₁ * xx s₁ + D * (B + (xx s₁ - xx s₂) * B)) * e * (xx p.1)⁻¹ = C₁ * xx s₁ * e * (xx p.1)⁻¹ + D * (xx p.1)⁻¹ * ((B + (xx s₁ - xx s₂) * B) * e) := by ring
    linarith

end WaveTransform.RLow
