/-
"Two Reflections at Fixed Common Spin", the left problem: the growing wave of the regular solution of the three-term equation. The first sequence
of the convolution grows like `j^(y - 1)`, the second one is summable with the sum of Gauss's theorem; the convolution grows like the first one.
-/
import TwoReflections.LeftRec
import TwoReflections.LeftGauss

namespace TwoReflections.Left

open Complex Filter Topology Finset PhaseRule PhaseRule.Series PhaseRule.Connection

lemma young {x y θ : ℝ} (hx : 0 < x) (hy : 0 < y) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : x ^ (θ - 1) * y ^ (-θ) ≤ x⁻¹ + y⁻¹ := by
  have h := Real.geom_mean_le_arith_mean2_weighted (sub_nonneg.2 h1) h0 (inv_nonneg.2 hx.le) (inv_nonneg.2 hy.le) (by ring)
  rw [Real.inv_rpow hx.le, Real.inv_rpow hy.le, ← Real.rpow_neg hx.le, ← Real.rpow_neg hy.le, neg_sub] at h
  have a := inv_pos.2 hx
  have b := inv_pos.2 hy
  nlinarith

/-- The two powers of the convolution, `j + i = k`. -/
lemma young_all {s : ℝ} (hs : 0 < s) {j i k : ℕ} (hk : j + i = k) :
    (j + 1 : ℝ) ^ (s - 1) * (i + 1 : ℝ) ^ (-s) ≤ (k + 1 : ℝ) ^ (s - min s 1) * ((j + 1 : ℝ)⁻¹ + (i + 1 : ℝ)⁻¹) := by
  have hj : (0 : ℝ) < j + 1 := by positivity
  have hi : (0 : ℝ) < i + 1 := by positivity
  have hjk : (j + 1 : ℝ) ≤ k + 1 := by rw [← hk]; push_cast; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  rcases le_total s 1 with h | h
  · rw [min_eq_left h, sub_self, Real.rpow_zero, one_mul]
    exact young hj hi hs.le h
  · rw [min_eq_right h]
    refine mul_le_mul (Real.rpow_le_rpow hj.le hjk (by linarith)) ?_ (by positivity) (by positivity)
    calc (i + 1 : ℝ) ^ (-s) ≤ (i + 1 : ℝ) ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]) (by linarith)
      _ = (i + 1 : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ _ := by linarith [inv_pos.2 hj]

lemma harmonic_small {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k : ℕ => (k + 1 : ℝ) ^ (-δ) * ∑ j ∈ range (k + 1), (j + 1 : ℝ)⁻¹) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (k + 1 : ℝ) ^ (-δ) + Real.log (k + 1) * (k + 1 : ℝ) ^ (-δ)) atTop (𝓝 0) := by
    have hu : Tendsto (fun k : ℕ => (k + 1 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 := ((isLittleO_log_rpow_atTop hδ).tendsto_div_nhds_zero).comp hu
    have h3 := (tendsto_shift_rpow hδ).add h2
    rw [add_zero] at h3
    refine h3.congr fun k => ?_
    rw [Function.comp_apply, Real.rpow_neg (by positivity), div_eq_mul_inv]
  refine squeeze_zero (fun k => by positivity) (fun k => ?_) h1
  have h := harmonic_le_one_add_log (k + 1)
  rw [harmonic] at h
  push_cast at h
  calc _ ≤ (k + 1 : ℝ) ^ (-δ) * (1 + Real.log (k + 1)) := mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

lemma tendsto_shift_cpow_ratio (i : ℕ) (s : ℂ) : Tendsto (fun k : ℕ => (((k + 1 : ℝ) / ((k - i : ℕ) + 1) : ℝ) : ℂ) ^ s) atTop (𝓝 1) := by
  have h1 : Tendsto (fun k : ℕ => (k + 1 : ℝ) / ((k - i : ℕ) + 1)) atTop (𝓝 1) := by
    rw [← tendsto_add_atTop_iff_nat i]
    have hu : Tendsto (fun k : ℕ => (k + 1 : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have h2 := ((tendsto_inv_atTop_zero.comp hu).const_mul (i : ℝ)).const_add 1
    rw [mul_zero, add_zero] at h2
    refine h2.congr fun k => ?_
    have : (k + 1 : ℝ) ≠ 0 := by positivity
    rw [Nat.add_sub_cancel, Function.comp_apply]
    push_cast
    field_simp
    ring
  have h3 : ContinuousAt (fun x : ℝ => (x : ℂ) ^ s) 1 := by
    refine ContinuousAt.cpow (by fun_prop) continuousAt_const ?_
    simp
  have h4 := h3.tendsto.comp h1
  rwa [ofReal_one, one_cpow] at h4

/-- **The convolution lemma.** If `A_j ~ α j^(y - 1)` and `B_i = O(i^(- Re y - 1))` with `Re y > 0`, then `∑ A_j B_{k - j} ~ α (∑ B) k^(y - 1)`. -/
theorem tendsto_conv {A B : ℕ → ℂ} {y α : ℂ} (hy : 0 < y.re) (hA : Tendsto (fun n : ℕ => A n * ((n + 1 : ℝ) : ℂ) ^ (1 - y)) atTop (𝓝 α)) {M : ℝ}
    (hB : ∀ n : ℕ, ‖B n‖ ≤ M * (n + 1 : ℝ) ^ (-(y.re + 1))) :
    Tendsto (fun k : ℕ => (∑ j ∈ range (k + 1), A j * B (k - j)) * ((k + 1 : ℝ) : ℂ) ^ (1 - y)) atTop (𝓝 (α * ∑' n, B n)) := by
  obtain ⟨N, hN0, hN⟩ := bound_of_tendsto hA
  simp only [sub_re, one_re, neg_sub] at hN
  have hM0 : 0 ≤ M := by simpa using (norm_nonneg _).trans (hB 0)
  have hpos : ∀ k : ℕ, (0 : ℝ) < k + 1 := fun k => by positivity
  have hne : ∀ k : ℕ, ((k + 1 : ℝ) : ℂ) ≠ 0 := fun k => by exact_mod_cast (hpos k).ne'
  have hsB : Summable fun n => ‖B n‖ := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hB ((summable_shift (by linarith)).mul_left M)
  -- the first part: the weight `j + 1`
  have h1 : Tendsto (fun k : ℕ => ∑' i : ℕ, if i ≤ k then ((k - i : ℕ) + 1 : ℂ) * A (k - i) * B i * ((k + 1 : ℝ) : ℂ) ^ (-y) else 0) atTop
      (𝓝 (∑' n, α * B n)) := by
    refine tendsto_tsum_of_dominated_convergence (hsB.mul_left N) (fun i => ?_) (Eventually.of_forall fun k i => ?_)
    · have h2 : Tendsto (fun k : ℕ => k - i) atTop atTop := tendsto_sub_atTop_nat i
      have h3 := ((hA.comp h2).mul (((tendsto_shift_cpow_ratio i (-y)))) ).mul_const (B i)
      rw [mul_one] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_ge_atTop i] with k hk
      have h4 := mul_cpow_ofReal_nonneg (div_nonneg (hpos k).le (hpos (k - i)).le) (hpos (k - i)).le (-y)
      rw [← ofReal_mul, div_mul_cancel₀ _ (hpos (k - i)).ne'] at h4
      rw [ite_eq_left hk, Function.comp_apply, h4, show (1 - y) = 1 + -y by ring, cpow_add _ _ (hne _), cpow_one]
      push_cast
      ring
    · split_ifs with hk
      · have e : ((k - i : ℕ) + 1 : ℂ) = (((k - i : ℕ) + 1 : ℝ) : ℂ) := by push_cast; rfl
        rw [norm_mul, norm_mul, norm_mul, e, norm_real, Real.norm_of_nonneg (hpos _).le, norm_cpow_eq_rpow_re_of_pos (hpos k), neg_re]
        have h5 : ((k - i : ℕ) + 1 : ℝ) * ‖A (k - i)‖ ≤ N * (k + 1 : ℝ) ^ y.re := by
          calc _ ≤ ((k - i : ℕ) + 1 : ℝ) * (N * ((k - i : ℕ) + 1 : ℝ) ^ (y.re - 1)) := mul_le_mul_of_nonneg_left (hN _) (hpos _).le
            _ = N * ((k - i : ℕ) + 1 : ℝ) ^ y.re := by rw [Real.rpow_sub_one (hpos _).ne']; field_simp
            _ ≤ _ := by gcongr; exact Nat.sub_le k i
        calc _ ≤ N * (k + 1 : ℝ) ^ y.re * ‖B i‖ * (k + 1 : ℝ) ^ (-y.re) := by gcongr
          _ = N * ‖B i‖ := by rw [Real.rpow_neg (hpos k).le]; field_simp
      · rw [norm_zero]; positivity
  -- the second part: the weight `i`
  have h2 : Tendsto (fun k : ℕ => (∑ j ∈ range (k + 1), A j * (((k - j : ℕ) : ℂ) * B (k - j))) * ((k + 1 : ℝ) : ℂ) ^ (-y)) atTop (𝓝 0) := by
    have h3 := (harmonic_small (lt_min hy one_pos)).const_mul (2 * N * M)
    rw [mul_zero] at h3
    refine squeeze_zero_norm (fun k => ?_) h3
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (hpos k), neg_re]
    have h4 : ∀ j ∈ range (k + 1), ‖A j * (((k - j : ℕ) : ℂ) * B (k - j))‖ ≤
        N * M * (k + 1 : ℝ) ^ (y.re - min y.re 1) * ((j + 1 : ℝ)⁻¹ + ((k - j : ℕ) + 1 : ℝ)⁻¹) := fun j hj => by
      have hj' : j + (k - j) = k := by have := mem_range.1 hj; omega
      have h5 : ((k - j : ℕ) : ℝ) * ‖B (k - j)‖ ≤ M * ((k - j : ℕ) + 1 : ℝ) ^ (-y.re) := by
        calc _ ≤ ((k - j : ℕ) + 1 : ℝ) * (M * ((k - j : ℕ) + 1 : ℝ) ^ (-(y.re + 1))) := mul_le_mul (by linarith) (hB _) (norm_nonneg _) (hpos _).le
          _ = _ := by rw [neg_add, Real.rpow_add (hpos _), Real.rpow_neg_one]; field_simp
      rw [norm_mul, norm_mul, norm_natCast]
      calc _ ≤ (N * (j + 1 : ℝ) ^ (y.re - 1)) * (M * ((k - j : ℕ) + 1 : ℝ) ^ (-y.re)) := mul_le_mul (hN j) h5 (by positivity) (by positivity)
        _ = N * M * ((j + 1 : ℝ) ^ (y.re - 1) * ((k - j : ℕ) + 1 : ℝ) ^ (-y.re)) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (young_all hy hj') (mul_nonneg hN0 hM0)).trans_eq (by ring)
    have h6 : ∑ j ∈ range (k + 1), ((k - j : ℕ) + 1 : ℝ)⁻¹ = ∑ j ∈ range (k + 1), (j + 1 : ℝ)⁻¹ := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.1 hj
      rw [show k - (k + 1 - 1 - j) = j by omega]
    calc _ ≤ (N * M * (k + 1 : ℝ) ^ (y.re - min y.re 1) * (2 * ∑ j ∈ range (k + 1), (j + 1 : ℝ)⁻¹)) * (k + 1 : ℝ) ^ (-y.re) := by
          refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ((sum_le_sum h4).trans_eq ?_)) (by positivity)
          rw [← mul_sum, sum_add_distrib, h6]
          ring
      _ = 2 * N * M * ((k + 1 : ℝ) ^ (-min y.re 1) * ∑ j ∈ range (k + 1), (j + 1 : ℝ)⁻¹) := by
          rw [show -min y.re 1 = (y.re - min y.re 1) + -y.re by ring, Real.rpow_add (hpos k)]
          ring
  rw [tsum_mul_left] at h1
  have h7 := h1.add h2
  rw [add_zero] at h7
  refine h7.congr fun k => ?_
  have e1 : ∑' i : ℕ, (if i ≤ k then ((k - i : ℕ) + 1 : ℂ) * A (k - i) * B i * ((k + 1 : ℝ) : ℂ) ^ (-y) else 0) =
      ∑ i ∈ range (k + 1), ((k - i : ℕ) + 1 : ℂ) * A (k - i) * B i * ((k + 1 : ℝ) : ℂ) ^ (-y) := by
    rw [tsum_eq_sum (s := range (k + 1)) fun i hi => ite_eq_right (by simpa using hi)]
    exact sum_congr rfl fun i hi => ite_eq_left (Nat.lt_succ_iff.1 (mem_range.1 hi))
  rw [e1, ← sum_range_reflect, sum_mul, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.1 hj
  rw [show k - (k + 1 - 1 - j) = j by omega, show k + 1 - 1 - j = k - j by omega, show (1 - y) = 1 + -y by ring, cpow_add _ _ (hne _), cpow_one]
  have e2 : ((k + 1 : ℝ) : ℂ) = j + 1 + (k - j : ℕ) := by rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [e2]
  ring

/-- The product of the four Gamma functions of the growing wave. -/
noncomputable def fourGamma (T K L : ℂ) (z : ℂ) : ℂ :=
  Gamma ((1 + T + K + L) / 2 + z) * Gamma ((1 + T + K - L) / 2 + z) * (Gamma ((1 + T - K + L) / 2 + z) * Gamma ((1 + T - K - L) / 2 + z))

/-- **The growing wave of the regular solution.** The solution of the three-term equation that starts with `1` in the row `T` grows like
`k^(2 z - 1)`, with the amplitude `Γ(1 + T + K) Γ(1 + T - K) Γ(2 z) / ∏ Γ((1 + T ± K ± L) / 2 + z)`. -/
theorem conv_tendsto {T K : ℝ} (L : ℂ) {z : ℂ} (he : 0 < 1 + T + K) (hf : 0 < 1 + T - K) (hz : 0 < z.re) :
    Tendsto (fun k : ℕ => conv T K L z k * ((k + 1 : ℝ) : ℂ) ^ (1 - 2 * z)) atTop
      (𝓝 (Gamma (1 + T + K) * Gamma (1 + T - K) * Gamma (2 * z) / fourGamma T K L z)) := by
  have ce : ((1 + T + K : ℝ) : ℂ) = 1 + T + K := by push_cast; ring
  have cf : ((1 + T - K : ℝ) : ℂ) = 1 + T - K := by push_cast; ring
  have hy : 0 < (2 * z).re := by simpa using hz
  have hA := tendsto_coeff ((1 + T + K + L) / 2 + z) ((1 + T + K - L) / 2 + z) (ne_neg_of_pos he)
  rw [ce, show (1 + T + K + 1 - ((1 + T + K + L) / 2 + z) - ((1 + T + K - L) / 2 + z) : ℂ) = 1 - 2 * z by ring] at hA
  have hd : (((1 + T - K : ℝ) : ℂ) - ((1 + T - K + L) / 2 - z) - ((1 + T - K - L) / 2 - z)) = 2 * z := by rw [cf]; ring
  obtain ⟨M, -, hM⟩ := coeff_bound (A := (1 + T - K + L) / 2 - z) (B := (1 + T - K - L) / 2 - z) hf
  rw [hd] at hM
  have hG := gauss_sum (A := (1 + T - K + L) / 2 - z) (B := (1 + T - K - L) / 2 - z) hf (by rw [hd]; exact hy)
  rw [hd, cf, show (1 + T - K - ((1 + T - K + L) / 2 - z) : ℂ) = (1 + T - K - L) / 2 + z by ring,
    show (1 + T - K - ((1 + T - K - L) / 2 - z) : ℂ) = (1 + T - K + L) / 2 + z by ring] at hG
  rw [cf] at hM
  have H := tendsto_conv hy hA hM
  rw [hG, div_mul_div_comm] at H
  refine (congrArg (fun x => Tendsto _ atTop (𝓝 x)) ?_).mp H
  rw [fourGamma]
  ring

end TwoReflections.Left
