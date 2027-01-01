/-
"Which Wave at Zero?" (`masses.tex`), Section 2, the right end: radial cutoffs of a smooth solution that decays for `y → -∞` are in the graphs of `H` and `H*`.
-/
import ZeroWaves.WaveRightB
import ZeroWaves.WaveLeftC

namespace ZeroWaves.RightC

open MeasureTheory Set Filter Topology PrescribedMean PrescribedMean.Right ZeroWaves.RightB ZeroWaves.LeftC
open scoped ContDiff

/-- A continuous function on the strip with bounded support at `+∞` and exponential decay at `-∞`. -/
theorem decay {A : ℝ × ℝ → ℝ} (hA : Continuous A) {C Y b : ℝ} (hC : 0 ≤ C) (h : ∀ y ≤ Y, ∀ t ∈ Icc 0 Real.pi, |A (y, t)| ≤ C * Real.exp y) (hz : ∀ y, b ≤ y → ∀ t, A (y, t) = 0) :
    ∃ D, 0 ≤ D ∧ ∀ y, ∀ t ∈ Icc 0 Real.pi, |A (y, t)| ≤ D / (1 + |y|) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := min Y 0) (b := b)).prod (isCompact_Icc (a := 0) (b := Real.pi))).exists_bound_of_continuousOn hA.continuousOn
  set K := |min Y 0| + |b| with hK
  refine ⟨C + |M| * (1 + K), by positivity, fun y t ht => ?_⟩
  have h1 : (0 : ℝ) < 1 + |y| := by positivity
  rw [le_div_iff₀ h1]
  by_cases h2 : b ≤ y
  · rw [hz y h2, abs_zero, zero_mul]; positivity
  by_cases h3 : y ≤ min Y 0
  · have h4 := h y (h3.trans (min_le_left _ _)) t ht
    have h5 : y ≤ 0 := h3.trans (min_le_right _ _)
    have h6 : Real.exp y * (1 + |y|) ≤ 1 := by
      rw [abs_of_nonpos h5]
      have := Real.add_one_le_exp (-y)
      calc _ ≤ Real.exp y * Real.exp (-y) := by gcongr; linarith
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h7 : 0 ≤ |M| * (1 + K) := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h4 h1.le, mul_le_mul_of_nonneg_left h6 hC]
  · push Not at h2 h3
    have h4 := hM (y, t) ⟨⟨h3.le, h2.le⟩, ht⟩
    rw [Real.norm_eq_abs] at h4
    have h5 : |y| ≤ K := by
      rw [hK, abs_le]
      constructor <;> linarith [neg_abs_le (min Y 0), le_abs_self b, abs_nonneg (min Y 0), abs_nonneg b]
    calc |A (y, t)| * (1 + |y|) ≤ |M| * (1 + K) := mul_le_mul (h4.trans (le_abs_self M)) (by linarith) h1.le (abs_nonneg M)
      _ ≤ _ := by linarith

variable {lam : ℤ} {σ : ℝ} {F G Ft Gt : ℝ × ℝ → ℝ} {χ : ℝ → ℝ} {a b C Y : ℝ}

theorem ft_eq (hF : ContDiff ℝ ∞ F) (hd : ∀ s t, HasDerivAt (fun t => F (s, t)) (Ft (s, t)) t) (s t : ℝ) : fderiv ℝ F (s, t) (0, 1) = Ft (s, t) :=
  ((hF.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))).unique (hd s t)

/-- **The cutoff of `F`.** -/
theorem cutF (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hd : ∀ s t, HasDerivAt (fun t => F (s, t)) (Ft (s, t)) t)
    (he : ∀ s t, endOp (rightV lam) F (s, t) = σ * G (s, t)) (h0 : ∀ s, F (s, 0) = 0) (hπ : Even lam → ∀ s, F (s, Real.pi) = 0) (hC : 0 ≤ C)
    (hb : ∀ y ≤ Y, ∀ t ∈ Icc 0 Real.pi, |F (y, t)| ≤ C * Real.exp y ∧ |G (y, t)| ≤ C * Real.exp y ∧ |Ft (y, t)| ≤ C) (h : Cut χ a b) :
    ∃ q ∈ rightGraph lam, q.1 =ᵐ[volume.restrict (cyl univ)] (fun p => χ p.1 * F p) ∧
      q.2 =ᵐ[volume.restrict (cyl univ)] fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p := by
  have hχc : Continuous fun p : ℝ × ℝ => χ p.1 := h.smooth.continuous.comp continuous_fst
  have hχc' : Continuous fun p : ℝ × ℝ => deriv χ p.1 := h.cont'.comp continuous_fst
  have hFt : Continuous Ft := by
    have : Ft = fun p => fderiv ℝ F p (0, 1) := funext fun p => (ft_eq hF hd p.1 p.2).symm
    rw [this]
    exact ((hF.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  set A : ℝ × ℝ → ℝ := fun p => χ p.1 * F p with hA
  set B : ℝ × ℝ → ℝ := fun p => σ * (χ p.1 * G p) + 2 * deriv χ p.1 * Ft p with hB
  have cA : Continuous A := hχc.mul hF.continuous
  have cB : Continuous B := ((hχc.mul hG.continuous).const_mul σ).add (((hχc'.const_mul 2)).mul hFt)
  obtain ⟨D₁, hD1, b1⟩ := decay (Y := min Y a) (b := b) cA hC (fun y hy t ht => by
    simp only [hA, h.one y (hy.trans (min_le_right _ _)), one_mul]; exact (hb y (hy.trans (min_le_left _ _)) t ht).1) (fun y hy t => by simp only [hA, h.zero y hy, zero_mul])
  obtain ⟨D₂, hD2, b2⟩ := decay (Y := min Y a) (b := b) cB (C := |σ| * C) (by positivity) (fun y hy t ht => by
    have := hy.trans (min_le_right _ _)
    simp only [hB, h.one y this, h.d_one this, one_mul, mul_zero, zero_mul, add_zero]
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb y (hy.trans (min_le_left _ _)) t ht).2.1 (abs_nonneg σ)) (fun y hy t => by simp only [hB, h.zero y hy, h.d_zero hy]; ring)
  -- the cutoff at `-∞`
  obtain ⟨ζ, m, hζ, z1, z2, z3, z4⟩ := exists_cut
  have hm : 0 ≤ m := (abs_nonneg _).trans (z4 0)
  -- a bound of `χ ∂ₜF` for negative `y`
  obtain ⟨M, hM0, hM⟩ : ∃ M, 0 ≤ M ∧ ∀ y ≤ 0, ∀ t ∈ Icc 0 Real.pi, |χ y * Ft (y, t)| ≤ M := by
    obtain ⟨M, hM⟩ := ((isCompact_Icc (a := min (min Y a) 0) (b := 0)).prod (isCompact_Icc (a := 0) (b := Real.pi))).exists_bound_of_continuousOn (hχc.mul hFt).continuousOn
    refine ⟨max C M, le_max_of_le_left hC, fun y hy t ht => ?_⟩
    rcases le_total y (min (min Y a) 0) with h1 | h1
    · have h2 := h1.trans (min_le_left _ _)
      rw [h.one y (h2.trans (min_le_right _ _)), one_mul]
      exact (hb y (h2.trans (min_le_left _ _)) t ht).2.2.trans (le_max_left _ _)
    · exact (hM (y, t) ⟨⟨h1, hy⟩, ht⟩).trans (le_max_right _ _)
  let w : ℕ → ℝ → ℝ := fun n y => ζ (-(y / (n + 1)) - 1)
  have hn : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  have wd : ∀ n y, HasDerivAt (w n) (deriv ζ (-(y / (n + 1)) - 1) * (-(1 / (n + 1)))) y := fun n y => by
    have h1 : HasDerivAt (fun y : ℝ => -(y / (n + 1)) - 1) (-(1 / (n + 1))) y := (((hasDerivAt_id y).div_const _).neg).sub_const 1
    exact (hζ.differentiable (by simp) _).hasDerivAt.comp y h1
  have ws : ∀ n, ContDiff ℝ ∞ (w n) := fun n => hζ.comp (by fun_prop)
  have w1 : ∀ (n : ℕ) y, -(n + 1 : ℝ) ≤ y → w n y = 1 := fun n y hy => z1 _ (by
    have : -1 ≤ y / (n + 1) := by rw [le_div_iff₀ (hn n)]; linarith
    linarith)
  have w2 : ∀ (n : ℕ) y, y ≤ -(2 * (n + 1 : ℝ)) → w n y = 0 := fun n y hy => z2 _ (by
    have : y / (n + 1) ≤ -2 := by rw [div_le_iff₀ (hn n)]; linarith
    linarith)
  have hF1 : ∀ n, ContDiff ℝ ∞ fun p : ℝ × ℝ => (w n p.1 * χ p.1) * F p := fun n =>
    (((ws n).mul h.smooth).comp contDiff_fst).mul hF
  have core : ∀ n, IsRightCore (Even lam) fun p : ℝ × ℝ => (w n p.1 * χ p.1) * F p := fun n => by
    refine ⟨hF1 n, ⟨2 * (n + 1) + |b|, fun s t _ hs => ?_⟩, fun s => by simp only [h0, mul_zero], fun hc s => by simp only [hπ hc, mul_zero]⟩
    rcases le_total 0 s with h1 | h1
    · rw [abs_of_nonneg h1] at hs
      simp only [h.zero s (by linarith [le_abs_self b, hn n]), mul_zero, zero_mul]
    · rw [abs_of_nonpos h1] at hs
      simp only [w2 n s (by linarith [abs_nonneg b]), zero_mul]
  have op : ∀ n s t, endOp (rightV lam) (fun p : ℝ × ℝ => (w n p.1 * χ p.1) * F p) (s, t) = w n s * B (s, t) + 2 * deriv (w n) s * (χ s * Ft (s, t)) := fun n s t => by
    rw [endOp_mul (rightV lam) ((ws n).mul h.smooth) hF, he, ft_eq hF hd, show deriv (fun x => w n x * χ x) s = _ from ((wd n s).mul (h.hd s)).deriv, (wd n s).deriv]
    simp only [hB]; ring
  have L1 := memLp_weight cA (D := D₁) fun p hp => b1 p.1 p.2 (Ioo_subset_Icc_self hp.2)
  have L2 := memLp_weight cB (D := D₂) fun p hp => b2 p.1 p.2 (Ioo_subset_Icc_self hp.2)
  refine ⟨(L1.toLp _, L2.toLp _), ?_, L1.coeFn_toLp, L2.coeFn_toLp⟩
  have near : ∀ n s, |w n s - 1| ≤ 2 := fun n s => by
    have := abs_le.1 (z3 (-(s / (n + 1)) - 1))
    exact abs_le.2 ⟨by simp only [w]; linarith [this.1], by simp only [w]; linarith [this.2]⟩
  have far : ∀ s : ℝ, ∀ᶠ n : ℕ in atTop, -(n + 1 : ℝ) < s := fun s => by
    filter_upwards [eventually_ge_atTop ⌈|s|⌉₊] with n h1
    have := (Nat.le_ceil |s|).trans (Nat.cast_le.2 h1)
    linarith [neg_abs_le s]
  have dz : ∀ (n : ℕ) s, -(n + 1 : ℝ) < s → deriv (w n) s = 0 := fun n s hs => by
    have : w n =ᶠ[𝓝 s] fun _ => 1 := by filter_upwards [(isOpen_lt continuous_const continuous_id).mem_nhds hs] with y hy using w1 n y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  have dz' : ∀ (n : ℕ) s, s < -(2 * (n + 1 : ℝ)) → deriv (w n) s = 0 := fun n s hs => by
    have : w n =ᶠ[𝓝 s] fun _ => 0 := by filter_upwards [(isOpen_lt continuous_id continuous_const).mem_nhds hs] with y hy using w2 n y (le_of_lt hy)
    rw [this.deriv_eq, deriv_const]
  have T1 : Tendsto (fun n => (memLp_core (core n)).toLp _) atTop (𝓝 (L1.toLp _)) := by
    refine tendsto_of_weight (D := 2 * D₁) (fun n => (hF1 n).continuous) cA (fun n p hp => ?_) (fun p hp => ?_) (fun n => (memLp_core (core n)).coeFn_toLp) L1.coeFn_toLp
    · rw [show w n p.1 * χ p.1 * F p - A p = (w n p.1 - 1) * A p by simp only [hA]; ring, abs_mul, mul_div_assoc]
      exact mul_le_mul (near n p.1) (b1 p.1 p.2 (Ioo_subset_Icc_self hp.2)) (abs_nonneg _) (by norm_num)
    · filter_upwards [far p.1] with n h1
      simp only [hA, w1 n p.1 h1.le, one_mul]
  have T2 : Tendsto (fun n => (memLp_endOp lam (core n)).toLp _) atTop (𝓝 (L2.toLp _)) := by
    refine tendsto_of_weight (D := 2 * D₂ + 6 * m * M) (fun n => continuous_endOp lam (hF1 n)) cB (fun n p hp => ?_) (fun p hp => ?_)
      (fun n => (memLp_endOp lam (core n)).coeFn_toLp) L2.coeFn_toLp
    · have ht := Ioo_subset_Icc_self hp.2
      rw [show p = (p.1, p.2) from rfl, op, show w n p.1 * B (p.1, p.2) + 2 * deriv (w n) p.1 * (χ p.1 * Ft (p.1, p.2)) - B (p.1, p.2) =
        (w n p.1 - 1) * B (p.1, p.2) + 2 * deriv (w n) p.1 * (χ p.1 * Ft (p.1, p.2)) by ring, add_div, mul_div_assoc]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (near n p.1) (b2 p.1 p.2 ht) (abs_nonneg _) (by norm_num)
      · have h9 : (0 : ℝ) < 1 + |p.1| := by positivity
        by_cases h1 : -(n + 1 : ℝ) < p.1
        · rw [dz n _ h1]; simp only [mul_zero, zero_mul, abs_zero]; positivity
        by_cases h2 : p.1 < -(2 * (n + 1 : ℝ))
        · rw [dz' n _ h2]; simp only [mul_zero, zero_mul, abs_zero]; positivity
        push Not at h1 h2
        have h3 : p.1 ≤ 0 := by linarith [hn n]
        have h4 : 1 + |p.1| ≤ 3 * (n + 1 : ℝ) := by
          rw [abs_of_nonpos h3]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
        have h5 : |deriv (w n) p.1| ≤ m * (3 / (1 + |p.1|)) := by
          rw [(wd n p.1).deriv, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 (hn n))]
          refine mul_le_mul (z4 _) ?_ (by positivity) hm
          rw [div_le_div_iff₀ (hn n) h9]; linarith
        rw [abs_mul, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
        calc _ ≤ 2 * (m * (3 / (1 + |p.1|))) * M := by gcongr; exact hM _ h3 _ ht
          _ = _ := by ring
    · filter_upwards [far p.1] with n h1
      rw [show p = (p.1, p.2) from rfl, op, w1 n p.1 h1.le, dz n _ h1]; ring
  refine (Submodule.isClosed_topologicalClosure _).mem_of_tendsto (T1.prodMk_nhds T2) (Eventually.of_forall fun n => ?_)
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨_, core n, (memLp_core (core n)).coeFn_toLp, (memLp_endOp lam (core n)).coeFn_toLp⟩)

/-- **The cutoff of `G`.** -/
theorem cutG (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (hd : ∀ s t, HasDerivAt (fun t => G (s, t)) (Gt (s, t)) t)
    (he : ∀ s t, endOp (rightV lam) G (s, t) = σ * F (s, t)) (hπ : ¬Even lam → ∀ s, G (s, Real.pi) = 0) (hC : 0 ≤ C)
    (hb : ∀ y ≤ Y, ∀ t ∈ Icc 0 Real.pi, |F (y, t)| ≤ C * Real.exp y ∧ |G (y, t)| ≤ C * Real.exp y) (h : Cut χ a b) :
    ∃ u v : Cyl univ, u =ᵐ[volume.restrict (cyl univ)] (fun p => χ p.1 * G p) ∧
      v =ᵐ[volume.restrict (cyl univ)] (fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p) ∧
      ∀ x ∈ rightGraph lam, inner ℝ x.2 u = inner ℝ x.1 v := by
  have hχc : Continuous fun p : ℝ × ℝ => χ p.1 := h.smooth.continuous.comp continuous_fst
  have hχc' : Continuous fun p : ℝ × ℝ => deriv χ p.1 := h.cont'.comp continuous_fst
  have hGt : Continuous Gt := by
    have : Gt = fun p => fderiv ℝ G p (0, 1) := funext fun p => (ft_eq hG hd p.1 p.2).symm
    rw [this]
    exact ((hG.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const).continuous
  set A : ℝ × ℝ → ℝ := fun p => χ p.1 * G p with hA
  set B : ℝ × ℝ → ℝ := fun p => σ * (χ p.1 * F p) + 2 * deriv χ p.1 * Gt p with hB
  have sA : ContDiff ℝ ∞ A := (h.smooth.comp contDiff_fst).mul hG
  have cA := sA.continuous
  have cB : Continuous B := ((hχc.mul hF.continuous).const_mul σ).add (((hχc'.const_mul 2)).mul hGt)
  obtain ⟨D₁, hD1, b1⟩ := decay (Y := min Y a) (b := b) cA hC (fun y hy t ht => by
    simp only [hA, h.one y (hy.trans (min_le_right _ _)), one_mul]; exact (hb y (hy.trans (min_le_left _ _)) t ht).2) (fun y hy t => by simp only [hA, h.zero y hy, zero_mul])
  obtain ⟨D₂, hD2, b2⟩ := decay (Y := min Y a) (b := b) cB (C := |σ| * C) (by positivity) (fun y hy t ht => by
    have := hy.trans (min_le_right _ _)
    simp only [hB, h.one y this, h.d_one this, one_mul, mul_zero, zero_mul, add_zero]
    rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hb y (hy.trans (min_le_left _ _)) t ht).1 (abs_nonneg σ)) (fun y hy t => by simp only [hB, h.zero y hy, h.d_zero hy]; ring)
  have L1 := memLp_weight cA (D := D₁) fun p hp => b1 p.1 p.2 (Ioo_subset_Icc_self hp.2)
  have L2 := memLp_weight cB (D := D₂) fun p hp => b2 p.1 p.2 (Ioo_subset_Icc_self hp.2)
  refine ⟨L1.toLp _, L2.toLp _, L1.coeFn_toLp, L2.coeFn_toLp, graph_test ?_⟩
  rintro x ⟨φ, h1, h2, h3⟩
  have s1 : ContDiff ℝ ∞ fun q => fderiv ℝ A q (0, 1) := (sA.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have s2 : ContDiff ℝ ∞ fun q => fderiv ℝ (fun q => fderiv ℝ A q (0, 1)) q (1, 0) := (s1.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const
  have key := weak (lam := lam) (Z := A) cA s1.continuous s2.continuous
    (fun s t => (sA.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))
    (fun s t => (s1.differentiable (by simp) (s, t)).hasFDerivAt.comp_hasDerivAt (f := fun s : ℝ => (s, t)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))
    (closed := Even lam) (fun hc s => by simp only [hA, hπ hc, mul_zero]) h1
  rw [Right.inner_eq, Right.inner_eq]
  refine (integral_congr_ae ?_).trans (key.trans (integral_congr_ae ?_))
  · filter_upwards [h3, L1.coeFn_toLp] with p a1 a2
    rw [a1, a2]
  · filter_upwards [h2, L2.coeFn_toLp] with p a1 a2
    rw [a1, a2, ← mixed_eq sA, ← endOp, show p = (p.1, p.2) from rfl, endOp_mul (rightV lam) h.smooth hG, he, ft_eq hG hd]
    simp only [hB]; ring

end ZeroWaves.RightC
