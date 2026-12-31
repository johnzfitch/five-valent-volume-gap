/-
"The Sharp Five-Valent Gap at Common Spin One Half", the proof of Lemma 3.2 for one end: a coefficient `f` on
the half-line, a coefficient `E` close to it on `(0, T)`, and the angles at `T`.
-/
import SharpHalfGap.LemmaLinear
import SharpHalfGap.LemmaCoefs
import SharpHalfGap.LemmaApproxL

namespace SharpHalfGap

open MeasureTheory Set Filter Topology

/-- `lim_{x → ∞} (θ(x) - ω x)` for the angle with coefficient `f`. -/
noncomputable def endPhase (c f : ℝ → ℝ) (w : ℝ) : ℝ := limUnder atTop fun x => angle c f w x - w * x

namespace Coef

variable {c c' E f : ℝ → ℝ} {w w' W : ℝ}

theorem endPhase_tendsto (hf : Coef f) (hc : Trig c c') (w : ℝ) :
    Tendsto (fun x => angle c f w x - w * x) atTop (𝓝 (endPhase c f w)) := by
  obtain ⟨δ, h, -⟩ := hf.angle_limit hc (le_refl |w|)
  unfold endPhase; rwa [h.limUnder_eq]

lemma endPhase_rate (hf : Coef f) (hc : Trig c c') (hw : |w| ≤ W) {x : ℝ} (hx : 0 ≤ x) :
    |angle c f w x - w * x - endPhase c f w| ≤ cA W * ∫ s in Ioi x, en f s := by
  obtain ⟨δ, h, h2⟩ := hf.angle_limit hc hw
  unfold endPhase; rw [h.limUnder_eq]; exact h2 x hx

lemma endPhase_lip (hf : Coef f) (hc : Trig c c') (hw : |w| ≤ W) (hw' : |w'| ≤ W) :
    |endPhase c f w - endPhase c f w'| ≤ cA W * (∫ s in Ioi 0, (1 + s) * en f s) * gr f W * |w - w'| := by
  refine le_of_tendsto ((hf.endPhase_tendsto hc w).sub (hf.endPhase_tendsto hc w')).abs ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  exact hf.angle_lip hc hw hw' hx

theorem endPhase_continuous (hf : Coef f) (hc : Trig c c') : Continuous (endPhase c f) := by
  rw [continuous_iff_continuousAt]
  intro w
  have h : ∀ᶠ w' in 𝓝 w, |endPhase c f w' - endPhase c f w| ≤
      cA (|w| + 1) * (∫ s in Ioi 0, (1 + s) * en f s) * gr f (|w| + 1) * |w' - w| := by
    filter_upwards [Metric.closedBall_mem_nhds w one_pos] with w' h
    have h : |w' - w| ≤ 1 := by rwa [Metric.mem_closedBall, Real.dist_eq] at h
    have := abs_sub_abs_le_abs_sub w' w
    exact hf.endPhase_lip hc (by linarith) (by linarith)
  have ht : Tendsto (fun w' => cA (|w| + 1) * (∫ s in Ioi 0, (1 + s) * en f s) * gr f (|w| + 1) * |w' - w|)
      (𝓝 w) (𝓝 0) := by
    have : Continuous fun w' => cA (|w| + 1) * (∫ s in Ioi 0, (1 + s) * en f s) * gr f (|w| + 1) * |w' - w| := by
      fun_prop
    simpa using this.tendsto w
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) h ht

theorem endPhase_zero (hf : Coef f) (hc : Trig c c') : endPhase c f 0 = 0 := by
  refine tendsto_nhds_unique (hf.endPhase_tendsto hc 0) ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with x hx
  have h := ((hf.angle_sol hc 0).2 x hx).2
  rw [h]; simp [angRhs]

/-- The cut of a coefficient at `T`. -/
lemma cut (hE : Coef E) (T : ℝ) : Coef ((Ioo 0 T).indicator E) := by
  refine ⟨hE.meas.indicator measurableSet_Ioo, ?_⟩
  have hm := hE.meas.indicator (measurableSet_Ioo (a := (0 : ℝ)) (b := T))
  refine Integrable.mono' hE.int (by unfold en; fun_prop : Measurable _).aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  have h0 := en_nonneg E x
  by_cases h : x ∈ Ioo 0 T
  · unfold en; rw [indicator_of_mem h, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  · unfold en at h0 ⊢; rw [indicator_of_notMem h]; simp; positivity

lemma errF_int (hE : Coef E) (hf : Coef f) {T : ℝ} (hT : 0 ≤ T) : IntervalIntegrable (errF E f) volume 0 T := by
  refine ((ii hE.int_en hT).add (ii hf.int_en hT)).mono_fun'
    (errF_measurable hE.meas hf.meas).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_of_nonneg (errF_nonneg _ _ _)]
  unfold en errF
  have a := abs_sub (E s) (f s)
  have b := abs_sub (E s ^ 2) (f s ^ 2)
  rw [abs_of_nonneg (sq_nonneg (E s)), abs_of_nonneg (sq_nonneg (f s))] at b
  linarith

/-- The first moment of the cut coefficient. -/
lemma cut_moment (hE : Coef E) (hf : Coef f) {T : ℝ} (hT : 0 ≤ T) :
    ∫ s in Ioi 0, (1 + s) * en ((Ioo 0 T).indicator E) s ≤
      (∫ s in Ioi 0, (1 + s) * en f s) + (1 + T) * ∫ s in 0..T, errF E f s := by
  have i1 := hE.errF_int hf hT
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT, ← integrable_indicator_iff measurableSet_Ioc] at i1
  have i2 : IntegrableOn (fun s => (1 + T) * (Ioc 0 T).indicator (errF E f) s) (Ioi 0) :=
    (i1.const_mul _).integrableOn
  have e : ∫ s in Ioi 0, (1 + T) * (Ioc 0 T).indicator (errF E f) s = (1 + T) * ∫ s in 0..T, errF E f s := by
    rw [integral_const_mul, intervalIntegral.integral_of_le hT, setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.2 Ioc_subset_Ioi_self]
  rw [← e, ← integral_add hf.int_one i2]
  refine setIntegral_mono_on (hE.cut T).int_one (hf.int_one.add i2) measurableSet_Ioi fun s hs => ?_
  have hs : (0 : ℝ) < s := hs
  have h0 := en_nonneg f s
  by_cases h : s ∈ Ioo 0 T
  · have h1 := errF_nonneg E f s
    rw [indicator_of_mem (Ioo_subset_Ioc_self h)]
    have h2 : en ((Ioo 0 T).indicator E) s ≤ en f s + errF E f s := by
      unfold en errF; rw [indicator_of_mem h]
      have a := abs_sub_abs_le_abs_sub (E s) (f s)
      have b := le_abs_self (E s ^ 2 - f s ^ 2)
      linarith
    have h3 : (1 + s) * errF E f s ≤ (1 + T) * errF E f s := by gcongr; exact h.2.le
    nlinarith
  · have : en ((Ioo 0 T).indicator E) s = 0 := by unfold en; rw [indicator_of_notMem h]; simp
    rw [this, mul_zero]
    have : 0 ≤ (Ioc 0 T).indicator (errF E f) s := indicator_nonneg (fun _ _ => errF_nonneg _ _ _) s
    positivity

/-- The derivative in the frequency at `T`. -/
lemma deriv_bound (hE : Coef E) (hf : Coef f) (hc : Trig c c') (hw : |w| ≤ W) {T Q : ℝ} (hT : 0 ≤ T)
    (hQ : (1 + T) * ∫ s in 0..T, errF E f s ≤ Q) :
    |deriv (fun w => angle c E w T - w * T) w| ≤ cA (W + 1) * ((∫ s in Ioi 0, (1 + s) * en f s) + Q) *
      Real.exp (cA (W + 1) * ((∫ s in Ioi 0, (1 + s) * en f s) + Q)) := by
  have h0 : 0 ≤ W := (abs_nonneg w).trans hw
  have hW := cA_nonneg (show 0 ≤ W + 1 by linarith)
  have hE' := hE.cut T
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ s in Ioi 0, (1 + s) * en ((Ioo 0 T).indicator E) s := ⟨_, rfl⟩
  have m1 : m ≤ (∫ s in Ioi 0, (1 + s) * en f s) + Q := by
    rw [hm]; linarith [hE.cut_moment hf hT]
  have m0 : 0 ≤ m := by
    rw [hm]; exact setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) => by
      have := en_nonneg ((Ioo 0 T).indicator E) s; positivity
  have m2 : ∫ s in Ioi 0, en ((Ioo 0 T).indicator E) s ≤ m := by
    rw [hm]
    exact setIntegral_mono_on hE'.int_en hE'.int_one measurableSet_Ioi fun s (hs : 0 < s) =>
      le_mul_of_one_le_left (en_nonneg _ s) (by linarith)
  have hg : gr ((Ioo 0 T).indicator E) (W + 1) ≤
      Real.exp (cA (W + 1) * ((∫ s in Ioi 0, (1 + s) * en f s) + Q)) := by
    unfold gr; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (m2.trans m1) hW)
  have e : ∀ w, angle c E w T = angle c ((Ioo 0 T).indicator E) w T := fun w =>
    hE.angle_congr hE' hc w (fun s hs => (indicator_of_mem hs E).symm) ⟨hT, le_rfl⟩
  rw [← Real.norm_eq_abs]
  have m3 := m0.trans m1
  refine norm_deriv_le_of_lip' (by positivity) ?_
  filter_upwards [Metric.closedBall_mem_nhds w one_pos] with w' h
  have h : |w' - w| ≤ 1 := by rwa [Metric.mem_closedBall, Real.dist_eq] at h
  have := abs_sub_abs_le_abs_sub w' w
  rw [Real.norm_eq_abs, Real.norm_eq_abs, e, e]
  refine (hE'.angle_lip hc (W := W + 1) (by linarith) (by linarith) hT).trans ?_
  rw [← hm]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  exact mul_le_mul (mul_le_mul_of_nonneg_left m1 hW) hg (Real.exp_pos _).le (by positivity)

/-- `∫_x^∞ (|f| + f²) = O(e^{-x})`. -/
lemma tail_all (hf : Coef f) (h : ∀ y, 1 / 4 ≤ y → |f y| ≤ 5 * Real.exp (-y)) :
    ∃ C, 0 ≤ C ∧ ∀ x, 0 ≤ x → ∫ s in Ioi x, en f s ≤ C * Real.exp (-x) := by
  have J0 : 0 ≤ ∫ s in Ioi 0, en f s := setIntegral_nonneg measurableSet_Ioi fun s _ => en_nonneg f s
  refine ⟨30 + 2 * ∫ s in Ioi 0, en f s, by linarith, fun x hx => ?_⟩
  have e0 := Real.exp_pos (-x)
  rcases le_total (1 / 4) x with h1 | h1
  · refine (tail_le hf h h1).trans ?_; nlinarith
  · have h2 : ∫ s in Ioi x, en f s ≤ ∫ s in Ioi 0, en f s :=
      setIntegral_mono_set hf.int_en (Eventually.of_forall fun s => en_nonneg f s)
        (Ioi_subset_Ioi hx).eventuallyLE
    have h3 := Real.add_one_le_exp (-x)
    nlinarith [mul_le_mul_of_nonneg_left (show 1 / 2 ≤ Real.exp (-x) by linarith) J0]

end Coef

lemma log_sqrt_facts {p : ℝ} (hp : 2 ≤ p) : 1 / √p ≤ 2 * (Real.log p / √p) ∧ 1 / p ≤ 1 / √p ∧
    (3 + Real.log p) * (Real.log p / √p) ≤ 24 ∧ 0 < Real.log p / √p := by
  have l1 := Real.log_two_gt_d9
  have l2 := Real.log_le_log (by norm_num) hp
  have s0 : 0 < √p := Real.sqrt_pos.2 (by linarith)
  have s1 : √p * √p = p := Real.mul_self_sqrt (by linarith)
  have s2 : 1 ≤ √p := Real.one_le_sqrt.2 (by linarith)
  obtain ⟨r, hr⟩ : ∃ r, r = √(√p) := ⟨_, rfl⟩
  have r0 : 0 < r := by rw [hr]; exact Real.sqrt_pos.2 s0
  have r1 : r * r = √p := by rw [hr]; exact Real.mul_self_sqrt s0.le
  have hl : Real.log p ≤ 4 * (r - 1) := by
    have h := Real.log_le_sub_one_of_pos r0
    have e : Real.log p = 4 * Real.log r := by
      rw [show p = r ^ 4 by rw [← s1, ← r1]; ring, Real.log_pow]; norm_num
    linarith
  refine ⟨?_, ?_, ?_, div_pos (by linarith) s0⟩
  · rw [← mul_div_assoc]; gcongr; linarith
  · exact one_div_le_one_div_of_le s0 (by nlinarith)
  · rw [← mul_div_assoc, div_le_iff₀ s0, ← r1]
    nlinarith

/-- **One end.** -/
theorem one_end {c c' f : ℝ → ℝ} (hf : Coef f) (hc : Trig c c')
    (hexp : ∀ y, 1 / 4 ≤ y → |f y| ≤ 5 * Real.exp (-y)) (K₁ : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    ∃ K, 0 ≤ K ∧ ∀ (E : ℝ → ℝ) (T p : ℝ), Coef E → 2 ≤ p → 0 ≤ T → (Real.log p - 1) / 2 ≤ T →
      T ≤ (Real.log p + 2) / 2 → ∫ s in 0..T, errF E f s ≤ K₁ * (Real.log p / √p) → ∀ w, |w| ≤ W →
      |angle c E w T - w * T - endPhase c f w| ≤ K * (Real.log p / √p) ∧
      |deriv (fun w => angle c E w T - w * T) w| ≤ K := by
  obtain ⟨C, hC0, hC⟩ := hf.tail_all hexp
  have hA := cA_nonneg hW
  have hg : 0 ≤ Coef.gr f W := (Real.exp_pos _).le
  obtain ⟨R, hR⟩ : ∃ R, R = cA (W + 1) * ((∫ s in Ioi 0, (1 + s) * en f s) + 24 * |K₁|) *
      Real.exp (cA (W + 1) * ((∫ s in Ioi 0, (1 + s) * en f s) + 24 * |K₁|)) := ⟨_, rfl⟩
  refine ⟨cA W * |K₁| * Coef.gr f W + cA W * C * 4 + |R|, by positivity, ?_⟩
  intro E T p hE hp hT hT1 hT2 herr w hw
  obtain ⟨n1, n2, n3, n4⟩ := log_sqrt_facts hp
  have hl : 0 < Real.log p := Real.log_pos (by linarith)
  have herr' : ∫ s in 0..T, errF E f s ≤ |K₁| * (Real.log p / √p) :=
    herr.trans (mul_le_mul_of_nonneg_right (le_abs_self _) n4.le)
  constructor
  · have h1 := hE.angle_coef hf hc hw hT
    have h2 := hf.endPhase_rate hc hw hT
    have h3 := hC T hT
    have h4 : Real.exp (-T) ≤ 4 * (Real.log p / √p) := by
      have a : Real.exp (-T) ≤ Real.exp (1 / 2 - Real.log p / 2) := Real.exp_le_exp.2 (by linarith)
      have b : Real.exp (1 / 2 - Real.log p / 2) = Real.exp (1 / 2) * (1 / √p) := by
        rw [Real.exp_sub, Real.exp_half (Real.log p), Real.exp_log (by linarith)]; ring
      have d : Real.exp (1 / 2) ≤ 2 := by
        have := Real.exp_one_lt_d9
        have e : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_pos (1 / 2)]
      rw [b] at a
      have q : 0 ≤ 1 / √p := by positivity
      nlinarith
    have h5 : cA W * (∫ s in 0..T, (|E s - f s| + |E s ^ 2 - f s ^ 2|)) * Coef.gr f W ≤
        cA W * |K₁| * Coef.gr f W * (Real.log p / √p) := by
      calc _ ≤ cA W * (|K₁| * (Real.log p / √p)) * Coef.gr f W :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left herr' hA) hg
        _ = _ := by ring
    have h6 : cA W * ∫ s in Ioi T, en f s ≤ cA W * C * 4 * (Real.log p / √p) := by
      calc _ ≤ cA W * (C * (4 * (Real.log p / √p))) :=
            mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left h4 hC0)) hA
        _ = _ := by ring
    have h7 : 0 ≤ |R| * (Real.log p / √p) := by positivity
    have h8 := abs_add_le (angle c E w T - angle c f w T) (angle c f w T - w * T - endPhase c f w)
    rw [show angle c E w T - angle c f w T + (angle c f w T - w * T - endPhase c f w) =
      angle c E w T - w * T - endPhase c f w by ring] at h8
    nlinarith
  · have hQ : (1 + T) * ∫ s in 0..T, errF E f s ≤ 24 * |K₁| := by
      calc _ ≤ (3 + Real.log p) * (|K₁| * (Real.log p / √p)) :=
            mul_le_mul (by linarith) herr' (intervalIntegral.integral_nonneg hT fun s _ => errF_nonneg _ _ _)
              (by linarith)
        _ = |K₁| * ((3 + Real.log p) * (Real.log p / √p)) := by ring
        _ ≤ |K₁| * 24 := mul_le_mul_of_nonneg_left n3 (abs_nonneg _)
        _ = _ := by ring
    have h1 := hE.deriv_bound hf hc hw hT hQ
    rw [← hR] at h1
    have h2 := le_abs_self R
    have h3 : 0 ≤ cA W * |K₁| * Coef.gr f W + cA W * C * 4 := by positivity
    linarith

end SharpHalfGap
