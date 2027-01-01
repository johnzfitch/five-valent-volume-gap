/-
Compactness of the finite operators in the half-strip, part 9: weak limits in `L²` of the half-strip. A weakly convergent sequence passes
to the limit against multipliers that converge almost everywhere and are dominated; and it converges strongly if it converges
almost everywhere, is bounded on bounded strips and has small tails.
-/
import HalfStrip.CompactPoint
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

namespace HalfStrip

open MeasureTheory Set Filter Topology

/-- Bounded sequences have weakly convergent subsequences. -/
theorem weak_sub {f : ℕ → H} {A : ℝ} (hf : ∀ k, ‖f k‖ ≤ A) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ F : H, ∀ y, Tendsto (fun k => inner ℝ (f (ψ k)) y) atTop (𝓝 (inner ℝ F y)) := by
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by norm_num⟩
  have : TopologicalSpace.SeparableSpace H := inferInstance
  let T : H → WeakDual ℝ H := fun x => StrongDual.toWeakDual (InnerProductSpace.toDual ℝ H x)
  have h1 : ∀ k, T (f k) ∈ WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) A := fun k => by
    rw [mem_preimage, mem_closedBall_zero_iff]
    change ‖InnerProductSpace.toDual ℝ H (f k)‖ ≤ A
    rw [LinearIsometryEquiv.norm_map]; exact hf k
  obtain ⟨g, -, ψ, hψ, hg⟩ := WeakDual.isSeqCompact_closedBall ℝ H 0 A h1
  refine ⟨ψ, hψ, (InnerProductSpace.toDual ℝ H).symm (WeakDual.toStrongDual g), fun y => ?_⟩
  have h2 := ((WeakDual.eval_continuous (𝕜 := ℝ) y).tendsto g).comp hg
  rw [InnerProductSpace.toDual_symm_apply]
  exact h2

lemma ae_strip {P : ℝ × ℝ → Prop} (h : ∀ p ∈ strip, P p) : ∀ᵐ p ∂(volume.restrict strip), P p :=
  (ae_restrict_mem meas_strip).mono h

/-- A bounded function on a bounded strip is square integrable. -/
lemma memLp_bs {φ : ℝ × ℝ → ℝ} {C T : ℝ} (hm : AEStronglyMeasurable φ (volume.restrict strip))
    (hb : ∀ᵐ p ∂(volume.restrict strip), |φ p| ≤ (bs T).indicator (fun _ => C) p) : MemLp φ 2 (volume.restrict strip) := by
  have h1 : MemLp ((bs T).indicator fun _ => C) 2 (volume.restrict strip) :=
    memLp_indicator_const 2 (meas_bs T).nullMeasurableSet C (.inr ((Measure.restrict_apply_le _ _).trans_lt (bs_vol T).lt_top).ne)
  exact h1.mono hm (hb.mono fun p hp => by rw [Real.norm_eq_abs, Real.norm_eq_abs]; exact hp.trans (le_abs_self _))

lemma inner_eq (f : H) {φ : ℝ × ℝ → ℝ} (h : MemLp φ 2 (volume.restrict strip)) :
    inner ℝ f h.toLp = ∫ p in strip, f p * φ p := by
  rw [L2.inner_def]
  refine integral_congr_ae (h.coeFn_toLp.mono fun p hp => ?_)
  simp only [hp]; rw [real_inner_comm]; simp [mul_comm]

/-- Weak limits against bounded multipliers with a bounded support. -/
theorem weak_bdd {f : ℕ → H} {F : H} {A C T : ℝ} (hf : ∀ k, ‖f k‖ ≤ A)
    (hw : ∀ y, Tendsto (fun k => inner ℝ (f k) y) atTop (𝓝 (inner ℝ F y))) {φ : ℕ → ℝ × ℝ → ℝ} {φ₀ : ℝ × ℝ → ℝ}
    (hm : ∀ k, AEStronglyMeasurable (φ k) (volume.restrict strip))
    (hb : ∀ k, ∀ᵐ p ∂(volume.restrict strip), |φ k p| ≤ (bs T).indicator (fun _ => C) p)
    (hl : ∀ᵐ p ∂(volume.restrict strip), Tendsto (fun k => φ k p) atTop (𝓝 (φ₀ p))) :
    Tendsto (fun k => ∫ p in strip, f k p * φ k p) atTop (𝓝 (∫ p in strip, F p * φ₀ p)) := by
  have hm0 : AEStronglyMeasurable φ₀ (volume.restrict strip) := aestronglyMeasurable_of_tendsto_ae atTop hm hl
  have hb0 : ∀ᵐ p ∂(volume.restrict strip), |φ₀ p| ≤ (bs T).indicator (fun _ => C) p := by
    filter_upwards [hl, ae_all_iff.2 hb] with p h1 h2
    exact le_of_tendsto h1.abs (Eventually.of_forall h2)
  have m := fun k => memLp_bs (hm k) (hb k)
  have m0 := memLp_bs hm0 hb0
  have hs : Tendsto (fun k => ‖(m k).toLp - m0.toLp‖ ^ 2) atTop (𝓝 0) := by
    have e : ∀ k, ‖(m k).toLp - m0.toLp‖ ^ 2 = ∫ p in strip, (φ k p - φ₀ p) ^ 2 := fun k => by
      refine norm_sq_eq _ ?_
      filter_upwards [Lp.coeFn_sub (m k).toLp m0.toLp, (m k).coeFn_toLp, m0.coeFn_toLp] with p h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    simp_rw [e]
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict strip) (F := fun k p => (φ k p - φ₀ p) ^ 2)
      (f := fun _ => (0 : ℝ)) ((bs T).indicator fun _ => (2 * C) ^ 2) (fun k => ((hm k).sub hm0).pow 2)
      ((integrable_indicator_iff (meas_bs T)).2 (integrableOn_const
        ((Measure.restrict_apply_le _ _).trans_lt (bs_vol T).lt_top).ne)) (fun k => ?_) ?_
    · simpa using this
    · filter_upwards [hb k, hb0] with p h1 h2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      by_cases hp : p ∈ bs T
      · rw [indicator_of_mem hp] at *
        rw [abs_le] at h1 h2
        exact sq_le_sq' (by linarith) (by linarith)
      · rw [indicator_of_notMem hp] at *
        rw [abs_nonpos_iff.1 h1, abs_nonpos_iff.1 h2]; simp
    · filter_upwards [hl] with p hp
      simpa using (hp.sub_const (φ₀ p)).pow 2
  have hs' : Tendsto (fun k => ‖(m k).toLp - m0.toLp‖) atTop (𝓝 0) := by
    have := hs.sqrt
    rw [Real.sqrt_zero] at this
    exact this.congr fun k => Real.sqrt_sq (norm_nonneg _)
  have h1 : Tendsto (fun k => inner ℝ (f k) ((m k).toLp - m0.toLp)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun k => A * ‖(m k).toLp - m0.toLp‖) (fun k => ?_) (by simpa using hs'.const_mul A)
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hf k) (norm_nonneg _))
  have h2 := h1.add (hw m0.toLp)
  rw [zero_add, inner_eq] at h2
  refine h2.congr fun k => ?_
  rw [inner_sub_right, inner_eq, sub_add_cancel]

/-- **Weak limits against dominated multipliers.** The multipliers are bounded by a fixed finite function, and the products by an
integrable function. -/
theorem weak_dom {f : ℕ → H} {F : H} {A T : ℝ} (hf : ∀ k, ‖f k‖ ≤ A)
    (hw : ∀ y, Tendsto (fun k => inner ℝ (f k) y) atTop (𝓝 (inner ℝ F y))) {φ : ℕ → ℝ × ℝ → ℝ} {φ₀ r g : ℝ × ℝ → ℝ}
    (hm : ∀ k, Measurable (φ k)) (hr : Measurable r)
    (hb : ∀ k, ∀ᵐ p ∂(volume.restrict strip), |φ k p| ≤ (bs T).indicator r p)
    (hl : ∀ᵐ p ∂(volume.restrict strip), Tendsto (fun k => φ k p) atTop (𝓝 (φ₀ p)))
    (hg : IntegrableOn g strip) (hd : ∀ k, ∀ᵐ p ∂(volume.restrict strip), |f k p * φ k p| ≤ g p) :
    IntegrableOn (fun p => F p * φ₀ p) strip ∧
      Tendsto (fun k => ∫ p in strip, f k p * φ k p) atTop (𝓝 (∫ p in strip, F p * φ₀ p)) := by
  set μ := volume.restrict strip with hμ
  let An : ℕ → Set (ℝ × ℝ) := fun n => {p | r p ≤ n}
  have hAm : ∀ n, MeasurableSet (An n) := fun n => measurableSet_le hr measurable_const
  have hcov : AECover μ atTop An := ⟨Eventually.of_forall fun p => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (r p)), hAm⟩
  have hm0 : AEStronglyMeasurable φ₀ μ := aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hm k).aestronglyMeasurable) hl
  have hFm : AEStronglyMeasurable (fun p => F p * φ₀ p) μ := (Lp.aestronglyMeasurable F).mul hm0
  have hfi : ∀ k, Integrable (fun p => f k p * φ k p) μ := fun k =>
    Integrable.mono' hg ((Lp.aestronglyMeasurable (f k)).mul (hm k).aestronglyMeasurable) (hd k)
  -- the limit on the sets where the bound is at most `n`, with a sign
  have key : ∀ (n : ℕ) (σ : ℝ × ℝ → ℝ), AEStronglyMeasurable σ μ → (∀ p, |σ p| ≤ 1) →
      Tendsto (fun k => ∫ p in An n, f k p * φ k p * σ p ∂μ) atTop (𝓝 (∫ p in An n, F p * φ₀ p * σ p ∂μ)) := by
    intro n σ hσ hσ1
    have := weak_bdd (φ := fun k => (An n).indicator fun p => φ k p * σ p) (φ₀ := (An n).indicator fun p => φ₀ p * σ p)
      (C := n) (T := T) hf hw (fun k => ((hm k).aestronglyMeasurable.mul hσ).indicator (hAm n)) (fun k => ?_) ?_
    · simp_rw [← integral_indicator (hAm n)]
      refine (this.congr fun k => integral_congr_ae (Eventually.of_forall fun p => ?_)).trans
        (le_of_eq (congrArg 𝓝 (integral_congr_ae (Eventually.of_forall fun p => ?_)))) <;>
      · by_cases hp : p ∈ An n
        · simp only [indicator_of_mem hp]; ring
        · simp only [indicator_of_notMem hp, mul_zero]
    · filter_upwards [hb k] with p hp
      by_cases h1 : p ∈ bs T
      · rw [indicator_of_mem h1] at *
        by_cases h2 : p ∈ An n
        · rw [indicator_of_mem h2, abs_mul]
          calc _ ≤ |φ k p| * 1 := mul_le_mul_of_nonneg_left (hσ1 p) (abs_nonneg _)
            _ ≤ _ := by rw [mul_one]; exact hp.trans h2
        · rw [indicator_of_notMem h2, abs_zero]; positivity
      · rw [indicator_of_notMem h1] at *
        have : φ k p = 0 := abs_nonpos_iff.1 hp
        simp [indicator_apply, this]
    · filter_upwards [hl] with p hp
      by_cases h2 : p ∈ An n
      · simp only [indicator_of_mem h2]; exact hp.mul_const _
      · simp only [indicator_of_notMem h2]; exact tendsto_const_nhds
  have hFn : ∀ n, IntegrableOn (fun p => F p * φ₀ p) (An n) μ := fun n => by
    have hφ : ∀ᵐ p ∂μ, |(An n).indicator φ₀ p| ≤ (bs T).indicator (fun _ => (n : ℝ)) p := by
      filter_upwards [hl, ae_all_iff.2 hb] with p h1 h2
      have h3 : |φ₀ p| ≤ (bs T).indicator r p := le_of_tendsto h1.abs (Eventually.of_forall h2)
      by_cases h4 : p ∈ An n
      · rw [indicator_of_mem h4]
        refine h3.trans ?_
        by_cases h5 : p ∈ bs T
        · rw [indicator_of_mem h5, indicator_of_mem h5]; exact h4
        · rw [indicator_of_notMem h5, indicator_of_notMem h5]
      · rw [indicator_of_notMem h4, abs_zero]; exact indicator_nonneg (fun _ _ => Nat.cast_nonneg n) p
    have m1 := memLp_bs (hm0.indicator (hAm n)) hφ
    have := (Lp.memLp F).integrable_mul m1
    rw [← integrable_indicator_iff (hAm n)]
    refine this.congr (Eventually.of_forall fun p => ?_)
    by_cases h4 : p ∈ An n
    · simp only [Pi.mul_apply, indicator_of_mem h4]
    · simp only [Pi.mul_apply, indicator_of_notMem h4, mul_zero]
  have hg0 : ∀ᵐ p ∂μ, 0 ≤ g p := (hd 0).mono fun p hp => (abs_nonneg _).trans hp
  have hint : Integrable (fun p => F p * φ₀ p) μ := by
    refine hcov.integrable_of_integral_norm_bounded (∫ p, g p ∂μ) hFn (Eventually.of_forall fun n => ?_)
    have hσm : AEStronglyMeasurable (fun p => ((SignType.sign (F p * φ₀ p) : SignType) : ℝ)) μ := by
      have h1 : Measurable fun x : ℝ => ((SignType.sign x : SignType) : ℝ) := by
        have : (fun x : ℝ => ((SignType.sign x : SignType) : ℝ)) = fun x => if 0 < x then 1 else if x < 0 then -1 else 0 := by
          funext x; rw [sign_apply]; split_ifs <;> simp
        rw [this]
        exact Measurable.ite measurableSet_Ioi measurable_const (Measurable.ite measurableSet_Iio measurable_const measurable_const)
      exact (h1.comp_aemeasurable hFm.aemeasurable).aestronglyMeasurable
    have hσ1 : ∀ p, |((SignType.sign (F p * φ₀ p) : SignType) : ℝ)| ≤ 1 := fun p => by
      rcases SignType.sign (F p * φ₀ p) <;> simp
    have h2 := key n _ hσm hσ1
    have e : ∀ p, F p * φ₀ p * ((SignType.sign (F p * φ₀ p) : SignType) : ℝ) = ‖F p * φ₀ p‖ := fun p => by
      rw [mul_comm, Real.norm_eq_abs]; exact sign_mul_self _
    simp_rw [e] at h2
    refine le_of_tendsto h2 (Eventually.of_forall fun k => ?_)
    have h3 : ∀ᵐ p ∂μ, f k p * φ k p * ((SignType.sign (F p * φ₀ p) : SignType) : ℝ) ≤ g p := by
      filter_upwards [hd k] with p hp
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      calc _ ≤ |f k p * φ k p| * 1 := mul_le_mul_of_nonneg_left (hσ1 p) (abs_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact hp
    have h4 : Integrable (fun p => f k p * φ k p * ((SignType.sign (F p * φ₀ p) : SignType) : ℝ)) μ := by
      refine Integrable.mono' hg ((hfi k).aestronglyMeasurable.mul hσm) ?_
      filter_upwards [hd k] with p hp
      rw [norm_mul]
      calc _ ≤ ‖f k p * φ k p‖ * 1 := mul_le_mul_of_nonneg_left (hσ1 p) (norm_nonneg _)
        _ ≤ _ := by rw [mul_one]; exact hp
    calc _ ≤ ∫ p in An n, g p ∂μ := setIntegral_mono_ae h4.integrableOn (Integrable.integrableOn hg) h3
      _ ≤ _ := setIntegral_le_integral hg hg0
  refine ⟨hint, ?_⟩
  have t1 := hcov.integral_tendsto_of_countably_generated hint
  have t2 := hcov.integral_tendsto_of_countably_generated (hg : Integrable g μ)
  rw [Metric.tendsto_atTop] at *
  intro ε hε
  obtain ⟨n1, h1⟩ := t1 (ε / 3) (by positivity)
  obtain ⟨n2, h2⟩ := t2 (ε / 3) (by positivity)
  set n := max n1 n2
  have h1 := h1 n (le_max_left _ _)
  have h2 := h2 n (le_max_right _ _)
  have h3 := key n (fun _ => 1) aestronglyMeasurable_const (fun _ => by simp)
  simp only [mul_one] at h3
  obtain ⟨k0, h3⟩ := Metric.tendsto_atTop.1 h3 (ε / 3) (by positivity)
  refine ⟨k0, fun k hk => ?_⟩
  have h3 := h3 k hk
  rw [Real.dist_eq] at *
  have s1 := integral_add_compl (hAm n) (hfi k)
  have s2 := integral_add_compl (hAm n) (hg : Integrable g μ)
  have s3 : |∫ p in (An n)ᶜ, f k p * φ k p ∂μ| ≤ ∫ p in (An n)ᶜ, g p ∂μ := by
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le (Integrable.integrableOn hg) (ae_restrict_of_ae (hd k))
  rw [abs_lt] at *
  rw [abs_le] at s3
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, s3.1, s3.2]

end HalfStrip
