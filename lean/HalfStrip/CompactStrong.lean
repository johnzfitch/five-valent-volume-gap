/-
Compactness of the finite operators in the half-strip, part 10: strong convergence from weak convergence, convergence almost
everywhere, bounds on bounded strips and small tails.
-/
import HalfStrip.CompactAbs

namespace HalfStrip

open MeasureTheory Set Filter Topology

lemma sq_int (F : H) : Integrable (fun p => F p ^ 2) (volume.restrict strip) := (Lp.memLp F).integrable_sq

/-- The part of the strip beyond `T`. -/
def far (T : ℝ) : Set (ℝ × ℝ) := Ici T ×ˢ univ

lemma meas_far (T : ℝ) : MeasurableSet (far T) := measurableSet_Ici.prod MeasurableSet.univ

lemma far_iff {T : ℝ} {p : ℝ × ℝ} (hp : p ∈ strip) : p ∈ far T ↔ p ∉ bs T := by
  simp only [far, bs, mem_prod, mem_Ici, mem_univ, and_true, mem_Ioo, not_and]
  constructor
  · intro h h1; exact absurd h1.2 (not_lt.2 h)
  · intro h; by_contra h1; exact h ⟨hp.1, not_le.1 h1⟩ hp.2.1 hp.2.2

lemma ev_ae {μ : Measure (ℝ × ℝ)} {P : ℕ → ℝ × ℝ → Prop} {k0 : ℕ} (h : ∀ k, k0 ≤ k → ∀ᵐ p ∂μ, P k p) :
    ∀ᵐ p ∂μ, ∀ k, k0 ≤ k → P k p := ae_all_iff.2 fun k => by
  by_cases hk : k0 ≤ k
  · exact (h k hk).mono fun _ h _ => h
  · exact Eventually.of_forall fun _ h => absurd h hk

/-- The weak limit is the limit almost everywhere. -/
theorem weak_ae {f : ℕ → H} {F : H} {A : ℝ} {L : ℝ × ℝ → ℝ} (hf : ∀ k, ‖f k‖ ≤ A)
    (hw : ∀ y, Tendsto (fun k => inner ℝ (f k) y) atTop (𝓝 (inner ℝ F y)))
    (hl : ∀ᵐ p ∂(volume.restrict strip), Tendsto (fun k => f k p) atTop (𝓝 (L p)))
    (hb : ∀ T : ℝ, ∃ C, ∀ᶠ k in atTop, ∀ᵐ p ∂(volume.restrict strip), p ∈ bs T → |f k p| ≤ C) :
    F =ᵐ[volume.restrict strip] L := by
  set μ := volume.restrict strip with hμ
  have hLm : AEStronglyMeasurable L μ := aestronglyMeasurable_of_tendsto_ae atTop (fun k => Lp.aestronglyMeasurable (f k)) hl
  have fin : ∀ T, μ (bs T) < ⊤ := fun T => (Measure.restrict_apply_le _ _).trans_lt (bs_vol T).lt_top
  have key : ∀ n : ℕ, F =ᵐ[μ.restrict (bs n)] L := by
    intro n
    obtain ⟨C, hC⟩ := hb n
    have hfin : IsFiniteMeasure (μ.restrict (bs n)) := ⟨by rw [Measure.restrict_apply_univ]; exact fin n⟩
    have hC' : ∀ᶠ k in atTop, ∀ᵐ p ∂(μ.restrict (bs n)), ‖f k p‖ ≤ C := hC.mono fun k hk => by
      filter_upwards [ae_restrict_of_ae hk, ae_restrict_mem (meas_bs n)] with p h1 h2
      exact h1 h2
    have hLb : ∀ᵐ p ∂(μ.restrict (bs n)), ‖L p‖ ≤ C := by
      obtain ⟨k0, hk0⟩ := eventually_atTop.1 hC'
      have h1 : ∀ᵐ p ∂(μ.restrict (bs n)), ∀ k, k0 ≤ k → ‖f k p‖ ≤ C :=
        ev_ae hk0
      filter_upwards [h1, ae_restrict_of_ae hl] with p h2 h3
      exact le_of_tendsto h3.norm (eventually_atTop.2 ⟨k0, h2⟩)
    refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ ?_ ?_ fun s hs _ => ?_
    · exact ((Lp.memLp F).restrict (bs n)).integrable (by norm_num)
    · exact Integrable.of_bound hLm.restrict C hLb
    · have h1 := weak_bdd (φ := fun _ => (s ∩ bs n).indicator fun _ => (1 : ℝ)) (φ₀ := (s ∩ bs n).indicator fun _ => (1 : ℝ))
        (C := 1) (T := n) hf hw (fun _ => (measurable_const.indicator (hs.inter (meas_bs n))).aestronglyMeasurable)
        (fun _ => Eventually.of_forall fun p => by
          by_cases h2 : p ∈ s ∩ bs n
          · rw [indicator_of_mem h2, indicator_of_mem h2.2]; simp
          · rw [indicator_of_notMem h2, abs_zero]; exact indicator_nonneg (fun _ _ => zero_le_one) p)
        (Eventually.of_forall fun p => tendsto_const_nhds)
      have e : ∀ G : ℝ × ℝ → ℝ, ∫ p, G p * (s ∩ bs n).indicator (fun _ => (1 : ℝ)) p ∂μ = ∫ p in s, G p ∂(μ.restrict (bs n)) := by
        intro G
        rw [Measure.restrict_restrict hs, ← integral_indicator (hs.inter (meas_bs n))]
        refine integral_congr_ae (Eventually.of_forall fun p => ?_)
        by_cases h2 : p ∈ s ∩ bs n
        · simp only [indicator_of_mem h2, mul_one]
        · simp only [indicator_of_notMem h2, mul_zero]
      refine tendsto_nhds_unique ((h1.congr fun k => e (f k)).trans (le_of_eq (congrArg 𝓝 (e F)))) ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) (Eventually.of_forall fun k =>
        (Lp.aestronglyMeasurable (f k)).restrict.restrict) (hC'.mono fun k hk => ae_restrict_of_ae hk) (integrable_const C)
        (ae_restrict_of_ae (ae_restrict_of_ae hl))
  have h2 : ∀ᵐ p ∂μ, ∀ n : ℕ, p ∈ bs n → F p = L p := ae_all_iff.2 fun n => (ae_restrict_iff' (meas_bs n)).1 (key n)
  filter_upwards [h2, ae_restrict_mem meas_strip] with p h3 h4
  obtain ⟨n, hn⟩ := exists_nat_gt p.1
  exact h3 n ⟨⟨h4.1, hn⟩, h4.2⟩

/-- **Strong convergence.** -/
theorem strong_of_weak {f : ℕ → H} {F : H} {A : ℝ} {L : ℝ × ℝ → ℝ} (hf : ∀ k, ‖f k‖ ≤ A)
    (hw : ∀ y, Tendsto (fun k => inner ℝ (f k) y) atTop (𝓝 (inner ℝ F y)))
    (hl : ∀ᵐ p ∂(volume.restrict strip), Tendsto (fun k => f k p) atTop (𝓝 (L p)))
    (hb : ∀ T : ℝ, ∃ C, ∀ᶠ k in atTop, ∀ᵐ p ∂(volume.restrict strip), p ∈ bs T → |f k p| ≤ C)
    (ht : ∀ ε > 0, ∃ T₀ : ℝ, ∀ᶠ k in atTop, ∫ p in strip, (far T₀).indicator (fun p => f k p ^ 2) p ≤ ε) :
    Tendsto f atTop (𝓝 F) := by
  have hFL := weak_ae hf hw hl hb
  set μ := volume.restrict strip with hμ
  have hmono : ∀ (G : H) {T T' : ℝ}, T ≤ T' → ∫ p, (far T').indicator (fun p => G p ^ 2) p ∂μ ≤
      ∫ p, (far T).indicator (fun p => G p ^ 2) p ∂μ := fun G T T' h =>
    integral_mono ((sq_int G).indicator (meas_far _)) ((sq_int G).indicator (meas_far _)) fun p =>
      indicator_le_indicator_of_subset (fun q hq => show q ∈ far T from ⟨le_trans h hq.1, hq.2⟩) (fun _ => sq_nonneg _) p
  have hFt : Tendsto (fun n : ℕ => ∫ p, (far (n : ℝ)).indicator (fun p => F p ^ 2) p ∂μ) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := μ) (F := fun (n : ℕ) => (far (n : ℝ)).indicator (fun p => F p ^ 2))
      (f := fun _ => (0 : ℝ)) (fun p => F p ^ 2) (fun n => ((sq_int F).indicator (meas_far _)).aestronglyMeasurable) (sq_int F)
      (fun n => Eventually.of_forall fun p => ?_) (Eventually.of_forall fun p => ?_)
    · simpa using this
    · refine (norm_indicator_le_norm_self _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    · obtain ⟨n, hn⟩ := exists_nat_gt p.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop n] with k hk
      refine (indicator_of_notMem (fun h => ?_) _).symm
      have h1 : (k : ℝ) ≤ p.1 := h.1
      have h2 : (n : ℝ) ≤ k := by exact_mod_cast hk
      linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have goal : Tendsto (fun k => ‖f k - F‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T₀, h1⟩ := ht (ε / 8) (by positivity)
    obtain ⟨n1, h2⟩ := (Metric.tendsto_atTop.1 hFt) (ε / 8) (by positivity)
    obtain ⟨n2, hn2⟩ := exists_nat_ge T₀
    set T : ℝ := ((max n1 n2 : ℕ) : ℝ) with hT
    have hT0 : T₀ ≤ T := hn2.trans (by rw [hT]; exact_mod_cast le_max_right _ _)
    have h2 := h2 (max n1 n2) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h2
    have h2 := (le_abs_self _).trans_lt h2
    obtain ⟨C, hC⟩ := hb T
    have hF : ∀ᵐ p ∂μ, p ∈ bs T → |F p| ≤ C := by
      obtain ⟨k0, hk0⟩ := eventually_atTop.1 hC
      have h1 : ∀ᵐ p ∂μ, ∀ k, k0 ≤ k → p ∈ bs T → |f k p| ≤ C :=
        ev_ae hk0
      filter_upwards [h1, hl, hFL] with p h3 h4 h5 h6
      rw [h5]
      exact le_of_tendsto h4.abs (eventually_atTop.2 ⟨k0, fun k hk => h3 k hk h6⟩)
    have hin : Tendsto (fun k => ∫ p, (bs T).indicator (fun p => (f k p - F p) ^ 2) p ∂μ) atTop (𝓝 0) := by
      have := tendsto_integral_filter_of_dominated_convergence (μ := μ) (l := atTop)
        (F := fun k => (bs T).indicator (fun p => (f k p - F p) ^ 2)) (f := fun _ => (0 : ℝ)) ((bs T).indicator fun _ => (2 * C) ^ 2)
        (Eventually.of_forall fun k => ((((Lp.aestronglyMeasurable (f k)).sub (Lp.aestronglyMeasurable F)).pow 2)).indicator (meas_bs T))
        (hC.mono fun k hk => ?_) ((integrable_indicator_iff (meas_bs T)).2 (integrableOn_const
          ((Measure.restrict_apply_le _ _).trans_lt (bs_vol T).lt_top).ne)) ?_
      · simpa using this
      · filter_upwards [hk, hF] with p h3 h4
        by_cases hp : p ∈ bs T
        · rw [indicator_of_mem hp, indicator_of_mem hp, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h3 := abs_le.1 (h3 hp); have h4 := abs_le.1 (h4 hp)
          exact sq_le_sq' (by linarith) (by linarith)
        · rw [indicator_of_notMem hp, indicator_of_notMem hp]; simp
      · filter_upwards [hl, hFL] with p h3 h4
        by_cases hp : p ∈ bs T
        · simp only [indicator_of_mem hp]
          rw [h4]
          simpa using (h3.sub_const (L p)).pow 2
        · simp only [indicator_of_notMem hp]; exact tendsto_const_nhds
    obtain ⟨k1, h5⟩ := Metric.tendsto_atTop.1 hin (ε / 4) (by positivity)
    obtain ⟨k2, h6⟩ := eventually_atTop.1 h1
    refine ⟨max k1 k2, fun k hk => ?_⟩
    have h5 := h5 k ((le_max_left _ _).trans hk)
    have h6 := (hmono (f k) hT0).trans (h6 k ((le_max_right _ _).trans hk))
    rw [Real.dist_eq, sub_zero] at h5
    have h5 := (le_abs_self _).trans_lt h5
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _), norm_sq_eq (f k - F) (Lp.coeFn_sub (f k) F)]
    have iD : Integrable (fun p => (f k p - F p) ^ 2) μ := (sq_int (f k - F)).congr ((Lp.coeFn_sub (f k) F).mono fun p hp => by
      dsimp only; rw [hp]; rfl)
    have i1 := iD.indicator (meas_bs T)
    have i2 := ((sq_int (f k)).indicator (meas_far T)).const_mul 2
    have i3 := ((sq_int F).indicator (meas_far T)).const_mul 2
    have h7 : ∫ p, (f k - F : ℝ × ℝ → ℝ) p ^ 2 ∂μ ≤ ∫ p, ((bs T).indicator (fun p => (f k p - F p) ^ 2) p +
        2 * (far T).indicator (fun p => f k p ^ 2) p + 2 * (far T).indicator (fun p => F p ^ 2) p) ∂μ := by
      refine integral_mono_ae iD ((i1.add i2).add i3) ?_
      filter_upwards [ae_restrict_mem meas_strip] with p hp
      by_cases h8 : p ∈ bs T
      · have h9 : p ∉ far T := fun h => (far_iff hp).1 h h8
        simp only [indicator_of_mem h8, indicator_of_notMem h9]; simp
      · have h9 : p ∈ far T := (far_iff hp).2 h8
        simp only [indicator_of_notMem h8, indicator_of_mem h9, Pi.sub_apply]
        nlinarith [sq_nonneg (f k p + F p)]
    have h8 := integral_add (i1.add i2) i3
    have h9 := integral_add i1 i2
    simp only [Pi.add_apply] at h8
    rw [integral_const_mul] at h8 h9
    change ∫ p, (f k - F : ℝ × ℝ → ℝ) p ^ 2 ∂μ < ε
    linarith
  have := goal.sqrt
  rw [Real.sqrt_zero] at this
  exact this.congr fun k => Real.sqrt_sq (norm_nonneg _)

end HalfStrip
