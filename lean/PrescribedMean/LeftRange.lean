/-
The left end, part 6: the image `G` of a pair `(F, G)` belongs to the closure of the range of `H`, if the slices of `F_t` grow at most like `√s`:
cutoffs in `s` with the width `R` have bounded images that converge weakly to `G`.
-/
import PrescribedMean.LeftDom
import PrescribedMean.LeftAbs

namespace PrescribedMean.LeftRange

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom

/-- The closure of the range of `H`. -/
noncomputable def rng (m dn : ℕ) : Submodule ℝ H := ((leftGraph m dn).map (LinearMap.snd ℝ H H)).topologicalClosure

theorem mem_rng {m dn : ℕ} {q : H × H} (h : q ∈ leftGraph m dn) : q.2 ∈ rng m dn :=
  Submodule.le_topologicalClosure _ (Submodule.mem_map_of_mem (f := LinearMap.snd ℝ H H) h)

/-- The parities. -/
theorem mem_graph {m dn : ℕ} {q : H × H} (hq : InDomain m (dn / 2) 0 0 (Even dn) q) {s₀ : ℝ}
    (h0 : ∀ᵐ p ∂volume.restrict strip, s₀ ≤ p.1 → q.1 p = 0) : q ∈ leftGraph m dn := by
  rw [LeftBasic.leftGraph_eq]
  rcases Nat.even_or_odd' dn with ⟨k, rfl | rfl⟩
  · have e1 : ((2 * k : ℕ) : ℝ) / 2 = k := by push_cast; ring
    have e2 : Even (2 * k) = True := eq_true (even_two_mul k)
    rw [e1, e2] at hq ⊢
    exact LeftBasic.mem_of_closed hq
  · have e1 : ((2 * k + 1 : ℕ) : ℝ) / 2 = k + 1 / 2 := by push_cast; ring
    have e2 : Even (2 * k + 1) = False := eq_false (Nat.not_even_iff_odd.2 (odd_two_mul_add_one k))
    rw [e1, e2] at hq ⊢
    exact LeftBasic.mem_of_free hq h0

/-- The cutoff of width `R`: one up to `R`, zero from `2 R` on. -/
noncomputable def ch (R x : ℝ) : ℝ := Real.smoothTransition (2 - x / R)

theorem ch_smooth (R : ℝ) {k : ℕ∞} : ContDiff ℝ k (ch R) := Real.smoothTransition.contDiff.comp (by fun_prop)

theorem ch_one {R x : ℝ} (hR : 0 < R) (h : x ≤ R) : ch R x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have := (div_le_one hR).2 h; linarith

theorem ch_zero {R x : ℝ} (hR : 0 < R) (h : 2 * R ≤ x) : ch R x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have := (le_div_iff₀ hR).2 h; linarith

theorem ch_abs (R x : ℝ) : |ch R x| ≤ 1 := by
  rw [ch, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem st_deriv_zero {x : ℝ} (h : x < 0 ∨ 1 < x) : deriv Real.smoothTransition x = 0 := by
  rcases h with h | h
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy using Real.smoothTransition.zero_of_nonpos (le_of_lt hy)
    rw [this.deriv_eq]; simp
  · have : Real.smoothTransition =ᶠ[𝓝 x] fun _ => 1 := by
      filter_upwards [lt_mem_nhds h] with y hy using Real.smoothTransition.one_of_one_le (le_of_lt hy)
    rw [this.deriv_eq]; simp

theorem st_deriv_bound : ∃ D, 0 ≤ D ∧ ∀ x, |deriv Real.smoothTransition x| ≤ D := by
  have hc : Continuous (deriv Real.smoothTransition) := (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|D|, abs_nonneg _, fun x => ?_⟩
  by_cases h : x ∈ Icc (0 : ℝ) 1
  · exact (hD x h).trans (le_abs_self _)
  · rw [st_deriv_zero, abs_zero]
    · exact abs_nonneg _
    · rw [mem_Icc, not_and_or, not_le, not_le] at h; exact h

theorem ch_deriv (R x : ℝ) : deriv (ch R) x = -(1 / R) * deriv Real.smoothTransition (2 - x / R) := by
  have h1 : HasDerivAt (fun x => 2 - x / R) (-(1 / R)) x := ((hasDerivAt_id x).div_const R).const_sub 2
  have h2 := ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero (2 - x / R)).hasDerivAt
  rw [mul_comm]
  exact (h2.comp x h1).deriv

theorem ch_deriv_zero {R x : ℝ} (hR : 0 < R) (h : x < R ∨ 2 * R < x) : deriv (ch R) x = 0 := by
  rw [ch_deriv, st_deriv_zero, mul_zero]
  rcases h with h | h
  · right; have := (div_lt_one hR).2 h; linarith
  · left; have := (lt_div_iff₀ hR).2 h; linarith

variable {m n : ℝ} {closed : Prop} {F G : ℝ × ℝ → ℝ}

/-- The part of the strip between `R` and `2 R`. -/
def band (R : ℝ) : Set (ℝ × ℝ) := Icc R (2 * R) ×ˢ Ioo 0 Real.pi

theorem band_meas (R : ℝ) : MeasurableSet (band R) := measurableSet_Icc.prod measurableSet_Ioo

theorem band_sub {R : ℝ} (hR : 0 < R) : band R ⊆ strip := prod_mono (fun _ h => hR.trans_le h.1) le_rfl

/-- The growth of the slices of `F_t`. -/
def Gr (k : ℝ × ℝ → ℝ) : Prop := ∃ B, 0 ≤ B ∧ ∀ R, 1 ≤ R → MemLp (sprim k) 2 (volume.restrict (band R)) ∧ ∫ p in band R, sprim k p ^ 2 ≤ B * R ^ 2

theorem comm_memLp {k : ℝ × ℝ → ℝ} {R : ℝ} (hR : 1 ≤ R) (h : MemLp (sprim k) 2 (volume.restrict (band R))) :
    MemLp (fun p => deriv (ch R) p.1 * sprim k p) 2 (volume.restrict strip) := by
  have hR0 : 0 < R := by linarith
  obtain ⟨D, hD, hb⟩ := st_deriv_bound
  have h1 : MemLp (fun p => deriv (ch R) p.1 * sprim k p) 2 (volume.restrict (band R)) := by
    refine memLp_two_of_bound (C := 1 / R * D) h (((ch_smooth R (k := 1)).continuous_deriv le_rfl).comp continuous_fst).aestronglyMeasurable
      (.of_forall fun p => ?_)
    rw [ch_deriv, abs_mul, abs_neg, abs_of_pos (by positivity)]
    gcongr
    exact hb _
  have h2 := (memLp_indicator_iff_restrict (band_meas R).nullMeasurableSet).2 h1
  have h3 : (band R).indicator (fun p => deriv (ch R) p.1 * sprim k p) =ᵐ[volume.restrict strip] fun p => deriv (ch R) p.1 * sprim k p := by
    filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
    by_cases hb : p ∈ band R
    · rw [indicator_of_mem hb]
    · rw [indicator_of_notMem hb, ch_deriv_zero hR0, zero_mul]
      by_contra hc
      rw [not_or, not_lt, not_lt] at hc
      exact hb ⟨⟨hc.1, hc.2⟩, hp.2⟩
  exact (h2.mono_measure Measure.restrict_le_self).ae_eq h3

/-- The norm of the commutator. -/
theorem comm_bound {k : ℝ × ℝ → ℝ} (h : Gr k) : ∃ B, 0 ≤ B ∧ ∀ R, 1 ≤ R → ∫ p in strip, (deriv (ch R) p.1 * sprim k p) ^ 2 ≤ B := by
  obtain ⟨B, hB, hk⟩ := h
  obtain ⟨D, hD, hb⟩ := st_deriv_bound
  refine ⟨D ^ 2 * B, by positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have h1 : ∫ p in strip, (deriv (ch R) p.1 * sprim k p) ^ 2 = ∫ p in band R, (deriv (ch R) p.1 * sprim k p) ^ 2 := by
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_strip (band_sub hR0) fun p hp => ?_)
    rw [ch_deriv_zero hR0, zero_mul, zero_pow two_ne_zero]
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    exact hp.2 ⟨⟨hc.1, hc.2⟩, hp.1.2⟩
  rw [h1]
  calc ∫ p in band R, (deriv (ch R) p.1 * sprim k p) ^ 2 ≤ ∫ p in band R, (D / R) ^ 2 * sprim k p ^ 2 := by
        refine integral_mono_of_nonneg (.of_forall fun p => sq_nonneg _) ((hk R hR).1.integrable_sq.const_mul _) (.of_forall fun p => ?_)
        simp only
        rw [mul_pow]
        refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
        rw [← sq_abs, ch_deriv, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / R), show D / R = 1 / R * D by ring]
        gcongr
        exact hb _
    _ = (D / R) ^ 2 * ∫ p in band R, sprim k p ^ 2 := integral_const_mul _ _
    _ ≤ (D / R) ^ 2 * (B * R ^ 2) := by gcongr; exact (hk R hR).2
    _ = _ := by field_simp

/-- Functions with bounded norms and with supports that go to infinity converge weakly to zero. -/
theorem weak_zero {e : ℕ → ℝ × ℝ → ℝ} (he : ∀ k, MemLp (e k) 2 (volume.restrict strip)) {B : ℝ} (hB : ∀ k, ∫ p in strip, e k p ^ 2 ≤ B)
    (h0 : ∀ k : ℕ, ∀ p ∈ strip, p.1 < k → e k p = 0) {z : ℝ × ℝ → ℝ} (hz : MemLp z 2 (volume.restrict strip)) :
    Tendsto (fun k => ∫ p in strip, e k p * z p) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => ∫ p in strip, ({p : ℝ × ℝ | (k : ℝ) ≤ p.1}.indicator z p) ^ 2) atTop (𝓝 0) := by
    have := tendsto_integral_of_dominated_convergence (μ := volume.restrict strip) (F := fun (k : ℕ) p => ({p : ℝ × ℝ | (k : ℝ) ≤ p.1}.indicator z p) ^ 2)
      (f := fun _ => (0 : ℝ)) (fun p => z p ^ 2) (fun k => ((hz.aestronglyMeasurable.indicator (measurableSet_le measurable_const measurable_fst)).pow 2))
      hz.integrable_sq (fun k => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · simpa using this
    · by_cases h : p ∈ {p : ℝ × ℝ | (k : ℝ) ≤ p.1}
      · rw [indicator_of_mem h, Real.norm_of_nonneg (sq_nonneg _)]
      · rw [indicator_of_notMem h]; simpa using sq_nonneg _
    · obtain ⟨k, hk⟩ := exists_nat_gt p.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with j hj
      rw [indicator_of_notMem]
      · simp
      · exact not_le.2 (hk.trans_le (by exact_mod_cast hj))
  have h2 : Tendsto (fun k : ℕ => √B * √(∫ p in strip, ({p : ℝ × ℝ | (k : ℝ) ≤ p.1}.indicator z p) ^ 2)) atTop (𝓝 0) := by
    have := (h1.sqrt).const_mul (√B); simpa using this
  refine squeeze_zero_norm (fun k => ?_) h2
  have h3 : ∫ p in strip, e k p * z p = ∫ p in strip, e k p * {p : ℝ × ℝ | (k : ℝ) ≤ p.1}.indicator z p := by
    refine setIntegral_congr_fun measurableSet_strip fun p hp => ?_
    by_cases h : p ∈ {p : ℝ × ℝ | (k : ℝ) ≤ p.1}
    · simp only [indicator_of_mem h]
    · simp only [indicator_of_notMem h, h0 k p hp (not_le.1 h), zero_mul]
  have hms : MeasurableSet {p : ℝ × ℝ | (k : ℝ) ≤ p.1} := measurableSet_le measurable_const measurable_fst
  have hz' : MemLp ({p : ℝ × ℝ | (k : ℝ) ≤ p.1}.indicator z) 2 (volume.restrict strip) := 
    hz.indicator hms.nullMeasurableSet
  rw [h3, Real.norm_eq_abs]
  have h4 := abs_real_inner_le_norm ((he k).toLp _) (hz'.toLp _)
  have h5 : ∀ {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict strip)), ‖hf.toLp _‖ = √(∫ p in strip, f p ^ 2) := fun {f} hf => by
    rw [@norm_eq_sqrt_real_inner, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hf.coeFn_toLp] with p hp
    rw [hp]; simp [pow_two]
  have h6 : inner ℝ ((he k).toLp _) (hz'.toLp _) = ∫ p in strip, e k p * {p : ℝ × ℝ | (k : ℝ) ≤ p.1}.indicator z p := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(he k).coeFn_toLp, hz'.coeFn_toLp] with p a1 a2
    rw [a1, a2]; simp [mul_comm]
  rw [h5, h5, h6] at h4
  exact h4.trans (by gcongr; exact hB k)

/-- **The image of a pair is in the closure of the range.** -/
theorem img_mem {m dn : ℕ} (h : Dom m (dn / 2) (Even dn) F G) (hg : Gr (mix m (dn / 2) F G)) : h.img.toLp _ ∈ rng m dn := by
  obtain ⟨B, hB, hc⟩ := comm_bound hg
  obtain ⟨B₁, -, hk⟩ := id hg
  have hR : ∀ k : ℕ, (1 : ℝ) ≤ k + 1 := fun k => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hm := fun k : ℕ => comm_memLp (hR k) (hk _ (hR k)).1
  have hd := fun k : ℕ => h.cut (ch_smooth ((k : ℝ) + 1) (k := 1)) (ch_abs _) (hm k)
  have hx : ∀ k : ℕ, (hd k).img.toLp _ ∈ rng m dn := fun k => by
    have hR0 : (0 : ℝ) < k + 1 := by linarith [hR k]
    have hF : MemLp (fun p => ch ((k : ℝ) + 1) p.1 * F p) 2 (volume.restrict strip) := by
      obtain ⟨M, hM, hb⟩ := exists_bound h.cont (2 * (k + 1))
      refine memLp_strip (S := 2 * (k + 1)) (MemLp.of_bound (C := M) ?_ ?_) fun p hp => by rw [ch_zero hR0 hp.le, zero_mul]
      · exact ((ch_smooth _ (k := 0)).continuous.comp continuous_fst).aestronglyMeasurable.mul (ContinuousOn.aesm_box h.cont _)
      · filter_upwards [ae_restrict_mem (measurableSet_box _ _)] with p hp
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (ch_abs _ _)).trans (hb p hp)
    refine mem_rng (q := (hF.toLp _, (hd k).img.toLp _)) (mem_graph ((hd k).inDomain hF.coeFn_toLp (hd k).img.coeFn_toLp) (s₀ := 2 * (k + 1)) ?_)
    filter_upwards [hF.coeFn_toLp] with p hp h2
    rw [hp, ch_zero hR0 h2, zero_mul]
  refine LeftAbs.mem_of_weak (Submodule.isClosed_topologicalClosure _) hx fun z => ?_
  have e1 : ∀ k : ℕ, inner ℝ ((hd k).img.toLp _) z = (∫ p in strip, ch (k + 1) p.1 * (G p * z p)) +
      2 * ∫ p in strip, (deriv (ch (k + 1)) p.1 * sprim (mix m (dn / 2) F G) p) * z p := fun k => by
    have i1 : IntegrableOn (fun p => ch (k + 1) p.1 * (G p * z p)) strip :=
      Integrable.bdd_mul (c := 1) (h.img.integrable_mul (Lp.memLp z)) ((ch_smooth _ (k := 0)).continuous.comp continuous_fst).aestronglyMeasurable
        (.of_forall fun p => ch_abs _ _)
    have i2 : IntegrableOn (fun p => (deriv (ch (k + 1)) p.1 * sprim (mix m (dn / 2) F G) p) * z p) strip := (hm k).integrable_mul (Lp.memLp z)
    rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2), L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hd k).img.coeFn_toLp] with p hp
    rw [hp]; simp only [RCLike.inner_apply, conj_trivial]; ring
  have e2 : inner ℝ (h.img.toLp _) z = (∫ p in strip, G p * z p) + 2 * 0 := by
    rw [mul_zero, add_zero, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [h.img.coeFn_toLp] with p hp
    rw [hp]; simp [mul_comm]
  simp_rw [e1]
  rw [e2]
  refine Tendsto.add ?_ (Tendsto.const_mul 2 (weak_zero hm (fun k => hc _ (hR k)) (fun k p _ hp => ?_) (Lp.memLp z)))
  · refine tendsto_integral_of_dominated_convergence (fun p => ‖G p * z p‖) (fun k => ?_) (h.img.integrable_mul (Lp.memLp z)).norm
      (fun k => .of_forall fun p => ?_) (.of_forall fun p => ?_)
    · exact ((ch_smooth _ (k := 0)).continuous.comp continuous_fst).aestronglyMeasurable.mul (h.img.aestronglyMeasurable.mul (Lp.memLp z).aestronglyMeasurable)
    · rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (ch_abs _ _)
    · obtain ⟨k, hk⟩ := exists_nat_gt p.1
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop k] with j hj
      have : (k : ℝ) ≤ j := by exact_mod_cast hj
      rw [ch_one (by linarith [hR j]) (by linarith), one_mul]
  · rw [ch_deriv_zero (by linarith [hR k]) (Or.inl (by linarith)), zero_mul]

end PrescribedMean.LeftRange
