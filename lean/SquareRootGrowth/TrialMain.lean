/-
"Square-root growth on the half-step family", Theorem 1.2: the trial inequality (3), and the number (4) from a
trial function with that quotient.
-/
import SquareRootGrowth.TrialDensity

namespace SquareRootGrowth.Trial

open Filter Topology MeasureTheory VolumeGap Matrix

/-- One trial array bounds `q_min`. -/
lemma qmin_of_array {K a : ℕ} (hK : 1 ≤ K) (ha : 2 ≤ a) {C : ℝ} (hC : 0 ≤ C) {w : ℕ → ℕ → ℝ} (hw : OnNodes K a w)
    (hm : 0 < massN K a w) (h : 4 * forceN K a w ≤ C ^ 2 * massN K a w) : qmin (familyMatrix K a) ≤ C := by
  have h1 : 1 ≤ levelCount (familyMatrix K a) C := by
    refine levels_of_arrays hK ha hC (fun _ : Fin 1 => w) (fun _ => hw) fun c hc => ?_
    have hc0 : c 0 ≠ 0 := fun h0 => hc (funext fun j => by rw [Subsingleton.elim j 0]; exact h0)
    have hc2 : 0 < c 0 ^ 2 := by positivity
    have e1 : massN K a (fun i l => ∑ m : Fin 1, c m * w i l) = c 0 ^ 2 * massN K a w := by
      unfold massN
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp; ring
    have e2 : forceN K a (fun i l => ∑ m : Fin 1, c m * w i l) = c 0 ^ 2 * forceN K a w := by
      unfold forceN
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ => by simp [cellZ]; ring
    rw [e1, e2]
    exact ⟨mul_pos hc2 hm, by nlinarith [mul_le_mul_of_nonneg_left h hc2.le]⟩
  unfold levelCount at h1
  have hM : (familyMatrix K a).IsHermitian := gridMatrix_isHermitian
  rw [dite_eq_left hM] at h1
  obtain ⟨k, hk⟩ := Finset.card_pos.1 h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  obtain ⟨v, hv, -, ho⟩ := eigenbasis hM
  have hne : v k ≠ 0 := fun h0 => by have := ho k k; rw [h0] at this; simp at this
  have hev : Module.End.HasEigenvalue (toLin' (familyMatrix K a)) (hM.eigenvalues k) :=
    Module.End.hasEigenvalue_of_hasEigenvector (x := v k)
      (Module.End.hasEigenvector_iff.2 ⟨Module.End.mem_eigenspace_iff.2 (by rw [toLin'_apply]; exact hv k), hne⟩)
  exact (qmin_le_abs hev hk.1.ne').trans (by rw [abs_of_pos hk.1]; exact hk.2)

/-! ### The densities are measurable -/

lemma ix_measurable (K : ℕ) : Measurable (ix K) :=
  Nat.measurable_floor.comp (((Real.measurable_cosh.sub_const 1).const_mul _).div_const 2)
lemma iy_measurable (K : ℕ) : Measurable (iy K) :=
  Nat.measurable_floor.comp (((Real.measurable_cos.const_sub 1).const_mul _).div_const 2)

lemma index_measurable (K : ℕ) (g : ℕ → ℕ → ℝ) : Measurable fun p : ℝ × ℝ => g (ix K p.1) (iy K p.2) := by
  have h1 : Measurable fun p : ℝ × ℝ => (ix K p.1, iy K p.2) :=
    ((ix_measurable K).comp measurable_fst).prodMk ((iy_measurable K).comp measurable_snd)
  exact (Measurable.of_discrete (f := fun q : ℕ × ℕ => g q.1 q.2)).comp h1

lemma area_measurable : Measurable fun p : ℝ × ℝ => Real.sinh p.1 * Real.sin p.2 :=
  (Real.measurable_sinh.comp measurable_fst).mul (Real.measurable_sin.comp measurable_snd)

lemma massD_measurable (F : ℝ × ℝ → ℝ) (K : ℕ) : Measurable (massD F K) :=
  (index_measurable K fun i l => trialArr F K (i + 1) (l + 1) ^ 2 / (Dn K (i + 1) (l + 1) / (K : ℝ) ^ 2)).mul
    area_measurable

lemma forceD_measurable (F : ℝ × ℝ → ℝ) (K a : ℕ) : Measurable (forceD F K a) :=
  (index_measurable K fun i l => Dc K i l / (K : ℝ) ^ 2 *
    ((K : ℝ) ^ 2 / a * cellZ K a (trialArr F K) i l) ^ 2).mul area_measurable

lemma bound_integrable (X B : ℝ) : Integrable (fun p : ℝ × ℝ => if p.1 ≤ X then B else 0) (volume.restrict strip) := by
  have e : (fun p : ℝ × ℝ => if p.1 ≤ X then B else 0) = (Set.Iic X ×ˢ (Set.univ : Set ℝ)).indicator fun _ => B := by
    funext p; simp [Set.indicator]
  have hm : MeasurableSet (Set.Iic X ×ˢ (Set.univ : Set ℝ)) := measurableSet_Iic.prod MeasurableSet.univ
  rw [e, integrable_indicator_iff hm]
  refine integrableOn_const ?_
  rw [Measure.restrict_apply hm]
  refine ne_top_of_le_ne_top (b := volume (Set.Icc (0 : ℝ) X ×ˢ Set.Icc (0 : ℝ) Real.pi)) ?_ (measure_mono ?_)
  · exact (isCompact_Icc.prod isCompact_Icc).measure_lt_top.ne
  · rintro ⟨x, y⟩ ⟨⟨h1, -⟩, ⟨h2, h3⟩⟩
    exact ⟨⟨h2.le, h1⟩, ⟨h3.1.le, h3.2.le⟩⟩

/-! ### The two limits -/

section
variable {β : Type*} {L : Filter β} [L.IsCountablyGenerated] {k a : β → ℕ} {c : ℝ} {F : ℝ × ℝ → ℝ}

lemma trial_bound_exists (hF : ContDiff ℝ 2 F) (X : ℝ) :
    ∃ M, ∀ s t, 0 ≤ s → s ≤ X → 0 ≤ t → t ≤ Real.pi → |trialST F s t| ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) X ×ˢ Set.Icc 0 Real.pi)).exists_bound_of_continuousOn
    (trialST_continuous hF).continuousOn
  exact ⟨M, fun s t h1 h2 h3 h4 => hM (s, t) ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩⟩

lemma trial_sq_integrable (hF : IsTrial F) : IntegrableOn (fun p => F p ^ 2) strip := by
  obtain ⟨hC, ⟨s₀, hs⟩, -⟩ := hF
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc :
    IsCompact (Set.Icc (0 : ℝ) s₀ ×ˢ Set.Icc 0 Real.pi)).exists_bound_of_continuousOn
    (hC.continuous.pow 2).continuousOn
  refine (bound_integrable s₀ M).mono' (hC.continuous.pow 2).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_strip).2 (Eventually.of_forall ?_)
  rintro ⟨s, t⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3 ⊢
  split_ifs with h
  · exact hM (s, t) ⟨⟨(Set.mem_Ioi.1 h1).le, h⟩, ⟨h2.le, h3.le⟩⟩
  · rw [hs s t (not_le.1 h).le h2.le h3.le]; simp

lemma trial_sq_pos (hF : IsTrial F) : 0 < ∫ p in strip, F p ^ 2 := by
  have hI := trial_sq_integrable hF
  obtain ⟨hC, -, -, -, s, t, h1, h2, h3, h4⟩ := hF
  rw [setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall fun p => sq_nonneg _) hI]
  have ho : IsOpen (Function.support (fun p => F p ^ 2) ∩ strip) :=
    (hC.continuous.pow 2).isOpen_support.inter (isOpen_Ioi.prod isOpen_Ioo)
  exact ho.measure_pos _ ⟨(s, t), by simpa using h4, h1, h2, h3⟩

variable (hF : IsTrial F) (hc : 0 < c) (hk : Tendsto k L atTop) (ha : Tendsto a L atTop)
  (hka : Tendsto (fun p => (k p : ℝ) ^ 2 / a p) L (𝓝 (c ^ 2)))
include hk ha hka

omit [L.IsCountablyGenerated] in
lemma caps_eventually (Y : ℝ) : ∀ᶠ p in L, Y * k p ≤ a p := by
  have h1 : Tendsto (fun p => (k p : ℝ) ^ 2 / a p * (|Y| / k p)) L (𝓝 (c ^ 2 * 0)) := hka.mul (inv_zero hk |Y|)
  rw [mul_zero] at h1
  filter_upwards [h1.eventually_lt_const one_pos, hk.eventually_ge_atTop 1, ha.eventually_ge_atTop 1] with p h2 h3 h5
  have h4 : (0 : ℝ) < k p := by exact_mod_cast h3
  have h5 : (0 : ℝ) < a p := by exact_mod_cast h5
  rw [show (k p : ℝ) ^ 2 / a p * (|Y| / k p) = |Y| * k p / a p by field_simp, div_lt_one h5] at h2
  exact (mul_le_mul_of_nonneg_right (le_abs_self Y) h4.le).trans h2.le

omit [L.IsCountablyGenerated] in
lemma trial_caps (s₀ : ℝ) : ∀ᶠ p in L, 1 ≤ k p ∧ trialCut s₀ (k p) + k p + 2 ≤ a p ∧
    (Real.cosh s₀ + 2) * k p + 1 ≤ a p := by
  filter_upwards [caps_eventually hk ha hka (Real.cosh s₀ + 4), hk.eventually_ge_atTop 1] with p h1 h2
  have h4 : (1 : ℝ) ≤ k p := by exact_mod_cast h2
  have h5 := Real.one_le_cosh s₀
  refine ⟨h2, ?_, by nlinarith⟩
  have h3 := (Nat.ceil_lt_add_one (show 0 ≤ (k p : ℝ) * Real.cosh s₀ by positivity)).le
  have : ((trialCut s₀ (k p) + k p + 2 : ℕ) : ℝ) ≤ a p := by
    unfold trialCut; push_cast; linarith
  exact_mod_cast this

include hF

/-- The first limit in (3.6): the mass. -/
lemma mass_tendsto : Tendsto (fun p => 4 * massN (k p) (a p) (trialArr F (k p))) L (𝓝 (∫ p in strip, F p ^ 2)) := by
  obtain ⟨hC, ⟨s₀, hs⟩, h0, h1, -⟩ := hF
  obtain ⟨M, hM⟩ := trial_bound_exists hC (Real.cosh s₀ + 2)
  have h : Tendsto (fun p => ∫ q in strip, massD F (k p) q) L (𝓝 (∫ p in strip, F p ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun p => (massD_measurable F (k p)).aestronglyMeasurable) ?_
      (bound_integrable (Real.cosh s₀ + 2) (3 * (M * ((Real.cosh s₀ + 2) * Real.pi)) ^ 2)) ?_
    · filter_upwards [hk.eventually_ge_atTop 1] with p hp
      exact (ae_restrict_iff' measurableSet_strip).2
        (Eventually.of_forall fun q hq => massD_bound hC hs h0 h1 rfl hM hp hq)
    · exact (ae_restrict_iff' measurableSet_strip).2 (Eventually.of_forall fun q hq => massD_limit hC hk hq)
  refine h.congr' ?_
  filter_upwards [trial_caps hk ha hka s₀] with p hp
  exact (mass_integral hs hp.1 hp.2.1).symm

include hc

/-- The second limit in (3.6): the force. -/
lemma force_tendsto : Tendsto (fun p => 4 * forceN (k p) (a p) (trialArr F (k p)) / (a p : ℝ) ^ 2) L
    (𝓝 (∫ p in strip, stripOp c F p ^ 2)) := by
  obtain ⟨hC, ⟨s₀, hs⟩, h0, h1, -⟩ := hF
  obtain ⟨M, hM⟩ := trial_bound_exists hC (Real.cosh s₀ + 2)
  have h : Tendsto (fun p => ∫ q in strip, forceD F (k p) (a p) q) L (𝓝 (∫ p in strip, stripOp c F p ^ 2)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun p => (forceD_measurable F (k p) (a p)).aestronglyMeasurable) ?_
      (bound_integrable (Real.cosh s₀ + 2)
        (((Real.cosh s₀ + 2) * Real.pi * CC M (c ^ 2 + 1) (Real.cosh s₀ + 2)) ^ 2)) ?_
    · filter_upwards [trial_caps hk ha hka s₀, hka.eventually_le_const (show c ^ 2 < c ^ 2 + 1 by linarith)] with p hp hp'
      exact (ae_restrict_iff' measurableSet_strip).2
        (Eventually.of_forall fun q hq => forceD_bound hC hs h0 h1 rfl hM hp.1 hq hp' hp.2.2)
    · exact (ae_restrict_iff' measurableSet_strip).2
        (Eventually.of_forall fun q hq => forceD_limit hC hc hk ha hka hq)
  refine h.congr' ?_
  filter_upwards [trial_caps hk ha hka s₀] with p hp
  exact (force_integral hs hp.1 hp.2.1).symm

/-- The trial inequality along a filter. -/
lemma trial_eventually {ε : ℝ} (hε : 0 < ε) : ∀ᶠ p in L, qmin (familyMatrix (k p) (a p)) / familyScale (k p) (a p) ≤
    2 * √2 / c * (stripNorm (stripOp c F) / stripNorm F) + ε := by
  set A := ∫ p in strip, stripOp c F p ^ 2 with hA
  set B := ∫ p in strip, F p ^ 2 with hB
  have hB0 : 0 < B := trial_sq_pos hF
  have hA0 : 0 ≤ A := integral_nonneg fun p => sq_nonneg _
  have e1 : stripNorm (stripOp c F) = √A := rfl
  have e2 : stripNorm F = √B := rfl
  rw [e1, e2]
  set R := 2 * √2 / c * (√A / √B) + ε with hR
  have hR1 : 0 ≤ 2 * √2 / c * (√A / √B) := by positivity
  have hR0 : 0 < R := by linarith
  have hlt : A < R ^ 2 * (c ^ 2 / 2) * (B / 4) := by
    have h1 : (2 * √2 / c * (√A / √B)) ^ 2 < R ^ 2 := pow_lt_pow_left₀ (by linarith) hR1 two_ne_zero
    have h2 : (2 * √2 / c * (√A / √B)) ^ 2 = 8 * A / (c ^ 2 * B) := by
      rw [mul_pow, div_pow, div_pow, mul_pow, Real.sq_sqrt hA0, Real.sq_sqrt hB0.le, Real.sq_sqrt (by norm_num)]
      field_simp; ring
    rw [h2, div_lt_iff₀ (by positivity)] at h1
    linarith
  have hai : Tendsto (fun p => 1 / (a p : ℝ)) L (𝓝 0) := inv_zero ha 1
  have hki : Tendsto (fun p => 1 / (k p : ℝ)) L (𝓝 0) := inv_zero hk 1
  have hsc : Tendsto (fun p => familyScale (k p) (a p) ^ 2 / (a p : ℝ) ^ 2) L (𝓝 (c ^ 2 / 2)) := by
    have h := ((hka.sub (hka.mul hki)).add (hai.div_const 4)).mul ((hai.const_sub 1).div_const 2)
    refine (h.congr' ?_).trans (le_of_eq (by congr 1; ring))
    filter_upwards [hk.eventually_ge_atTop 1, ha.eventually_ge_atTop 1] with p h1 h2
    have h3 : (0 : ℝ) < k p := by exact_mod_cast h1
    have h4 : (1 : ℝ) ≤ a p := by exact_mod_cast h2
    have h5 : (0 : ℝ) < a p := by linarith
    unfold familyScale
    rw [mul_pow, Real.sq_sqrt (by linarith)]
    field_simp; ring
  have hm := mass_tendsto hF hk ha hka
  have hf := force_tendsto hF hc hk ha hka
  have hr : Tendsto (fun p => R ^ 2 * (familyScale (k p) (a p) ^ 2 / (a p : ℝ) ^ 2) *
      (4 * massN (k p) (a p) (trialArr F (k p)) / 4)) L (𝓝 (R ^ 2 * (c ^ 2 / 2) * (B / 4))) :=
    (hsc.const_mul _).mul (hm.div_const 4)
  obtain ⟨-, ⟨s₀, hs⟩, h0, h1, -⟩ := hF
  filter_upwards [hf.eventually_lt hr hlt, hm.eventually_const_lt hB0, trial_caps hk ha hka s₀] with p p1 p2 p3
  have h2 : 2 ≤ a p := by omega
  have h3 : (0 : ℝ) < a p := by exact_mod_cast (show 0 < a p by omega)
  have h4 : (2 : ℝ) ≤ a p := by exact_mod_cast h2
  have h5 : (1 : ℝ) ≤ k p := by exact_mod_cast p3.1
  have hS : 0 < familyScale (k p) (a p) := mul_pos (by linarith) (Real.sqrt_pos.2 (by linarith))
  rw [div_le_iff₀ hS]
  refine qmin_of_array p3.1 h2 (by positivity) (trialArr_onNodes hs h0 h1 p3.1 p3.2.1) (by linarith) ?_
  rw [div_lt_iff₀ (by positivity)] at p1
  refine p1.le.trans (le_of_eq ?_)
  field_simp

end

end SquareRootGrowth.Trial

namespace SquareRootGrowth

open Filter Topology MeasureTheory VolumeGap Trial

/-- **Theorem 1.2**, the trial inequality (3) for `K/√a → c`. -/
theorem family_trial' {c : ℝ} (hc : 0 < c) {F : ℝ × ℝ → ℝ} (hF : IsTrial F) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → |K / √a - c| ≤ δ →
      qmin (familyMatrix K a) / familyScale K a ≤
        2 * √2 / c * (stripNorm (stripOp c F) / stripNorm F) + ε := by
  set L : Filter (ℕ × ℕ) := comap Prod.snd atTop ⊓ comap (fun p : ℕ × ℕ => (p.1 : ℝ) / √(p.2 : ℝ)) (𝓝 c) with hL
  have ha : Tendsto (fun p : ℕ × ℕ => p.2) L atTop := tendsto_comap.mono_left inf_le_left
  have hq : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) / √(p.2 : ℝ)) L (𝓝 c) := tendsto_comap.mono_left inf_le_right
  have hsq : Tendsto (fun p : ℕ × ℕ => √(p.2 : ℝ)) L atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp ha)
  have hk : Tendsto (fun p : ℕ × ℕ => p.1) L atTop := by
    refine (tendsto_natCast_atTop_iff (R := ℝ)).1 ((hq.pos_mul_atTop hc hsq).congr' ?_)
    filter_upwards [hsq.eventually_gt_atTop 0] with p hp
    field_simp
  have hka : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ) ^ 2 / p.2) L (𝓝 (c ^ 2)) := by
    refine (hq.pow 2).congr fun p => ?_
    rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
  have h := trial_eventually hF hc hk ha hka hε
  obtain ⟨⟨a₀, δ⟩, ⟨-, hδ⟩, hsub⟩ :=
    ((atTop_basis.comap Prod.snd).inf (Metric.nhds_basis_closedBall.comap fun p : ℕ × ℕ => (p.1 : ℝ) / √(p.2 : ℝ))).mem_iff.1 h
  exact ⟨δ, hδ, a₀, fun K a h1 h2 => hsub (a := (K, a)) ⟨h1, by simpa [Real.dist_eq] using h2⟩⟩

/-- **Theorem 1.2**, the number (4) for `J ~ 2√j`, that is `K/√a → √2`, from the certificate. -/
theorem family_number' (h : TrialCertificate) : ∃ η : ℝ, η < 3137237 / 1000000 ∧
    ∃ δ : ℝ, 0 < δ ∧ ∃ a₀ : ℕ, ∀ K a : ℕ, a₀ ≤ a → |K / √a - √2| ≤ δ →
      qmin (familyMatrix K a) / familyScale K a ≤ η := by
  obtain ⟨F, hF, hlt⟩ := h
  set Q := 2 * stripNorm (stripOp (√2) F) / stripNorm F with hQ
  obtain ⟨δ, hδ, a₀, H⟩ := family_trial' (Real.sqrt_pos.2 two_pos) hF (ε := (3137237 / 1000000 - Q) / 2) (by linarith)
  refine ⟨Q + (3137237 / 1000000 - Q) / 2, by linarith, δ, hδ, a₀, fun K a h1 h2 => ?_⟩
  refine (H K a h1 h2).trans (le_of_eq ?_)
  have : √(2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 two_pos).ne'
  rw [mul_div_assoc, div_self this, hQ]; ring

end SquareRootGrowth
