/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: the sine coefficients of `F` and the cosine coefficients of `G` for a singular pair of the cut
operator are primitives in `s`, also through the junction.
-/
import LevelCrossing.ThirdRow
import LevelCrossing.ThirdOne
import LevelCrossing.ThirdBasis

namespace LevelCrossing.ThirdEvo

open HalfStrip HalfStrip.Tail Set Filter Topology MeasureTheory PhaseRule.LinearTest ThirdPot ThirdProf ThirdGreen ThirdMode ThirdBasis
open scoped ContDiff

variable {L σ : ℝ} {F G : H}

/-- The coefficients on the lines `s = const`. -/
noncomputable def co (l : Bool) (F : ℝ × ℝ → ℝ) (j : ℕ) (s : ℝ) : ℝ := ∫ t in Ioo 0 Real.pi, F (s, t) * ang l j t

theorem sin_pi (j : ℕ) : Real.cos (fr j * Real.pi) = 0 := by
  rw [show fr j * Real.pi = Real.pi / 2 + (j : ℤ) * Real.pi by unfold fr; push_cast; ring, Real.cos_add_int_mul_pi, Real.cos_pi_div_two, mul_zero]

theorem dsin (r t : ℝ) : HasDerivAt (fun t => Real.sin (r * t)) (r * Real.cos (r * t)) t := by
  have := (Real.hasDerivAt_sin (r * t)).comp t ((hasDerivAt_id t).const_mul r)
  refine this.congr_deriv ?_; ring

theorem dcos (r t : ℝ) : HasDerivAt (fun t => Real.cos (r * t)) (-(r * Real.sin (r * t))) t := by
  have := (Real.hasDerivAt_cos (r * t)).comp t ((hasDerivAt_id t).const_mul r)
  refine this.congr_deriv ?_; ring

theorem ang_true (j : ℕ) (t : ℝ) : ang true j t = Real.cos (fr j * t) := by simp [ang]

theorem ang_false (j : ℕ) (t : ℝ) : ang false j t = Real.sin (fr j * t) := by simp [ang]

/-- The test pair `η(s) sin rt`, `η(s) cos rt`. -/
theorem wave_data (L : ℝ) (j : ℕ) {η : ℝ → ℝ} (h1 : ContDiff ℝ ∞ η) {x y : ℝ} (hx : 0 < x) (hz : ∀ s, s ∉ Ioo x y → η s = 0) :
    Data (potT L) (Even 3) (fun p => η p.1 * Real.sin (fr j * p.2)) (fun p => η p.1 * Real.cos (fr j * p.2))
      (fun p => deriv η p.1 * Real.sin (fr j * p.2)) (fun p => deriv η p.1 * Real.cos (fr j * p.2))
      (fun p => 2 * fr j * (deriv η p.1 * Real.cos (fr j * p.2)) + potT L p * (η p.1 * Real.sin (fr j * p.2)))
      (fun p => -(2 * fr j * (deriv η p.1 * Real.sin (fr j * p.2))) + potT L p * (η p.1 * Real.cos (fr j * p.2))) ∧
    ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |-(2 * fr j * (deriv η p.1 * Real.sin (fr j * p.2))) + potT L p * (η p.1 * Real.cos (fr j * p.2))| ≤ C * Real.exp (-p.1) := by
  have cη := h1.continuous
  have cη' : Continuous (deriv η) := (h1.of_le (by simp) : ContDiff ℝ 1 η).continuous_deriv le_rfl
  have dη : ∀ s, HasDerivAt η (deriv η s) s := fun s => (h1.differentiable (by simp) s).hasDerivAt
  have cV : ContinuousOn (potT L) Dm := cont_potential
  have size : ∀ g : ℝ × ℝ → ℝ, ContinuousOn g Dm → (∀ p, p.1 ∉ Icc x y → g p = 0) → ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, |g p| ≤ C * Real.exp (-p.1) := fun g hg h0 => by
    have hK : IsCompact (Icc x y ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (hg.mono fun p hp => mem_Dm_of_pos (hx.trans_le hp.1.1) hp.2)
    refine ⟨|N| * Real.exp y, by positivity, fun p hp => ?_⟩
    by_cases h : p.1 ∈ Icc x y
    · have h3 := hN p ⟨h, hp.1.2⟩
      rw [Real.norm_eq_abs] at h3
      have h4 : 1 ≤ Real.exp y * Real.exp (-p.1) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith [h.2])
      calc _ ≤ |N| * 1 := by rw [mul_one]; exact h3.trans (le_abs_self _)
        _ ≤ |N| * (Real.exp y * Real.exp (-p.1)) := mul_le_mul_of_nonneg_left h4 (abs_nonneg _)
        _ = _ := by ring
    · rw [h0 p h, abs_zero]; positivity
  have z1 : ∀ s, s ∉ Icc x y → η s = 0 := fun s hs => hz s fun h => hs (Ioo_subset_Icc_self h)
  have z2 : ∀ s, s ∉ Icc x y → deriv η s = 0 := fun s hs => ThirdOne.deriv_zero hz hs
  have z3 : ∀ s, s ≤ x → η s = 0 := fun s hs => hz s fun h => absurd h.1 (not_lt.2 hs)
  have cΦ : Continuous fun p : ℝ × ℝ => η p.1 * Real.sin (fr j * p.2) := by fun_prop
  have cΨ : Continuous fun p : ℝ × ℝ => η p.1 * Real.cos (fr j * p.2) := by fun_prop
  have cΦs : Continuous fun p : ℝ × ℝ => deriv η p.1 * Real.sin (fr j * p.2) := by fun_prop
  have cΨs : Continuous fun p : ℝ × ℝ => deriv η p.1 * Real.cos (fr j * p.2) := by fun_prop
  have cA : ContinuousOn (fun p => 2 * fr j * (deriv η p.1 * Real.cos (fr j * p.2)) + potT L p * (η p.1 * Real.sin (fr j * p.2))) Dm :=
    (cΨs.continuousOn.const_mul _).add (cV.mul cΦ.continuousOn)
  have cB : ContinuousOn (fun p => -(2 * fr j * (deriv η p.1 * Real.sin (fr j * p.2))) + potT L p * (η p.1 * Real.cos (fr j * p.2))) Dm :=
    (cΦs.continuousOn.const_mul _).neg.add (cV.mul cΨ.continuousOn)
  have near : ∀ (t₀ : ℝ) (p : ℝ × ℝ), dist p (0, t₀) ≤ min x 1 → η p.1 = 0 := fun t₀ p h => by
    rw [Prod.dist_eq] at h
    have h5 := (le_max_left _ _).trans (h.trans (min_le_left _ _))
    rw [Real.dist_eq, sub_zero] at h5
    exact z3 _ ((le_abs_self _).trans h5)
  refine ⟨⟨fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, fun p _ => ?_, cΦ.continuousOn, cΨ.continuousOn, cΦs.continuousOn, cΨs.continuousOn, cA, cB,
    fun t _ => ?_, fun s _ => ?_, fun h => absurd h (by decide), fun _ s _ => ?_,
    ⟨0, min x 1, le_rfl, lt_min hx one_pos, min_le_right _ _, fun p _ => ⟨fun h => ?_, fun h => ?_⟩⟩, ⟨0, y, fun p _ h => ?_⟩, ?_⟩, ?_⟩
  · exact (dη p.1).mul_const (Real.sin (fr j * p.2))
  · exact (dη p.1).mul_const (Real.cos (fr j * p.2))
  · convert (dsin (fr j) p.2).const_mul (deriv η p.1) using 1; ring
  · convert (dcos (fr j) p.2).const_mul (deriv η p.1) using 1; ring
  · simp only [z3 0 hx.le, zero_mul]
  · simp
  · simp only [sin_pi, mul_zero]
  · simp [near _ _ h]
  · simp [near _ _ h]
  · have : η p.1 = 0 := hz _ fun h' => absurd h'.2 (not_lt.2 h)
    simp [this]
  · exact size _ cA fun p hp => by simp only [z1 _ hp, z2 _ hp]; ring
  · exact size _ cB fun p hp => by simp only [z1 _ hp, z2 _ hp]; ring

theorem cut_bdd (hL : 11.3525 ≤ L) {a b : ℝ} (ha : 0 < a) : ∃ M, 0 ≤ M ∧ ∀ p ∈ Icc a b ×ˢ Ioo 0 Real.pi, |cutV L p| ≤ M := by
  have hK : IsCompact (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hKs : (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ⊆ Dm := fun p hp => mem_Dm_of_pos (ha.trans_le hp.1.1) hp.2
  have cV : ContinuousOn (potT L) Dm := cont_potential
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (cV.mono hKs)
  refine ⟨|N| + 5 / 2 * Real.exp (-L / 2), by positivity, fun p hp => ?_⟩
  have hp' : p ∈ (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
  have h1 := hN p hp'
  rw [Real.norm_eq_abs] at h1
  have h2 := pot_diff hL (hKs hp')
  have h3 : cutV L p = potT L p - (potT L p - cutV L p) := by ring
  rw [h3]
  exact (abs_sub _ _).trans (add_le_add (h1.trans (le_abs_self _)) h2)

theorem measurable_cutV (L : ℝ) : Measurable (cutV L) := by
  have h1 := measurable_cut L
  have h2 : Measurable (potT L) := by unfold potT potential; fun_prop
  have e : cutV L = fun p => (cutV L p - potT L p) + potT L p := by funext p; ring
  rw [e]
  exact h1.add h2

/-- The sources `σ F - U G` and `σ G - U F`. -/
noncomputable def src (L σ : ℝ) (F G : H) (p : ℝ × ℝ) : ℝ := σ * F p - cutV L p * G p

theorem part_sub {a b : ℝ} (ha : 0 < a) : (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := prod_mono (fun x hx => ha.trans_le hx.1) subset_rfl

theorem memLp_src (hL : 11.3525 ≤ L) (σ : ℝ) (F G : H) {a b : ℝ} (ha : 0 < a) : MemLp (src L σ F G) 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) := by
  obtain ⟨M, hM, h⟩ := cut_bdd (b := b) hL ha
  have hle := Measure.restrict_mono (part_sub (b := b) ha) (le_refl (volume : Measure (ℝ × ℝ)))
  have h1 := ((Lp.memLp F).mono_measure hle).const_mul σ
  have h2 := (Lp.memLp G).mono_measure hle
  refine h1.sub ((h2.const_mul M).mono ((measurable_cutV L).aestronglyMeasurable.mul h2.aestronglyMeasurable) ?_)
  filter_upwards [ae_restrict_mem (measurableSet_Icc.prod measurableSet_Ioo)] with p hp
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hM]
  exact mul_le_mul_of_nonneg_right (h p hp) (norm_nonneg _)

theorem finite_part (a b : ℝ) : IsFiniteMeasure (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ))) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono (prod_mono subset_rfl Ioo_subset_Icc_self)).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩

theorem ang_mul_int {g : ℝ × ℝ → ℝ} {a b : ℝ} (hg : MemLp g 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi))) (l : Bool) (j : ℕ) :
    IntegrableOn (fun p => g p * ang l j p.2) (Icc a b ×ˢ Ioo 0 Real.pi) := by
  haveI := finite_part a b
  have h1 : MemLp (fun p : ℝ × ℝ => ang l j p.2) 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) :=
    MemLp.of_bound ((ang_cont l j).comp continuous_snd).aestronglyMeasurable 1 (.of_forall fun p => ang_le l j p.2)
  exact hg.integrable_mul h1

theorem loc {g : ℝ × ℝ → ℝ} (hg : ∀ a b : ℝ, 0 < a → MemLp g 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi))) (l : Bool) (j : ℕ) :
    LocallyIntegrableOn (co l g j) (Ioi 0) := by
  refine (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2 fun K hKS hK => ?_
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact integrableOn_empty
  · obtain ⟨a, ha⟩ := hK.exists_isLeast hne
    obtain ⟨b, hb⟩ := hK.exists_isGreatest hne
    exact (ThirdRow.prod_left (ang_mul_int (hg a b (hKS ha.1)) l j)).mono_set fun x hx => ⟨ha.2 hx, hb.2 hx⟩

/-- An integral over the strip against `η(s) ang(t)`. -/
theorem test_eq {g : ℝ × ℝ → ℝ} (hg : ∀ a b : ℝ, 0 < a → MemLp g 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi))) (l : Bool) (j : ℕ) {η : ℝ → ℝ}
    (hη : Continuous η) {x y : ℝ} (hx : 0 < x) (hz : ∀ s, s ∉ Icc x y → η s = 0) :
    Integrable (fun p => η p.1 * (g p * ang l j p.2)) (volume.restrict strip) ∧ ∫ p in strip, η p.1 * (g p * ang l j p.2) = ∫ s, η s * co l g j s := by
  have hi := ang_mul_int (hg x y hx) l j
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := x) (b := y)).exists_bound_of_continuousOn hη.continuousOn
  have hN' : ∀ s, ‖η s‖ ≤ |N| := fun s => by
    by_cases h : s ∈ Icc x y
    · exact (hN s h).trans (le_abs_self _)
    · rw [hz s h, norm_zero]; exact abs_nonneg _
  have h5 : IntegrableOn (fun p : ℝ × ℝ => η p.1 * (g p * ang l j p.2)) (Icc x y ×ˢ Ioo 0 Real.pi) :=
    Integrable.bdd_mul hi (hη.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => hN' p.1)
  have h0 : ∀ p ∈ strip \ Icc x y ×ˢ Ioo 0 Real.pi, η p.1 * (g p * ang l j p.2) = 0 := fun p hp => by
    rw [hz p.1 (fun h7 => hp.2 ⟨h7, hp.1.2⟩), zero_mul]
  have hms : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  constructor
  · exact IntegrableOn.of_forall_diff_eq_zero h5 hms h0
  · rw [setIntegral_eq_of_subset_of_forall_diff_eq_zero hms (part_sub hx) h0, ThirdRow.prod_int h5,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc x y) (f := fun s => η s * co l g j s) fun s hs => by rw [hz s hs, zero_mul]]
    refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
    simp only [co]
    rw [integral_const_mul]

theorem memLp_part (F : H) (a b : ℝ) (ha : 0 < a) : MemLp F 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) :=
  (Lp.memLp F).mono_measure (Measure.restrict_mono (part_sub ha) le_rfl)

/-- **The coefficients are primitives.** -/
theorem evo (hL : 11.3525 ≤ L) (h : CutPair L σ F G) (j : ℕ) :
    (∃ c, ∀ᵐ s, s ∈ Ioi (0 : ℝ) → 2 * fr j * co true G j s = c - ∫ u in (1 : ℝ)..s, co false (src L σ F G) j u) ∧
      ∃ c, ∀ᵐ s, s ∈ Ioi (0 : ℝ) → 2 * fr j * co false F j s = c - ∫ u in (1 : ℝ)..s, -co true (src L σ G F) j u := by
  have lF : ∀ a b : ℝ, 0 < a → MemLp F 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) := memLp_part F
  have lG : ∀ a b : ℝ, 0 < a → MemLp G 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) := memLp_part G
  have s1 := fun a b (ha : (0 : ℝ) < a) => memLp_src (b := b) hL σ F G ha
  have s2 := fun a b (ha : (0 : ℝ) < a) => memLp_src (b := b) hL σ G F ha
  have hms : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
  have key : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ Ioi 0 →
      ∫ s, deriv η s * (2 * fr j * co true G j s) = ∫ s, η s * co false (src L σ F G) j s ∧
      ∫ s, deriv η s * (2 * fr j * co false F j s) = ∫ s, η s * (-co true (src L σ G F) j s) := fun η h1 h2 h3 => by
    obtain ⟨x, y, hx, -, -, hz⟩ := ThirdOne.supp h2 h3
    obtain ⟨D, hB⟩ := wave_data L j h1 hx hz
    obtain ⟨g1, g2⟩ := green h D hB
    have cη' : Continuous (deriv η) := (h1.of_le (by simp) : ContDiff ℝ 1 η).continuous_deriv le_rfl
    have z1 : ∀ s, s ∉ Icc x y → η s = 0 := fun s hs => hz s fun h => hs (Ioo_subset_Icc_self h)
    have z2 : ∀ s, s ∉ Icc x y → deriv η s = 0 := fun s hs => ThirdOne.deriv_zero hz hs
    obtain ⟨i1, e1⟩ := test_eq lG true j cη' hx z2
    obtain ⟨i2, e2⟩ := test_eq s1 false j h1.continuous hx z1
    obtain ⟨i3, e3⟩ := test_eq lF false j cη' hx z2
    obtain ⟨i4, e4⟩ := test_eq s2 true j h1.continuous hx z1
    obtain ⟨i5, e5⟩ := test_eq lF false j h1.continuous hx z1
    constructor
    · have : ∀ s, deriv η s * (2 * fr j * co true G j s) = 2 * fr j * (deriv η s * co true G j s) := fun s => by ring
      simp only [this]
      rw [integral_const_mul, ← e1, ← e2]
      have k1 : ∫ p in strip, η p.1 * (src L σ F G p * ang false j p.2) = σ * (∫ p in strip, η p.1 * Real.sin (fr j * p.2) * F p) -
          ∫ p in strip, η p.1 * (cutV L p * G p * ang false j p.2) := by
        have i6 : Integrable (fun p => η p.1 * (cutV L p * G p * ang false j p.2)) (volume.restrict strip) := by
          refine ((i5.const_mul σ).sub i2).congr (.of_forall fun p => ?_)
          simp only [Pi.sub_apply, src]; ring
        rw [← integral_const_mul, ← integral_sub (by refine (i5.const_mul σ).congr (.of_forall fun p => ?_); simp only [ang_true, ang_false]; ring) i6]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [src, ang_true, ang_false]; ring
      rw [k1, ← g1, ← integral_const_mul]
      have i6 : Integrable (fun p => η p.1 * (cutV L p * G p * ang false j p.2)) (volume.restrict strip) := by
        refine ((i5.const_mul σ).sub i2).congr (.of_forall fun p => ?_)
        simp only [Pi.sub_apply, src]; ring
      rw [← integral_sub ?_ i6]
      · refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [ang_true, ang_false]; ring
      · refine ((i1.const_mul (2 * fr j)).add i6).congr (.of_forall fun p => ?_)
        simp only [Pi.add_apply, ang_true, ang_false]; ring
    · have : ∀ s, deriv η s * (2 * fr j * co false F j s) = 2 * fr j * (deriv η s * co false F j s) := fun s => by ring
      simp only [this, mul_neg]
      rw [integral_const_mul, integral_neg, ← e3, ← e4]
      have i7 : Integrable (fun p => F p * (potT L p * (η p.1 * Real.cos (fr j * p.2)))) (volume.restrict strip) := by
        obtain ⟨C, hC, hB⟩ := hB
        refine (((memLp_exp D.cB hC hB).integrable_mul (Lp.memLp F)).add (i3.const_mul (2 * fr j))).congr (.of_forall fun p => ?_)
        simp only [Pi.add_apply, Pi.mul_apply, ang_true, ang_false]; ring
      have i8 : Integrable (fun p => -(2 * fr j * (deriv η p.1 * (F p * ang false j p.2)))) (volume.restrict strip) := (i3.const_mul (2 * fr j)).neg
      have k2 : ∫ p in strip, F p * (-(2 * fr j * (deriv η p.1 * Real.sin (fr j * p.2))) + potT L p * (η p.1 * Real.cos (fr j * p.2))) =
          -(2 * fr j * ∫ p in strip, deriv η p.1 * (F p * ang false j p.2)) + ∫ p in strip, F p * (potT L p * (η p.1 * Real.cos (fr j * p.2))) := by
        rw [← integral_const_mul, ← integral_neg, ← integral_add i8 i7]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [ang_true, ang_false]; ring
      have k3 : ∫ p in strip, (σ * G p - (cutV L p - potT L p) * F p) * (η p.1 * Real.cos (fr j * p.2)) =
          (∫ p in strip, η p.1 * (src L σ G F p * ang true j p.2)) + ∫ p in strip, F p * (potT L p * (η p.1 * Real.cos (fr j * p.2))) := by
        rw [← integral_add i4 i7]
        refine integral_congr_ae (.of_forall fun p => ?_)
        simp only [src, ang_true, ang_false]; ring
      rw [k2, k3] at g2
      linarith
  constructor
  · exact ThirdOne.weak_ftc (((loc lG true j).continuousOn_mul continuousOn_const isOpen_Ioi.isLocallyClosed)) (loc s1 false j)
      fun η h1 h2 h3 => (key η h1 h2 h3).1
  · exact ThirdOne.weak_ftc (((loc lF false j).continuousOn_mul continuousOn_const isOpen_Ioi.isLocallyClosed)) (loc s2 true j).neg
      fun η h1 h2 h3 => (key η h1 h2 h3).2

end LevelCrossing.ThirdEvo
