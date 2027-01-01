/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1, "The two rows": on almost every line `s = const` of its side, a singular pair of the cut operator
satisfies one linear relation for each exact pair of the end problem.
-/
import LevelCrossing.ThirdMode

namespace LevelCrossing.ThirdRow

open HalfStrip HalfStrip.Tail Set Filter Topology MeasureTheory PhaseRule.LinearTest ThirdPot ThirdProf ThirdGreen ThirdMode
open scoped ContDiff

variable {L σ : ℝ} {F G : H} {U φ ψ φs ψs φt ψt : ℝ × ℝ → ℝ}

/-- The product with the pair is integrable on closed parts of the strip away from `s = 0`. -/
theorem integrable_part (cFt : ContinuousOn φt Dm) (F : H) {a b : ℝ} (ha : 0 < a) :
    IntegrableOn (fun p => φt p * F p) (Icc a b ×ˢ Ioo 0 Real.pi) := by
  have hK : IsCompact (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hKs : (Icc a b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ⊆ Dm := fun p hp => mem_Dm_of_pos (ha.trans_le hp.1.1) hp.2
  obtain ⟨N, hN⟩ := hK.exists_bound_of_continuousOn (cFt.mono hKs)
  have hsub : (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := prod_mono (fun x hx => ha.trans_le hx.1) subset_rfl
  have hm : MeasurableSet (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) := measurableSet_Icc.prod measurableSet_Ioo
  have hsub' : (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ Icc a b ×ˢ Icc 0 Real.pi := prod_mono subset_rfl Ioo_subset_Icc_self
  haveI : IsFiniteMeasure (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hsub').trans_lt hK.measure_lt_top⟩
  have h1 : MemLp φt 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) :=
    MemLp.of_bound ((cFt.mono (hsub'.trans hKs)).aestronglyMeasurable hm) N ((ae_restrict_mem hm).mono fun p hp => hN p (hsub' hp))
  have h2 : MemLp F 2 (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) := (Lp.memLp F).mono_measure (Measure.restrict_mono hsub le_rfl)
  exact h1.integrable_mul h2

theorem prod_left {k : ℝ × ℝ → ℝ} {A B : Set ℝ} (h : IntegrableOn k (A ×ˢ B)) : IntegrableOn (fun s => ∫ t in B, k (s, t)) A := by
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h
  exact h.integral_prod_left

theorem prod_int {k : ℝ × ℝ → ℝ} {A B : Set ℝ} (h : IntegrableOn k (A ×ˢ B)) : ∫ p in A ×ˢ B, k p = ∫ s in A, ∫ t in B, k (s, t) := by
  rw [IntegrableOn, Measure.volume_eq_prod] at h
  rw [Measure.volume_eq_prod, setIntegral_prod _ h]

/-- From the tested identity to almost every line. -/
theorem ae_of_weak (cFt : ContinuousOn φt Dm) (cGt : ContinuousOn ψt Dm) {S : Set ℝ} (hS : IsOpen S) (hS0 : S ⊆ Ioi 0)
    (h : ∀ η : ℝ → ℝ, ContDiff ℝ ∞ η → HasCompactSupport η → tsupport η ⊆ S → ∫ p in strip, η p.1 * (φt p * G p + ψt p * F p) = 0) :
    ∀ᵐ s, s ∈ S → ∫ t in Ioo 0 Real.pi, (φt (s, t) * G (s, t) + ψt (s, t) * F (s, t)) = 0 := by
  have hi : ∀ a b : ℝ, 0 < a → IntegrableOn (fun p => φt p * G p + ψt p * F p) (Icc a b ×ˢ Ioo 0 Real.pi) := fun a b ha =>
    (integrable_part cFt G ha).add (integrable_part cGt F ha)
  have hcomp : ∀ K : Set ℝ, IsCompact K → K ⊆ S → ∃ a b : ℝ, 0 < a ∧ K ⊆ Icc a b := fun K hK hKS => by
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, 1, one_pos, empty_subset _⟩
    · obtain ⟨a, ha⟩ := hK.exists_isLeast hne
      obtain ⟨b, hb⟩ := hK.exists_isGreatest hne
      exact ⟨a, b, hS0 (hKS ha.1), fun x hx => ⟨ha.2 hx, hb.2 hx⟩⟩
  refine hS.ae_eq_zero_of_integral_contDiff_smul_eq_zero ?_ fun η h1 h2 h3 => ?_
  · refine (locallyIntegrableOn_iff hS.isLocallyClosed).2 fun K hKS hK => ?_
    obtain ⟨a, b, ha, hab⟩ := hcomp K hK hKS
    exact (prod_left (hi a b ha)).mono_set hab
  · obtain ⟨a, b, ha, hab⟩ := hcomp _ h2 h3
    have h4 := h η h1 h2 h3
    have hsub : (Icc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := prod_mono (fun x hx => ha.trans_le hx.1) subset_rfl
    have hz : ∀ s, s ∉ Icc a b → η s = 0 := fun s hs => image_eq_zero_of_notMem_tsupport fun h5 => hs (hab h5)
    obtain ⟨N, hN⟩ := h2.exists_bound_of_continuous h1.continuous
    have h5 : Integrable (fun p : ℝ × ℝ => η p.1 * (φt p * G p + ψt p * F p)) (volume.restrict (Icc a b ×ˢ Ioo 0 Real.pi)) :=
      (hi a b ha).bdd_mul (h1.continuous.comp continuous_fst).aestronglyMeasurable (.of_forall fun p => hN p.1)
    have h6 : ∫ p in strip, η p.1 * (φt p * G p + ψt p * F p) = ∫ p in Icc a b ×ˢ Ioo 0 Real.pi, η p.1 * (φt p * G p + ψt p * F p) := by
      refine (setIntegral_eq_of_subset_of_forall_diff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo) hsub fun p hp => ?_).symm.symm
      rw [hz p.1 (fun h7 => hp.2 ⟨h7, hp.1.2⟩), zero_mul]
    rw [h6, prod_int h5] at h4
    refine Eq.trans ?_ h4
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Icc a b)]
    · refine setIntegral_congr_fun measurableSet_Icc fun s _ => ?_
      simp only [smul_eq_mul]
      rw [integral_const_mul]
    · intro s hs
      rw [hz s hs, zero_smul]

/-- A cutoff with the derivative `-η`. -/
theorem hasDerivAt_cut {η : ℝ → ℝ} (hη : Continuous η) (b s : ℝ) : HasDerivAt (fun s => ∫ x in s..b, η x) (-η s) s :=
  intervalIntegral.integral_hasDerivAt_left (hη.intervalIntegrable _ _) hη.aestronglyMeasurable.stronglyMeasurableAtFilter hη.continuousAt

theorem supp_bounds {η : ℝ → ℝ} (h2 : HasCompactSupport η) {S : Set ℝ} (hS : S.Nonempty) (hSc : S.OrdConnected) (h3 : tsupport η ⊆ S) :
    ∃ a ∈ S, ∃ b ∈ S, ∀ s, s ∉ Icc a b → η s = 0 := by
  rcases (tsupport η).eq_empty_or_nonempty with h | hne
  · obtain ⟨x, hx⟩ := hS
    exact ⟨x, hx, x, hx, fun s _ => image_eq_zero_of_notMem_tsupport (by rw [h]; exact notMem_empty _)⟩
  · obtain ⟨a, ha⟩ := h2.exists_isLeast hne
    obtain ⟨b, hb⟩ := h2.exists_isGreatest hne
    exact ⟨a, h3 ha.1, b, h3 hb.1, fun s hs => image_eq_zero_of_notMem_tsupport fun h5 => hs ⟨ha.2 h5, hb.2 h5⟩⟩

theorem cut_zero_right {η : ℝ → ℝ} {a b s : ℝ} (h : ∀ s, s ∉ Icc a b → η s = 0) (hs : b ≤ s) : ∫ x in s..b, η x = 0 := by
  rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le hs, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
  exact fun x hx => h x fun h' => absurd h'.2 (not_le.2 hx.1)

theorem cut_zero_left {η : ℝ → ℝ} {a b s : ℝ} (h : ∀ s, s ∉ Icc a b → η s = 0) (hη : Continuous η) (hs : s ≤ a) : ∫ x in s..a, η x = 0 := by
  rw [intervalIntegral.integral_of_le hs, integral_Ioc_eq_integral_Ioo, setIntegral_eq_zero_of_forall_eq_zero]
  exact fun x hx => h x fun h' => absurd h'.1 (not_le.2 hx.2)

/-- The pair of the left end is bounded for bounded `s`. -/
theorem left_bounded (cF : ContinuousOn φ Dm) (cG : ContinuousOn ψ Dm) (E : LeftEnd φ ψ) (b : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ p ∈ Dm, p.1 ≤ b → |φ p| ≤ C ∧ |ψ p| ≤ C := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := E.corner
  have hK : IsCompact ((Icc 0 b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) :=
    (isCompact_Icc.prod isCompact_Icc).inter_right
      ((isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, 0)) (by fun_prop) (by fun_prop)).inter
        (isClosed_le (f := fun _ => r) (g := fun p : ℝ × ℝ => dist p (0, Real.pi)) (by fun_prop) (by fun_prop)))
  have hKs : ((Icc 0 b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) ⊆ Dm := fun p hp =>
    ⟨⟨hp.1.1.1, hp.1.2⟩, fun h => by have := hp.2.1; rw [h, dist_self] at this; linarith, fun h => by
      have := hp.2.2; rw [h, dist_self] at this; linarith⟩
  obtain ⟨M₁, hM1⟩ := hK.exists_bound_of_continuousOn (cF.mono hKs)
  obtain ⟨M₂, hM2⟩ := hK.exists_bound_of_continuousOn (cG.mono hKs)
  have h5 : ∀ {d : ℝ}, 0 ≤ d → d ≤ r → C * d ^ (1 / 2 : ℝ) ≤ C + |M₁| + |M₂| := fun {d} h0 hd => by
    have := Real.rpow_le_one h0 (hd.trans hr1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    nlinarith [abs_nonneg M₁, abs_nonneg M₂]
  refine ⟨C + |M₁| + |M₂|, by positivity, fun p hp hb => ?_⟩
  by_cases c1 : dist p (0, 0) ≤ r
  · obtain ⟨x, y⟩ := (h p hp).1 c1
    exact ⟨x.trans (h5 dist_nonneg c1), y.trans (h5 dist_nonneg c1)⟩
  by_cases c2 : dist p (0, Real.pi) ≤ r
  · obtain ⟨x, y⟩ := (h p hp).2 c2
    exact ⟨x.trans (h5 dist_nonneg c2), y.trans (h5 dist_nonneg c2)⟩
  have hpK : p ∈ ((Icc 0 b ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ∩ {p | r ≤ dist p (0, 0) ∧ r ≤ dist p (0, Real.pi)}) :=
    ⟨⟨⟨hp.1.1, hb⟩, hp.1.2⟩, (lt_of_not_ge c1).le, (lt_of_not_ge c2).le⟩
  exact ⟨(hM1 p hpK).trans (by linarith [le_abs_self M₁, abs_nonneg M₂]), (hM2 p hpK).trans (by linarith [le_abs_self M₂, abs_nonneg M₁])⟩

/-- **The rows of the left side.** -/
theorem left_row (hL : 11.3525 ≤ L) (h : CutPair L σ F G) (M : Mode potL σ φ ψ φs ψs φt ψt) (E : LeftEnd φ ψ) :
    ∀ᵐ s, s ∈ Ioo 0 (jun L) → ∫ t in Ioo 0 Real.pi, (φt (s, t) * G (s, t) + ψt (s, t) * F (s, t)) = 0 := by
  have hj : 0 < jun L := by unfold jun; linarith
  refine ae_of_weak M.cFt M.cGt isOpen_Ioo (fun s hs => hs.1) fun η h1 h2 h3 => ?_
  obtain ⟨a, ha, b, hb, hz⟩ := supp_bounds h2 (nonempty_Ioo.2 hj) ordConnected_Ioo h3
  have dχ := hasDerivAt_cut h1.continuous b
  have hχ0 : ∀ s, b ≤ s → (∫ x in s..b, η x) = 0 := fun s hs => cut_zero_right hz hs
  have cχ : Continuous fun s => ∫ x in s..b, η x := continuous_iff_continuousAt.2 fun s => (dχ s).continuousAt
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := 0) (b := b)).exists_bound_of_continuousOn cχ.continuousOn
  have hN' : ∀ s, 0 ≤ s → |∫ x in s..b, η x| ≤ |N| := fun s hs => by
    rcases le_total s b with h4 | h4
    · exact (hN s ⟨hs, h4⟩).trans (le_abs_self N)
    · rw [hχ0 s h4, abs_zero]; exact abs_nonneg _
  obtain ⟨C₁, hC1, hb1⟩ := left_bounded M.cF M.cG E b
  refine row_weak (χ := fun s => ∫ x in s..b, η x) (η := η) hL h M (fun p hp h4 => ?_) cont_potential dχ h1.continuous ha.1 hz
    (fun t ht => by rw [E.left t ht, mul_zero]) ?_ ⟨|N| * C₁ * Real.exp b, by positivity, fun p hp => ?_⟩
  · have h5 : p.1 < jun L := by
      by_contra h6
      exact h4 (hχ0 _ (hb.2.le.trans (not_lt.1 h6)))
    rw [cutV, if_pos h5]
  · obtain ⟨C, r, hC, hr, hr1, h4⟩ := E.corner
    refine ⟨|N| * C, r, by positivity, hr, hr1, fun p hp => ?_⟩
    have k : ∀ x y : ℝ, |x| ≤ C * y → |(∫ x in p.1..b, η x) * x| ≤ |N| * C * y := fun x y hx => by
      rw [abs_mul, mul_assoc]; exact mul_le_mul (hN' _ hp.1.1) hx (abs_nonneg _) (abs_nonneg _)
    exact ⟨fun h5 => ⟨k _ _ ((h4 p hp).1 h5).1, k _ _ ((h4 p hp).1 h5).2⟩, fun h5 => ⟨k _ _ ((h4 p hp).2 h5).1, k _ _ ((h4 p hp).2 h5).2⟩⟩
  · have k : ∀ x : ℝ, (p.1 ≤ b → |x| ≤ C₁) → |(∫ x in p.1..b, η x) * x| ≤ |N| * C₁ * Real.exp b * Real.exp (-p.1) := fun x hx => by
      rcases le_total p.1 b with h4 | h4
      · have h5 : 1 ≤ Real.exp b * Real.exp (-p.1) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        rw [abs_mul, mul_assoc (|N| * C₁)]
        calc _ ≤ |N| * C₁ := mul_le_mul (hN' _ hp.1.1) (hx h4) (abs_nonneg _) (abs_nonneg _)
          _ ≤ _ := le_mul_of_one_le_right (by positivity) h5
      · rw [hχ0 _ h4, zero_mul, abs_zero]; positivity
    exact ⟨k _ fun h4 => (hb1 p hp h4).1, k _ fun h4 => (hb1 p hp h4).2⟩

/-- **The rows of the right side.** -/
theorem right_row (hL : 11.3525 ≤ L) (h : CutPair L σ F G) (M : Mode (potR L) σ φ ψ φs ψs φt ψt) (E : RightEnd φ ψ) :
    ∀ᵐ s, s ∈ Ioi (jun L) → ∫ t in Ioo 0 Real.pi, (φt (s, t) * G (s, t) + ψt (s, t) * F (s, t)) = 0 := by
  have hj : 0 < jun L := by unfold jun; linarith
  refine ae_of_weak M.cFt M.cGt isOpen_Ioi (fun s hs => hj.trans hs) fun η h1 h2 h3 => ?_
  obtain ⟨a, ha, b, hb, hz⟩ := supp_bounds h2 nonempty_Ioi ordConnected_Ioi h3
  have ha0 : 0 < a := hj.trans ha
  have dχ := hasDerivAt_cut h1.continuous a
  have hχ0 : ∀ s, s ≤ a → (∫ x in s..a, η x) = 0 := fun s hs => cut_zero_left hz h1.continuous hs
  have hχ1 : ∀ s, b ≤ s → (∫ x in s..a, η x) = ∫ x in b..a, η x := fun s hs => by
    rw [← intervalIntegral.integral_add_adjacent_intervals (h1.continuous.intervalIntegrable s b) (h1.continuous.intervalIntegrable b a),
      cut_zero_right hz hs, zero_add]
  have cχ : Continuous fun s => ∫ x in s..a, η x := continuous_iff_continuousAt.2 fun s => (dχ s).continuousAt
  obtain ⟨N, hN⟩ := (isCompact_Icc (a := a) (b := max a b)).exists_bound_of_continuousOn cχ.continuousOn
  have hN' : ∀ s, |∫ x in s..a, η x| ≤ |N| := fun s => by
    rcases le_total s a with h4 | h4
    · rw [hχ0 s h4, abs_zero]; exact abs_nonneg _
    rcases le_total s (max a b) with h5 | h5
    · exact (hN s ⟨h4, h5⟩).trans (le_abs_self N)
    · have h6 := (le_max_right a b).trans h5
      have h7 := hN (max a b) ⟨le_max_left _ _, le_rfl⟩
      rw [hχ1 s h6]
      rw [hχ1 _ (le_max_right a b)] at h7
      exact h7.trans (le_abs_self N)
  obtain ⟨C, X, ht⟩ := E
  have hK : IsCompact (Icc a X ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) := isCompact_Icc.prod isCompact_Icc
  have hKs : (Icc a X ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ)) ⊆ Dm := fun p hp => mem_Dm_of_pos (ha0.trans_le hp.1.1) hp.2
  obtain ⟨M₁, hM1⟩ := hK.exists_bound_of_continuousOn (M.cF.mono hKs)
  obtain ⟨M₂, hM2⟩ := hK.exists_bound_of_continuousOn (M.cG.mono hKs)
  refine row_weak (χ := fun s => ∫ x in s..a, η x) (η := η) hL h M (fun p hp h4 => ?_) (by unfold potR; fun_prop) dχ h1.continuous ha0 hz
    (fun t _ => by simp only [hχ0 0 ha0.le, zero_mul]) ?_ ⟨|N| * (|C| + (|M₁| + |M₂|) * Real.exp X), by positivity, fun p hp => ?_⟩
  · have h5 : ¬p.1 < jun L := fun h6 => h4 (hχ0 _ (h6.le.trans (le_of_lt ha)))
    rw [cutV, if_neg h5]
  · refine ⟨0, min a 1, le_rfl, lt_min ha0 one_pos, min_le_right _ _, fun p hp => ?_⟩
    have k : ∀ t₀ : ℝ, dist p (0, t₀) ≤ min a 1 → p.1 ≤ a := fun t₀ h4 => by
      rw [Prod.dist_eq] at h4
      have h5 := (le_max_left _ _).trans (h4.trans (min_le_left _ _))
      rw [Real.dist_eq, sub_zero] at h5
      exact (le_abs_self _).trans h5
    exact ⟨fun h4 => by simp only [hχ0 _ (k _ h4)]; simp, fun h4 => by simp only [hχ0 _ (k _ h4)]; simp⟩
  · have k : ∀ x M₀ : ℝ, |M₀| ≤ |M₁| + |M₂| → (X ≤ p.1 → |x| ≤ C * Real.exp (-p.1)) → (a ≤ p.1 → p.1 ≤ X → |x| ≤ M₀) →
        |(∫ x in p.1..a, η x) * x| ≤ |N| * (|C| + (|M₁| + |M₂|) * Real.exp X) * Real.exp (-p.1) := fun x M₀ h0 hx hx' => by
      rcases le_total p.1 a with h4 | h4
      · rw [hχ0 _ h4, zero_mul, abs_zero]; positivity
      rw [abs_mul, mul_assoc]
      refine mul_le_mul (hN' _) ?_ (abs_nonneg _) (abs_nonneg _)
      have e0 := Real.exp_pos (-p.1)
      rcases le_total X p.1 with h5 | h5
      · refine (hx h5).trans (mul_le_mul_of_nonneg_right ((le_abs_self C).trans (le_add_of_nonneg_right (by positivity))) e0.le)
      · have h6 : 1 ≤ Real.exp X * Real.exp (-p.1) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
        calc |x| ≤ |M₁| + |M₂| := (hx' h4 h5).trans ((le_abs_self _).trans h0)
          _ ≤ (|M₁| + |M₂|) * (Real.exp X * Real.exp (-p.1)) := le_mul_of_one_le_right (by positivity) h6
          _ ≤ |C| * Real.exp (-p.1) + (|M₁| + |M₂|) * (Real.exp X * Real.exp (-p.1)) := le_add_of_nonneg_left (by positivity)
          _ = _ := by ring
    exact ⟨k _ M₁ (by linarith [abs_nonneg M₂]) (fun h4 => (ht p hp.1 h4).1) fun h4 h5 => hM1 p ⟨⟨h4, h5⟩, hp.1.2⟩,
      k _ M₂ (by linarith [abs_nonneg M₁]) (fun h4 => (ht p hp.1 h4).2) fun h4 h5 => hM2 p ⟨⟨h4, h5⟩, hp.1.2⟩⟩

end LevelCrossing.ThirdRow
