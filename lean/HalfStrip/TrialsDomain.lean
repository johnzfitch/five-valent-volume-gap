/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): the trial functions are in the domain of the strip operator.
-/
import HalfStrip.TrialsPiece

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

variable {N D : ℕ} {x : ℕ → ℝ} {P : ℕ → ℝ → ℝ}

theorem poly_cont (hx : Part N x) {P : ℝ → ℝ} (hP : Poly ℝ N x P) : ContinuousOn P (Icc 0 1) := by
  have key : ∀ n ≤ N, ContinuousOn P (Icc 0 (x n)) := fun n => by
    induction n with
    | zero => intro _; rw [hx.1, Icc_self]; exact continuousOn_singleton _ _
    | succ n ih =>
      intro hn
      obtain ⟨p, hp⟩ := hP n hn
      have h1 : ContinuousOn P (Icc (x n) (x (n + 1))) := (Polynomial.continuous _).continuousOn.congr hp
      rw [← Icc_union_Icc_eq_Icc (hx.nonneg (by omega)) (hx.2.2 n hn).le]
      exact (ih (by omega)).union_of_isClosed h1 isClosed_Icc isClosed_Icc
  have := key N le_rfl
  rwa [hx.2.1] at this

theorem exp_mem {s : ℝ} (hs : 0 ≤ s) : Real.exp (-s) ∈ Icc (0 : ℝ) 1 := ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.2 (neg_nonpos.2 hs)⟩

theorem poly_exp (hx : Part N x) {P : ℝ → ℝ} (hP : Poly ℝ N x P) : ContinuousOn (fun s => P (Real.exp (-s))) (Ici 0) :=
  (poly_cont hx hP).comp (by fun_prop) fun _ hs => exp_mem hs

theorem tr_cont (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (D : ℕ) : ContinuousOn (tr D P) closedStrip := by
  unfold tr
  refine ContinuousOn.mul (by fun_prop) (continuousOn_finsetSum _ fun n _ => ContinuousOn.mul ?_ (by fun_prop))
  exact (poly_exp hx (hP n)).comp continuousOn_fst fun p hp => hp.1

/-- Between two breakpoints. -/
theorem exists_slab (hx : Part N x) {y : ℝ} (h0 : 0 < y) (h1 : y < 1) (h : ∀ i ≤ N, y ≠ x i) : ∃ i < N, y ∈ Ioo (x i) (x (i + 1)) := by
  have key : ∀ n ≤ N, y < x n → ∃ i < N, y ∈ Ioo (x i) (x (i + 1)) := fun n => by
    induction n with
    | zero => intro _ h2; rw [hx.1] at h2; exact absurd h2 (not_lt.2 h0.le)
    | succ n ih =>
      intro hn h2
      rcases lt_or_ge y (x n) with h3 | h3
      · exact ih (by omega) h3
      · exact ⟨n, hn, lt_of_le_of_ne h3 (h n (by omega)).symm, h2⟩
  exact key N le_rfl (hx.2.1 ▸ h1)

theorem countable_breaks (N : ℕ) (x : ℕ → ℝ) : {s : ℝ | ∃ i ≤ N, Real.exp (-s) = x i}.Countable := by
  have : {s : ℝ | ∃ i ≤ N, Real.exp (-s) = x i} = ⋃ i ∈ Iic N, {s : ℝ | Real.exp (-s) = x i} := by ext s; simp
  rw [this]
  exact (Set.finite_Iic N).countable.biUnion fun i _ => Set.Subsingleton.countable fun s hs t ht =>
    neg_injective (Real.exp_injective ((show _ = _ from hs).trans (show _ = _ from ht).symm))

/-- The `t`-derivative. -/
theorem tr_dt (D : ℕ) (P : ℕ → ℝ → ℝ) (s t : ℝ) : HasDerivAt (fun t => tr D P (s, t))
    (∑ n ∈ Finset.range (D + 1), P n (Real.exp (-s)) * fderiv ℝ (pre fun q => sn n q.2) (Real.exp (-s), t) (0, 1)) t := by
  have e : (fun t => tr D P (s, t)) = fun t => ∑ n ∈ Finset.range (D + 1), P n (Real.exp (-s)) * pre (fun q => sn n q.2) (Real.exp (-s), t) := by
    ext t
    simp only [tr, pre, hh, sn, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ => by ring
  rw [e]
  refine HasDerivAt.fun_sum fun n _ => (hasDerivAt_snd ?_ _ t).const_mul _
  exact pre_smooth n
where
  pre_smooth (n : ℕ) : ContDiff ℝ 2 (pre fun q => sn n q.2) := by
    have := sn_smooth n
    unfold pre hh
    fun_prop

theorem tr_dt_cont (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (D : ℕ) :
    ContinuousOn (fun p : ℝ × ℝ => deriv (fun t => tr D P (p.1, t)) p.2) (Ici 0 ×ˢ univ) := by
  simp only [(tr_dt D P _ _).deriv]
  refine continuousOn_finsetSum _ fun n _ => ContinuousOn.mul ?_ (Continuous.continuousOn ?_)
  · exact (poly_exp hx (hP n)).comp continuousOn_fst fun p hp => hp.1
  · exact (contDiff_dt (tr_dt.pre_smooth n)).continuous.comp (by fun_prop : Continuous fun p : ℝ × ℝ => (Real.exp (-p.1), p.2))

theorem mixed_ae_bound (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (D : ℕ) :
    AEStronglyMeasurable (mixed (tr D P)) (volume.restrict strip) ∧ ∃ M, 0 ≤ M ∧ ∀ᵐ p ∂volume.restrict strip, |mixed (tr D P) p| ≤ M := by
  obtain ⟨h1, C, hC, h2⟩ := pw_bound orth_cs hx (pw_mixed hP D)
  refine ⟨h1, C, hC, ?_⟩
  filter_upwards [h2, ae_restrict_mem measurableSet_strip] with p h3 hp
  exact h3.trans (mul_le_of_le_one_right hC (exp_mem (le_of_lt hp.1)).2)

theorem box_le {s t : ℝ} (ht : t ≤ Real.pi) : volume.restrict (Ioc 0 s ×ˢ Ioc 0 t : Set (ℝ × ℝ)) ≤ volume.restrict strip :=
  (Measure.restrict_mono (μ := volume) (box_mono (le_refl s) ht) le_rfl).trans (restrict_box_le s)

theorem mixed_int (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (D : ℕ) (s : ℝ) {t : ℝ} (ht : t ≤ Real.pi) :
    IntegrableOn (mixed (tr D P)) (Ioc 0 s ×ˢ Ioc 0 t) := by
  obtain ⟨h1, M, -, h2⟩ := mixed_ae_bound hx hP D
  have : IsFiniteMeasure (volume.restrict (Ioc 0 s ×ˢ Ioc 0 t : Set (ℝ × ℝ))) := ⟨by rw [Measure.restrict_apply_univ]; exact volume_box_lt_top _ _⟩
  exact Integrable.of_bound (h1.mono_measure (box_le ht)) M (ae_mono (box_le ht) h2)

/-- A trial function is the double primitive of its mixed derivative. -/
theorem tr_dprim (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (h1 : ∀ n, P n 1 = 0) (D : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi) :
    ∫ p in Ioc 0 s ×ˢ Ioc 0 t, mixed (tr D P) p = tr D P (s, t) := by
  have hi : Integrable (mixed (tr D P)) ((volume.restrict (Ioc 0 s)).prod (volume.restrict (Ioc 0 t))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact mixed_int hx hP D s ht.2
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hi]
  have e1 : ∀ᵐ y ∂volume.restrict (Ioc 0 t), ∫ r in Ioc 0 s, mixed (tr D P) (r, y) = deriv (fun t => tr D P (s, t)) y := by
    filter_upwards [hi.prod_left_ae] with y hy
    have hc : ContinuousOn (fun r => deriv (fun t => tr D P (r, t)) y) (Icc 0 s) :=
      (tr_dt_cont hx hP D).comp (f := fun r => (r, y)) (by fun_prop) fun r hr => ⟨hr.1, mem_univ _⟩
    rw [← intervalIntegral.integral_of_le hs]
    refine (integral_eq_of_hasDerivAt_off_countable_of_le (fun r => deriv (fun t => tr D P (r, t)) y) (fun r => mixed (tr D P) (r, y)) hs
      (countable_breaks N x) hc (fun r hr => ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 hy)).trans ?_
    · obtain ⟨i, hi, hri⟩ := exists_slab hx (Real.exp_pos (-r)) (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hr.1.1)) fun i hi h => hr.2 ⟨i, hi, h⟩
      obtain ⟨g, hg, -, h⟩ := tr_near hP D hi
      have h2 := up_smooth (mode_smooth sn_smooth (pre_mem hg))
      have h3 : ∀ᶠ r' in 𝓝 r, ∀ᶠ t in 𝓝 y, tr D P (r', t) = up (pre g) (r', t) := Filter.Eventually.curry_nhds (h (r, y) hri)
      have h4 : (fun r => deriv (fun t => tr D P (r, t)) y) =ᶠ[𝓝 r] fun r => fderiv ℝ (up (pre g)) (r, y) (0, 1) :=
        h3.mono fun r' hr' => (EventuallyEq.deriv_eq hr').trans (hasDerivAt_snd h2 r' y).deriv
      exact ((hasDerivAt_fst h2 r y).congr_of_eventuallyEq h4).differentiableAt.hasDerivAt
    · simp only [(tr_dt D P 0 _).deriv, neg_zero, Real.exp_zero, h1, zero_mul, Finset.sum_const_zero, sub_zero]
  rw [integral_congr_ae e1, ← intervalIntegral.integral_of_le ht.1]
  have hc : Continuous fun y => deriv (fun t => tr D P (s, t)) y :=
    (tr_dt_cont hx hP D).comp_continuous (f := fun y => (s, y)) (by fun_prop) fun y => ⟨hs, mem_univ _⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => (tr_dt D P s y).differentiableAt.hasDerivAt) (hc.intervalIntegrable _ _)]
  simp [tr]

/-- The trial functions are in the domain. -/
theorem tr_inDomain (hx : Part N x) (hP : ∀ n, Poly ℝ N x (P n)) (h1 : ∀ n, P n 1 = 0) (D : ℕ) (lam : ℤ) (c : ℝ) :
    ∃ q : H × H, InDomain 0 (1 / 2) lam c False q ∧ q.1 =ᵐ[volume.restrict strip] tr D P ∧
      q.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c (tr D P) := by
  obtain ⟨a1, C₁, -, a2⟩ := pw_bound orth_sn hx (pw_tr hP D)
  obtain ⟨a3, C₂, -, a4⟩ := pw_bound orth_cs hx (pw_stripL (K := ℝ) (lam := lam) (c := c) (q := c ^ 2) rfl hP D)
  have m1 := memLp_of_bound a1 a2
  have m2 := memLp_of_bound a3 a4
  obtain ⟨-, M, hM, hb⟩ := mixed_ae_bound hx hP D
  have hF : ∀ p ∈ closedStrip, |tr D P p| ≤ M * (p.1 * p.2) := fun p hp => by
    obtain ⟨b1, b2, b3⟩ := id hp
    rw [show tr D P p = tr D P (p.1, p.2) from rfl, ← tr_dprim hx hP h1 D b1 ⟨b2, b3⟩, ← Real.norm_eq_abs]
    have hv : volume.real (Ioc 0 p.1 ×ˢ Ioc 0 p.2) = p.1 * p.2 := by
      rw [Measure.volume_eq_prod, measureReal_prod_prod, Real.volume_real_Ioc_of_le b1, Real.volume_real_Ioc_of_le b2, sub_zero, sub_zero]
    rw [← hv]
    exact norm_setIntegral_le_of_norm_le_const_ae' (volume_box_lt_top _ _) ((ae_restrict_iff' (measurableSet_Ioc.prod measurableSet_Ioc)).1 (ae_mono (box_le b3) hb))
  refine ⟨(m1.toLp _, m2.toLp _), ⟨tr D P, tr_cont hx hP D, m1.coeFn_toLp, fun t _ => ?_, fun s _ => ?_, fun h => h.elim, ?_, fun s t hs' ht => ?_⟩,
    m1.coeFn_toLp, m2.coeFn_toLp⟩
  · simp [tr, h1]
  · simp [tr]
  · have hd : ∀ (p : ℝ × ℝ) (b : ℝ), p.1 ≤ dist p (0, b) := fun p b => by
      rw [Prod.dist_eq, Real.dist_eq, sub_zero]
      exact (le_abs_self _).trans (le_max_left _ _)
    have key : ∀ p ∈ closedStrip, ∀ b, |tr D P p| ≤ M * Real.pi * dist p (0, b) ^ (1 : ℝ) := fun p hp b => by
      refine (hF p hp).trans ?_
      rw [Real.rpow_one, mul_assoc, mul_comm Real.pi]
      exact mul_le_mul_of_nonneg_left (mul_le_mul (hd p b) hp.2.2 hp.2.1 dist_nonneg) hM
    exact ⟨1, one_pos, M * Real.pi, fun p hp => ⟨fun _ => key p hp 0, fun _ => key p hp Real.pi⟩⟩
  · have hae : ∀ᵐ p ∂volume.restrict (Ioc 0 s ×ˢ Ioc 0 t), 2 * mixed (tr D P) p =
        m2.toLp _ p - potential 0 (1 / 2) lam c p * tr D P p := by
      filter_upwards [ae_mono (box_le ht.2) m2.coeFn_toLp] with p hp
      rw [hp]; change _ = 2 * mixed (tr D P) p + _ - _; ring
    refine ⟨((mixed_int hx hP D s ht.2).const_mul 2).congr hae, ?_⟩
    rw [← integral_congr_ae hae, integral_const_mul, tr_dprim hx hP h1 D hs' ht]
    ring

end HalfStrip.Trial
