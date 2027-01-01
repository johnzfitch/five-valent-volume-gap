/-
Proposition 9.1 of "The Spectrum on the Half-Strip" (`strip.tex`): the graph vectors of the core functions, which vanish near the corners, are
limits of graph vectors of trial functions with global polynomials.
-/
import HalfStrip.TrialsWeier
import HalfStrip.TrialsBound
import HalfStrip.TrialsGraph

namespace HalfStrip.Trial

open MeasureTheory Set Corner Filter Topology

/-- `1 / h²` for `h ≥ h₀`, smooth and zero near `h = 0`. -/
theorem exists_inv_sq {h₀ : ℝ} (h : 0 < h₀) : ∃ w : ℝ → ℝ, ContDiff ℝ 2 w ∧ ∀ y, h₀ ≤ y → w y * y ^ 2 = 1 := by
  refine ⟨fun y => Real.smoothTransition (2 * y / h₀ - 1) / y ^ 2, contDiff_iff_contDiffAt.2 fun y => ?_, fun y hy => ?_⟩
  · rcases le_or_gt y 0 with h1 | h1
    · have : (fun y => Real.smoothTransition (2 * y / h₀ - 1) / y ^ 2) =ᶠ[𝓝 y] fun _ => 0 := by
        filter_upwards [gt_mem_nhds (h1.trans_lt (half_pos h))] with z hz
        rw [Real.smoothTransition.zero_of_nonpos, zero_div]
        rw [sub_nonpos, div_le_one h]; linarith
      exact contDiffAt_const.congr_of_eventuallyEq this
    · have h2 : ContDiff ℝ 2 fun y => Real.smoothTransition (2 * y / h₀ - 1) := Real.smoothTransition.contDiff.comp (by fun_prop)
      exact h2.contDiffAt.div (by fun_prop) (pow_pos h1 2).ne'
  · have h1 : 0 < y := h.trans_le hy
    beta_reduce
    rw [Real.smoothTransition.eq_one_iff_one_le.2, div_mul_cancel₀ _ (pow_pos h1 2).ne']
    rw [le_sub_iff_add_le, le_div_iff₀ h]; linarith

theorem hh_pos_closed {p : ℝ × ℝ} (hp : p ∈ closedStrip) (h0 : p ≠ (0, 0)) : 0 < hh (Real.exp (-p.1), p.2) := by
  obtain ⟨a1, a3, a4⟩ := hp
  have a1 : 0 ≤ p.1 := a1
  have e : hh (Real.exp (-p.1), p.2) = (1 - Real.exp (-p.1)) ^ 2 + 2 * (Real.exp (-p.1) * (1 - Real.cos p.2)) := by unfold hh; ring
  have hx := Real.exp_pos (-p.1)
  have hcos := Real.cos_le_one p.2
  rw [e]
  rcases a1.eq_or_lt with b1 | b1
  · have b2 : 0 < p.2 := lt_of_le_of_ne a3 fun b2 => h0 (Prod.ext b1.symm b2.symm)
    have h1 : Real.cos p.2 < 1 := by
      rw [← Real.cos_zero]; exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl a4 b2
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos two_pos (mul_pos hx (sub_pos.2 h1)))
  · have h1 : 0 < 1 - Real.exp (-p.1) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 b1))
    exact add_pos_of_pos_of_nonneg (pow_pos h1 2) (mul_nonneg two_pos.le (mul_nonneg hx.le (sub_nonneg.2 hcos)))

/-- `H` has a positive lower bound away from the corner, for bounded `s`. -/
theorem exists_hh_ge (s₀ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ h₀ > 0, ∀ p ∈ closedStrip, p.1 ≤ s₀ → r ≤ dist p (0, 0) → h₀ ≤ hh (Real.exp (-p.1), p.2) := by
  have hc : Continuous fun p : ℝ × ℝ => hh (Real.exp (-p.1), p.2) := by unfold hh; fun_prop
  have hcl : IsClosed {p : ℝ × ℝ | r ≤ dist p (0, 0)} := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK := ((isCompact_Icc (a := (0 : ℝ)) (b := s₀)).prod (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi))).inter_right hcl
  have hpos : ∀ p ∈ Icc 0 s₀ ×ˢ Icc 0 Real.pi ∩ {p : ℝ × ℝ | r ≤ dist p (0, 0)}, 0 < hh (Real.exp (-p.1), p.2) := fun p hp => by
    refine hh_pos_closed ⟨hp.1.1.1, hp.1.2⟩ fun h => ?_
    have h2 : r ≤ dist p (0, 0) := hp.2
    rw [h, dist_self] at h2
    exact absurd h2 (not_le.2 hr)
  obtain ⟨h₀, hh₀, hle⟩ := hK.exists_forall_le' hc.continuousOn hpos
  exact ⟨h₀, hh₀, fun p hp h1 h2 => hle p ⟨⟨⟨hp.1, h1⟩, hp.2⟩, h2⟩⟩

/-- The mixed derivative vanishes where the function does: on an open set, and on its closure by continuity. -/
theorem mixed_zero {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) {s₀ : ℝ} (h0 : 0 ≤ s₀) (h : ∀ p ∈ closedStrip, s₀ ≤ p.1 → G p = 0) :
    ∀ p ∈ closedStrip, s₀ ≤ p.1 → mixed G p = 0 := by
  have a1 : closure (Ioi s₀ ×ˢ Ioo 0 Real.pi) ⊆ {p | mixed G p = 0} := by
    refine closure_minimal (fun p hp => ?_) (isClosed_eq (mixed_continuous hG) continuous_const)
    have : G =ᶠ[𝓝 p] fun _ => 0 := by
      filter_upwards [(isOpen_Ioi.prod isOpen_Ioo).mem_nhds hp] with q hq
      have b1 : s₀ < q.1 := hq.1
      exact h q ⟨h0.trans b1.le, hq.2.1.le, hq.2.2.le⟩ b1.le
    rw [mem_ofPred_eq, mixed_congr this]
    simp [mixed]
  rw [closure_prod_eq, closure_Ioi, closure_Ioo Real.pi_pos.ne] at a1
  exact fun p hp h => a1 ⟨h, hp.2⟩

/-- A core function is the prefactor times a smooth function with the same zeros. -/
theorem exists_quotient {F : ℝ × ℝ → ℝ} (hF : IsCore False F) : ∃ G : ℝ × ℝ → ℝ, ContDiff ℝ 2 G ∧ (∀ p ∈ closedStrip, F p = up kk p * G p) ∧
    (∀ t ∈ Icc 0 Real.pi, G (0, t) = 0) ∧ (∀ s, 0 ≤ s → G (s, 0) = 0) ∧ ∃ s₀, 0 ≤ s₀ ∧ ∀ p ∈ closedStrip, s₀ ≤ p.1 → mixed G p = 0 := by
  obtain ⟨h1, ⟨s₀, h2⟩, ⟨r, hr, h3⟩, h4, h5, -⟩ := hF
  obtain ⟨h₀, hh₀, hle⟩ := exists_hh_ge s₀ hr
  obtain ⟨w, hw, hw1⟩ := exists_inv_sq hh₀
  have hFs : ContDiff ℝ 2 F := contDiff_infty.1 h1 2
  obtain ⟨v, hv, hv1⟩ : ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ 2 v ∧ ∀ p, v p = Real.exp (3 * p.1) * w (hh (Real.exp (-p.1), p.2)) := by
    have e1 : ContDiff ℝ 2 fun p : ℝ × ℝ => hh (Real.exp (-p.1), p.2) := by unfold hh; fun_prop
    have e2 : ContDiff ℝ 2 fun p : ℝ × ℝ => Real.exp (3 * p.1) := by fun_prop
    exact ⟨_, e2.mul (hw.comp e1), fun _ => rfl⟩
  have hG : ContDiff ℝ 2 fun p : ℝ × ℝ => F p * v p := hFs.mul hv
  refine ⟨_, hG, fun p hp => ?_, fun t ht => by simp only [h4 t ht, zero_mul], fun s hs => by simp only [h5 s hs, zero_mul], max s₀ 0,
    le_max_right _ _, mixed_zero hG (le_max_right _ _) fun p hp h => by simp only [h2 p hp ((le_max_left _ _).trans h), zero_mul]⟩
  by_cases a1 : s₀ ≤ p.1
  · simp only [h2 p hp a1, zero_mul, mul_zero]
  · by_cases a2 : dist p (0, 0) < r
    · simp only [h3 p hp (.inl a2), zero_mul, mul_zero]
    · have a3 := hw1 _ (hle p hp (not_le.1 a1).le (not_lt.1 a2))
      have a4 : Real.exp (-p.1) ^ 3 * Real.exp (3 * p.1) = 1 := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]; congr 1; push_cast; ring
      rw [hv1]
      simp only [up, kk, ka]
      calc F p = F p * (Real.exp (-p.1) ^ 3 * Real.exp (3 * p.1)) * (w (hh (Real.exp (-p.1), p.2)) * hh (Real.exp (-p.1), p.2) ^ 2) := by
            rw [a3, a4, mul_one, mul_one]
        _ = _ := by ring

theorem stripL_mixed (m n lam c : ℝ) (F : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : stripL m n lam c F p = 2 * mixed F p + potential m n lam c p * F p := rfl

/-- The mixed derivative in the variables `x`, `t`, as a continuous function on the plane. -/
theorem exists_xt {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G) {s₀ : ℝ} (h0 : 0 ≤ s₀) (h : ∀ p ∈ closedStrip, s₀ ≤ p.1 → mixed G p = 0) :
    ∃ g : ℝ × ℝ → ℝ, Continuous g ∧ ∀ p ∈ closedStrip, mixed G p = -(Real.exp (-p.1) * g (Real.exp (-p.1), p.2)) := by
  have hm : ∀ q : ℝ × ℝ, 0 < max q.1 (Real.exp (-s₀)) := fun q => (Real.exp_pos _).trans_le (le_max_right _ _)
  have hc : Continuous fun q : ℝ × ℝ => max q.1 (Real.exp (-s₀)) := by fun_prop
  refine ⟨fun q => -mixed G (-Real.log (max q.1 (Real.exp (-s₀))), q.2) / max q.1 (Real.exp (-s₀)), ?_, fun p hp => ?_⟩
  · exact (((mixed_continuous hG).comp ((hc.log fun q => (hm q).ne').neg.prodMk continuous_snd)).neg).div hc fun q => (hm q).ne'
  · have hx := Real.exp_pos (-p.1)
    rcases le_total p.1 s₀ with h1 | h1
    · simp only [max_eq_left (Real.exp_le_exp.2 (neg_le_neg h1)), Real.log_exp, neg_neg, Prod.mk.eta]
      field_simp
    · simp only [max_eq_right (Real.exp_le_exp.2 (neg_le_neg h1)), Real.log_exp, neg_neg]
      rw [h p hp h1, h (s₀, p.2) ⟨h0, hp.2⟩ le_rfl]
      simp

/-- A sum of sines is a trial function for each large degree. -/
theorem rs_trial {N : ℕ} (x : ℕ → ℝ) {f : ℕ →₀ Polynomial ℝ} (hf : ∀ n, (f n).eval 1 = 0) :
    ∃ D₀, ∀ D ≥ D₀, Coef N x D (fun n y => (f n).eval y) ∧ ∀ p, tr D (fun n y => (f n).eval y) p = up kk p * up (rs f) p := by
  refine ⟨max (f.support.sup id) (f.support.sup fun n => (f n).natDegree), fun D hD => ⟨fun n => ⟨fun i _ => ⟨f n, ?_, fun _ _ => rfl⟩, hf n⟩, fun p => ?_⟩⟩
  · by_cases hn : n ∈ f.support
    · exact (Finset.le_sup (f := fun n => (f n).natDegree) hn).trans ((le_max_right _ _).trans hD)
    · rw [Finsupp.notMem_support_iff.1 hn, Polynomial.natDegree_zero]; exact Nat.zero_le _
  · have h1 : f.support ⊆ Finset.range (D + 1) := fun n hn =>
      Finset.mem_range.2 (Nat.lt_succ_of_le ((Finset.le_sup (f := id) hn).trans ((le_max_left _ _).trans hD)))
    simp only [up, rs]
    rw [Finsupp.sum_of_support_subset _ h1 _ (by simp)]
    simp only [tr, kk, ka, hh, sn]
    ring

/-- **Density**: a graph vector of a core function is a limit of graph vectors of trial functions, with coefficients that do not depend on the
partition or on the degree. -/
theorem core_near (N : ℕ) (x : ℕ → ℝ) {lam : ℤ} {c : ℝ} {F : ℝ × ℝ → ℝ} (hF : IsCore False F) {q : H × H}
    (h1 : q.1 =ᵐ[volume.restrict strip] F) (h2 : q.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : ℕ → ℝ → ℝ, ∃ D₀, (∀ D ≥ D₀, Coef N x D P) ∧ ∀ D ≥ D₀, ∀ q' : H × H, q'.1 =ᵐ[volume.restrict strip] tr D P →
      q'.2 =ᵐ[volume.restrict strip] stripL 0 (1 / 2) lam c (tr D P) → ‖q' - q‖ ≤ δ := by
  obtain ⟨G, hG, hFG, g1, g2, s₀, h0, g3⟩ := exists_quotient hF
  obtain ⟨g, hg, hgG⟩ := exists_xt hG h0 g3
  obtain ⟨B, hB, happ⟩ := exists_mode_near hg
  obtain ⟨C, hC, hest⟩ := exists_err_bound lam c
  have hpi := Real.pi_pos
  set A := C ^ 2 * ((B + 1) * (1 + Real.pi)) with hA
  have hA0 : 0 ≤ A := by positivity
  set ε := min 1 (δ ^ 2 / (A + 1)) with hε
  have hε0 : 0 < ε := lt_min one_pos (by positivity)
  obtain ⟨m, hm, b, b1, b2, b3, b4, b5⟩ := happ ε hε0
  obtain ⟨f, hf, hfm⟩ := exists_rs hm
  obtain ⟨D₀, hD₀⟩ := rs_trial (N := N) x hf
  have sf := up_smooth (rs_smooth f)
  refine ⟨fun n y => (f n).eval y, D₀, fun D hD => (hD₀ D hD).1, fun D hD q' h3 h4 => ?_⟩
  obtain ⟨-, htr⟩ := hD₀ D hD
  -- the error, divided by the prefactor
  set E : ℝ × ℝ → ℝ := fun p => up (rs f) p + (-1) * G p with hE
  have hErr : Err E b ε := by
    refine ⟨sf.add (contDiff_const.mul hG), fun t ht => ?_, fun s hs => ?_, b1, b2, b4, fun p hp => ?_⟩
    · have : up (rs f) (0, t) = 0 := by
        simp only [up, rs, neg_zero, Real.exp_zero]
        exact Finset.sum_eq_zero fun n _ => by simp [hf]
      rw [hE]; simp only [this, g1 t ht]; ring
    · have : up (rs f) (s, 0) = 0 := by
        simp only [up, rs]
        exact Finset.sum_eq_zero fun n _ => by simp [sn]
      rw [hE]; simp only [this, g2 s hs]; ring
    · have e1 := b5 (Real.exp (-p.1), p.2) ⟨exp_mem hp.1, hp.2⟩
      rw [hE, mixed_add sf (contDiff_const.mul hG), mixed_smul hG, hfm, hgG p hp,
        show -(Real.exp (-p.1) * up m p) + -1 * -(Real.exp (-p.1) * g (Real.exp (-p.1), p.2)) =
          -(Real.exp (-p.1) * (m (Real.exp (-p.1), p.2) - g (Real.exp (-p.1), p.2))) by unfold up; ring, abs_neg, abs_mul,
        abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left e1 (Real.exp_pos _).le
  have hw : Continuous fun t => C * (b t + ε) := by fun_prop
  have hint : 1 / 2 * ∫ t in Ioo 0 Real.pi, (C * (b t + ε)) ^ 2 ≤ δ ^ 2 := by
    have i1 : ∫ t in (0 : ℝ)..Real.pi, (C * (b t + ε)) ^ 2 ≤ ∫ t in (0 : ℝ)..Real.pi, C ^ 2 * (B + 1) * (b t + ε) := by
      refine intervalIntegral.integral_mono_on hpi.le (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ => ?_
      have e1 : b t + ε ≤ B + 1 := add_le_add (b3 t) (min_le_left _ _)
      have e2 : 0 ≤ b t + ε := add_nonneg (b2 t) hε0.le
      calc (C * (b t + ε)) ^ 2 = C ^ 2 * ((b t + ε) * (b t + ε)) := by ring
        _ ≤ C ^ 2 * ((B + 1) * (b t + ε)) := by gcongr
        _ = _ := by ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (b1.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const, sub_zero, smul_eq_mul] at i1
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi.le]
    have i2 : C ^ 2 * (B + 1) * ((∫ t in (0 : ℝ)..Real.pi, b t) + Real.pi * ε) ≤ C ^ 2 * (B + 1) * (ε + Real.pi * ε) := by gcongr
    have i3 : A * ε ≤ δ ^ 2 := by
      have : (A + 1) * ε ≤ δ ^ 2 := (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
      linarith
    have i4 : C ^ 2 * (B + 1) * (ε + Real.pi * ε) = A * ε := by rw [hA]; ring
    have i5 : 0 ≤ A * ε := mul_nonneg hA0 hε0.le
    linarith
  have hfin : ∀ u : H, (∀ᵐ p ∂volume.restrict strip, |u p| ≤ Real.exp (-p.1) * (C * (b p.2 + ε))) → ‖u‖ ≤ δ := fun u hu =>
    abs_le_of_sq_le_sq' ((norm_sq_le hw hu).trans hint) hδ.le |>.2
  refine max_le (hfin _ ?_) (hfin _ ?_)
  · filter_upwards [Lp.coeFn_sub q'.1 q.1, h1, h3, ae_restrict_mem measurableSet_strip] with p e1 e2 e3 hp
    refine (le_of_eq ?_).trans (hest E b ε hErr p hp).1
    congr 1
    refine e1.trans ?_
    rw [Pi.sub_apply, e2, e3, htr, hFG p (strip_subset_closedStrip hp), hE]
    ring
  · filter_upwards [Lp.coeFn_sub q'.2 q.2, h2, h4, ae_restrict_mem measurableSet_strip] with p e1 e2 e3 hp
    refine (le_of_eq ?_).trans (hest E b ε hErr p hp).2
    congr 1
    refine e1.trans ?_
    have n1 : F =ᶠ[𝓝 p] fun p => up kk p * G p := by
      filter_upwards [Op.isOpen_strip.mem_nhds hp] with r hr
      exact hFG r (strip_subset_closedStrip hr)
    have n2 : tr D (fun n y => (f n).eval y) = fun p => up kk p * up (rs f) p := funext htr
    have n3 : (fun p => up kk p * E p) = fun p => up kk p * up (rs f) p + -1 * (up kk p * G p) := by ext p; rw [hE]; ring
    have sk := up_smooth kk_smooth
    rw [Pi.sub_apply, e2, e3, n2, n3]
    simp only [stripL_mixed]
    rw [mixed_add (sk.mul sf) (contDiff_const.mul (sk.mul hG)), mixed_smul (sk.mul hG), mixed_congr n1, n1.eq_of_nhds]
    ring

end HalfStrip.Trial
