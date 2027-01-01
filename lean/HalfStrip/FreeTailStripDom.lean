/-
Tails as pairs of the domain of the strip operator, and back. For Section 3 of `HalfStrip/FREETAIL.md`.
-/
import HalfStrip.FreeTailStripNorm

namespace HalfStrip.FreeTail.Strip

open MeasureTheory Set Filter Topology Corner HalfStrip.Tail
open scoped ENNReal

variable {m n lam c a : ℝ} {closed : Prop} {f k : ℝ × ℝ → ℝ}

/-- The output of the strip operator that belongs to the tail `(f, k)`. -/
noncomputable def pull (m n c : ℝ) (f k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 / 2 * (jac c p * k (Phi c p)) + wpot m n p * f (Phi c p)

theorem pull_sub_potential (p : ℝ × ℝ) : pull m n c f k p - potential m n lam c p * f (Phi c p) =
    1 / 2 * (jac c p * (k (Phi c p) + (Phi c p).1 * (Phi c p).2 * f (Phi c p) - lam * f (Phi c p))) := by
  rw [potential_eq, potential_half, pull]; simp only [jac, Phi]; ring

theorem memLp_two_iff {g : ℝ × ℝ → ℝ} (hg : AEStronglyMeasurable g mu) : MemLp g 2 mu ↔ ∫⁻ p, ENNReal.ofReal (g p ^ 2) ∂mu < ⊤ := by
  rw [← eLpNorm_two_sq hg]
  exact ⟨fun h => ENNReal.pow_lt_top h.eLpNorm_lt_top, fun h => memLp_iff.2 <| lt_top_iff_ne_top.2 fun h' => by simp [h'] at h⟩

theorem memLp_f (hc : 0 < c) (ha : 0 < a) (hm : Measurable f) (h0 : ∀ p : ℝ × ℝ, p.1 ≤ c * Real.cosh a → f p = 0)
    (h : ∫⁻ p in band c, ENNReal.ofReal (f p ^ 2 / (bra p.1 * wall c p.2)) < ⊤) : MemLp (fun p => f (Phi c p)) 2 mu :=
  (memLp_two_iff (hm.comp (measurable_Phi c)).aestronglyMeasurable).2
    ((le_norm_f hc ha h0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h))

theorem memLp_k (hc : 0 < c) (ha : 0 < a) (hm : Measurable k) (h0 : ∀ p : ℝ × ℝ, p.1 ≤ c * Real.cosh a → k p = 0)
    (h : ∫⁻ p in band c, ENNReal.ofReal (k p ^ 2 * (bra p.1 * wall c p.2)) < ⊤) : MemLp (fun p => jac c p * k (Phi c p)) 2 mu :=
  (memLp_two_iff ((measurable_jac c).mul (hm.comp (measurable_Phi c))).aestronglyMeasurable).2 ((le_norm_k hc ha h0).trans_lt h)

/-- The multiplication by the bounded part of the potential, for `s ≥ a`. -/
theorem exists_wmul (m n : ℝ) (ha : 0 < a) : ∃ W : H →L[ℝ] H, ∀ u : H, ∀ᵐ p ∂mu, W u p = if a ≤ p.1 then wpot m n p * u p else 0 := by
  obtain ⟨C, hC, hWb⟩ := wpot_bound m n ha
  have hms : MeasurableSet (Ici a ×ˢ univ : Set (ℝ × ℝ)) := measurableSet_Ici.prod .univ
  obtain ⟨W, hW, -⟩ := exists_mul (a := (Ici a ×ˢ univ).indicator (wpot m n)) hC ((measurable_wpot m n).indicator hms).aestronglyMeasurable
    (.of_forall fun p => by
      by_cases h : p ∈ (Ici a ×ˢ univ : Set (ℝ × ℝ))
      · rw [indicator_of_mem h]; exact hWb p h.1
      · rw [indicator_of_notMem h, abs_zero]; exact hC)
  refine ⟨W, fun u => (hW u).mono fun p h => ?_⟩
  rw [h]
  simp only
  split_ifs with h1
  · rw [indicator_of_mem (show p ∈ (Ici a ×ˢ univ : Set (ℝ × ℝ)) from ⟨h1, trivial⟩)]
  · rw [indicator_of_notMem (fun h' : p ∈ (Ici a ×ˢ univ : Set (ℝ × ℝ)) => h1 h'.1), zero_mul]

/-- The pair of `H × H` that belongs to a tail. -/
theorem exists_pair (m n : ℝ) (hc : 0 < c) (ha : 0 < a) (h : IsTail c lam (c * Real.cosh a) f k) : ∃ q : H × H,
    (∀ᵐ p ∂mu, q.1 p = f (Phi c p)) ∧ ∀ᵐ p ∂mu, q.2 p = pull m n c f k p := by
  have h1 := memLp_f hc ha h.meas (fun p hp => (h.left p hp).1) h.normf
  have h2 := memLp_k hc ha h.meas' (fun p hp => (h.left p hp).2) h.normk
  obtain ⟨W, hW⟩ := exists_wmul m n ha
  refine ⟨(h1.toLp _, (1 / 2 : ℝ) • h2.toLp _ + W (h1.toLp _)), h1.coeFn_toLp, ?_⟩
  filter_upwards [Lp.coeFn_add ((1 / 2 : ℝ) • h2.toLp _) (W (h1.toLp _)), Lp.coeFn_smul (1 / 2 : ℝ) (h2.toLp _), hW (h1.toLp _),
    h1.coeFn_toLp, h2.coeFn_toLp, ae_mem_strip] with p e1 e2 e3 e4 e5 e6
  rw [e1, Pi.add_apply, e2, Pi.smul_apply, e3, e4, e5, pull, smul_eq_mul]
  split_ifs with h3
  · rfl
  · rw [(h.left _ ((Phi_le_iff hc ha e6.1.le).2 (not_le.1 h3).le)).1, mul_zero]

theorem tail_continuous (hc : 0 < c) {U₀ : ℝ} (h : IsTail c lam U₀ f k) : Continuous fun p => f (Phi c p) :=
  h.cont.comp_continuous (continuous_Phi c) fun _ => ⟨trivial, Phi_mem_band hc⟩

theorem Phi_fst_ge (hc : 0 < c) (p : ℝ × ℝ) : c ≤ (Phi c p).1 := by
  have := Real.one_le_cosh p.1; simp only [Phi]; nlinarith

/-- The integrand of a tail over a box of the strip. -/
theorem tail_box (hc : 0 < c) (ha : 0 < a) (h : IsTail c lam (c * Real.cosh a) f k) (s : ℝ) {t : ℝ} (ht : t ≤ Real.pi) :
    IntegrableOn (fun p => jac c p * (k (Phi c p) + (Phi c p).1 * (Phi c p).2 * f (Phi c p) - lam * f (Phi c p))) (box s t) := by
  have h2 := memLp_k hc ha h.meas' (fun p hp => (h.left p hp).2) h.normk
  have hle : volume.restrict (box s t) ≤ mu := (Measure.restrict_mono (box_mono le_rfl ht) le_rfl).trans (restrict_box_le s)
  have h3 : IntegrableOn (fun p => jac c p * k (Phi c p)) (box s t) := (h2.mono_measure hle).integrable (by norm_num)
  have h4 : Continuous fun p => jac c p * ((Phi c p).1 * (Phi c p).2 * f (Phi c p) - lam * f (Phi c p)) := by
    have e1 := tail_continuous hc h
    have e2 := continuous_Phi c
    have e3 := continuous_jac c
    exact e3.mul (((e2.fst.mul e2.snd).mul e1).sub (continuous_const.mul e1))
  have h5 : IntegrableOn (fun p => jac c p * ((Phi c p).1 * (Phi c p).2 * f (Phi c p) - lam * f (Phi c p))) (box s t) :=
    (h4.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  exact (h3.add h5).congr (.of_forall fun p => by simp only [Pi.add_apply]; ring)

/-- The integrand of a tail over a box of the plane. -/
theorem tail_integrableOn (hc : 0 < c) (ha : 0 < a) (h : IsTail c lam (c * Real.cosh a) f k) {U v : ℝ} (hU : c * Real.cosh a ≤ U)
    (hv : v ∈ Icc (-c) c) : IntegrableOn (fun p => k p + p.1 * p.2 * f p - lam * f p) (Ioc (c * Real.cosh a) U ×ˢ Ioo (-c) v) := by
  have h1 := Phi_Psi hc (q := (U, v)) ((lt_cosh hc ha).le.trans hU) hv
  have h2 := Psi_mem c (U, v)
  have h3 := integrableOn_low hc ha h2.1 h2.2 (fun p => k p + p.1 * p.2 * f p - lam * f p) (fun p _ => rfl) (tail_box hc ha h _ h2.2.2)
  have e1 : c * Real.cosh (Psi c (U, v)).1 = U := congrArg Prod.fst h1
  have e2 : -(c * Real.cos (Psi c (U, v)).2) = v := congrArg Prod.snd h1
  rwa [e1, e2] at h3

/-- The pair of a tail is in the domain. -/
theorem inDomain_of_tail (hc : 0 < c) (ha : 0 < a) (h : IsTail c lam (c * Real.cosh a) f k) (hcl : closed → ∀ U, f (U, c) = 0) {q : H × H}
    (h1 : ∀ᵐ p ∂mu, q.1 p = f (Phi c p)) (h2 : ∀ᵐ p ∂mu, q.2 p = pull m n c f k p) : InDomain m n lam c closed q := by
  have hF := tail_continuous hc h
  have h0 : ∀ p : ℝ × ℝ, 0 ≤ p.1 → p.1 ≤ a → f (Phi c p) = 0 := fun p h3 h4 => (h.left _ ((Phi_le_iff hc ha h3).2 h4)).1
  refine ⟨fun p => f (Phi c p), hF.continuousOn, h1, fun t _ => h0 _ le_rfl ha.le, fun s _ => ?_, fun h3 s _ => ?_, ?_, fun s t hs ht => ?_⟩
  · simp only [Phi, Real.cos_zero, mul_one]
    rcases le_or_gt (c * Real.cosh a) (c * Real.cosh s) with h3 | h3
    · rw [h.prim _ _ h3 ⟨le_rfl, by linarith⟩]; simp
    · exact (h.left _ h3.le).1
  · simp only [Phi, Real.cos_pi, mul_neg, mul_one, neg_neg]; exact hcl h3 _
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc 0 1 ×ˢ Icc 0 Real.pi : Set (ℝ × ℝ))).exists_bound_of_continuousOn hF.continuousOn
    have key : ∀ p ∈ closedStrip, ∀ x : ℝ, dist p (0, x) ≤ 1 → |f (Phi c p)| ≤ |M| / a * dist p (0, x) ^ (1 : ℝ) := fun p hp x hx => by
      have e1 : p.1 ≤ dist p (0, x) := by
        rw [Prod.dist_eq, Real.dist_eq, sub_zero]; exact (le_abs_self _).trans (le_max_left _ _)
      rw [Real.rpow_one]
      rcases le_or_gt p.1 a with h3 | h3
      · rw [h0 p hp.1 h3, abs_zero]; positivity
      · calc _ ≤ |M| := (hM p ⟨⟨hp.1, e1.trans hx⟩, hp.2⟩).trans (le_abs_self _)
          _ = |M| / a * a := by field_simp
          _ ≤ _ := by gcongr; exact h3.le.trans e1
    exact ⟨1, one_pos, |M| / a, fun p hp => ⟨key p hp 0, key p hp Real.pi⟩⟩
  · set K : ℝ × ℝ → ℝ := fun p => k p + p.1 * p.2 * f p - lam * f p with hK
    have hi := tail_box hc ha h s ht.2
    have hle : volume.restrict (box s t) ≤ mu := (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s)
    have e1 : ∀ᵐ p ∂volume.restrict (box s t), 1 / 2 * (jac c p * K (Phi c p)) = q.2 p - potential m n lam c p * f (Phi c p) :=
      ae_mono hle (h2.mono fun p h3 => by rw [h3, pull_sub_potential])
    refine ⟨Integrable.congr (hi.const_mul (1 / 2)) e1, ?_⟩
    change f (Phi c (s, t)) = 1 / 2 * ∫ p in box s t, _
    rw [← integral_congr_ae e1, integral_const_mul]
    rcases le_or_gt s a with h3 | h3
    · rw [h0 (s, t) hs h3, setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_]
      · ring
      · have := h.left _ ((Phi_le_iff hc ha hp.1.1.le).2 (hp.1.2.trans h3))
        simp only [hK]; rw [this.1, this.2]; ring
    · have e2 : c * Real.cosh a ≤ (Phi c (s, t)).1 := (not_le.1 fun h4 => absurd ((Phi_le_iff hc ha hs).1 h4) (not_le.2 h3)).le
      rw [show Phi c (s, t) = ((Phi c (s, t)).1, (Phi c (s, t)).2) from rfl, h.prim _ _ e2 (Phi_mem_band hc)]
      have e3 := integral_low hc ha hs ht K (g := fun p => if a < p.1 then jac c p * K (Phi c p) else 0)
        (fun p hp => by simp [not_lt.2 hp]) (fun p hp => by simp only [hp.1.1, ite_true])
      simp only [Phi] at e3 ⊢
      rw [e3]
      have e4 : ∫ p in box s t, (if a < p.1 then jac c p * K (Phi c p) else 0) = ∫ p in box s t, jac c p * K (Phi c p) := by
        refine setIntegral_congr_fun (measurableSet_box _ _) fun p hp => ?_
        split_ifs with h4
        · rfl
        · have := h.left _ ((Phi_le_iff hc ha hp.1.1.le).2 (not_lt.1 h4))
          simp only [hK]; rw [this.1, this.2]; ring
      simp only [Phi] at e4
      rw [e4]; ring

/-- A pair of the domain with support in `s ≥ s₁` is a tail. -/
theorem tail_of_domain (hc : 0 < c) {q : H × H} (hq : InDomain m n lam c closed q) {s₁ : ℝ} (hs : 0 < s₁)
    (hl : ∀ᵐ p ∂mu, p.1 < s₁ → q.1 p = 0) : ∃ f k : ℝ × ℝ → ℝ, IsTail c lam (c * Real.cosh (s₁ / 2)) f k ∧
      (∀ᵐ p ∂mu, q.1 p = f (Phi c p)) ∧ ∀ᵐ p ∂mu, q.2 p = pull m n c f k p := by
  have ha := half_pos hs
  set a := s₁ / 2 with had
  have hq2 : ∀ᵐ p ∂mu, p.1 < a → q.2 p = 0 := by
    obtain ⟨h, e1, e2, -⟩ := exists_mixed hq hs hl le_rfl
    filter_upwards [e1, e2, hl] with p f1 f2 f3 f5
    rw [← f1 (by linarith), f2 (fun h' => absurd h'.1 (not_lt.2 f5.le)), f3 (by linarith)]; ring
  obtain ⟨F, hFc, hF, -, hF0, -, -, hFe⟩ := hq
  have hF1 : ∀ p ∈ closedStrip, p.1 ≤ a → F p = 0 := fun p hp h1 =>
    eq_zero_of_ae hFc (isOpen_lt continuous_fst continuous_const) (by filter_upwards [hF, hl] with p h2 h3 h4; rw [← h2]; exact h3 h4) p hp
      (show p.1 < s₁ by linarith)
  set f : ℝ × ℝ → ℝ := fun x => F (Psi c x) with hfd
  have hfc : Continuous f := hFc.comp_continuous (continuous_Psi c) (Psi_mem c)
  set g : ℝ × ℝ → ℝ := fun p => 2 * (q.2 p - wpot m n p * f (Phi c p)) / jac c p with hg
  have hgm : Measurable g := by
    have e1 := (Lp.stronglyMeasurable q.2).measurable
    exact ((e1.sub ((measurable_wpot m n).mul (hfc.measurable.comp (measurable_Phi c)))).const_mul 2).div (measurable_jac c)
  classical
  set k : ℝ × ℝ → ℝ := fun x => if c * Real.cosh a < x.1 then g (Psi c x) else 0 with hkd
  have hkm : Measurable k := Measurable.ite (measurableSet_lt measurable_const measurable_fst) (hgm.comp (measurable_Psi c)) measurable_const
  have f1 : ∀ p ∈ closedStrip, f (Phi c p) = F p := fun p hp => by simp only [hfd]; rw [Psi_Phi hc hp]
  have hf0 : ∀ x : ℝ × ℝ, x.1 ≤ c * Real.cosh a → f x = 0 := fun x hx => by
    refine hF1 _ (Psi_mem c x) ?_
    simp only [Psi]
    rw [← Real.arcosh_cosh ha.le, Real.arcosh_le_arcosh (by positivity) (Real.cosh_pos _)]
    exact max_le ((div_le_iff₀ hc).2 (by linarith)) (Real.one_le_cosh _)
  have hk0 : ∀ x : ℝ × ℝ, x.1 ≤ c * Real.cosh a → k x = 0 := fun x hx => by simp [hkd, not_lt.2 hx]
  have e1 : ∀ᵐ p ∂mu, q.1 p = f (Phi c p) := by
    filter_upwards [hF, ae_mem_strip] with p h1 h2; rw [h1, f1 p (strip_subset_closedStrip h2)]
  have e2 : ∀ᵐ p ∂mu, q.2 p = pull m n c f k p := by
    filter_upwards [hq2, ae_mem_strip, ae_restrict_of_ae (s := strip) (ae_fst_ne a)] with p h1 h2 h3
    rcases lt_or_gt_of_ne h3 with h4 | h4
    · have h5 := (Phi_le_iff hc ha h2.1.le).2 h4.le
      rw [h1 h4, pull, hf0 _ h5, hk0 _ h5]; ring
    · have h5 : c * Real.cosh a < (Phi c p).1 := not_le.1 fun h => absurd ((Phi_le_iff hc ha h2.1.le).1 h) (not_le.2 h4)
      have h6 := jac_pos hc h2
      have h7 : k (Phi c p) = g p := by simp only [hkd, h5, ite_true]; rw [Psi_Phi hc (strip_subset_closedStrip h2)]
      rw [pull, h7]; simp only [hg]; field_simp; ring
  refine ⟨f, k, ⟨hfc.continuousOn, hfc.measurable, hkm, fun p hp => ⟨hf0 p hp, hk0 p hp⟩, fun U v hU hv => ?_, ?_, ?_⟩, e1, e2⟩
  · have h1 := Phi_Psi hc (q := (U, v)) ((lt_cosh hc ha).le.trans hU) hv
    have h2 := Psi_mem c (U, v)
    set P := Psi c (U, v) with hP
    have e3 : c * Real.cosh P.1 = U := congrArg Prod.fst h1
    have e4 : -(c * Real.cos P.2) = v := congrArg Prod.snd h1
    set K : ℝ × ℝ → ℝ := fun p => k p + p.1 * p.2 * f p - lam * f p with hK
    have h3 := integral_low hc ha h2.1 h2.2 K (g := fun p => if a < p.1 then jac c p * K (Phi c p) else 0)
      (fun p hp => by simp [not_lt.2 hp]) (fun p hp => by simp only [hp.1.1, ite_true])
    rw [e3, e4] at h3
    have h4 : f (U, v) = F P := rfl
    rw [h3, h4, show P = (P.1, P.2) from rfl, (hFe P.1 P.2 h2.1 h2.2).2, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    have hle : volume.restrict (box P.1 P.2) ≤ mu := (Measure.restrict_mono (box_mono le_rfl h2.2.2) le_rfl).trans (restrict_box_le _)
    filter_upwards [ae_mono hle e2, ae_mono hle ae_mem_strip] with p h5 h6
    rw [← f1 p (strip_subset_closedStrip h6), h5, pull_sub_potential]
    split_ifs with h7
    · simp only [hK]; ring
    · have h8 := (Phi_le_iff hc ha h6.1.le).2 (not_lt.1 h7)
      rw [hf0 _ h8, hk0 _ h8]; ring
  · refine (norm_f_le hc ha hf0).trans_lt ?_
    exact (memLp_two_iff (hfc.measurable.comp (measurable_Phi c)).aestronglyMeasurable).1 ((memLp_congr_ae e1).1 (Lp.memLp q.1))
  · refine (norm_k_le hc ha hk0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    obtain ⟨W, hW⟩ := exists_wmul m n ha
    have h1 : MemLp (fun p => 2 * (q.2 - W q.1 : H) p) 2 mu := (Lp.memLp _).const_mul 2
    refine (memLp_two_iff ((measurable_jac c).mul (hkm.comp (measurable_Phi c))).aestronglyMeasurable).1 ((memLp_congr_ae ?_).1 h1)
    filter_upwards [Lp.coeFn_sub q.2 (W q.1), hW q.1, e1, e2, ae_mem_strip] with p h2 h3 h4 h5 h6
    rw [h2, Pi.sub_apply, h3, h4, h5, pull]
    split_ifs with h7
    · simp only [Pi.mul_apply, Function.comp_apply]; ring
    · rw [hf0 _ ((Phi_le_iff hc ha h6.1.le).2 (not_le.1 h7).le)]; simp only [Pi.mul_apply, Function.comp_apply]; ring

end HalfStrip.FreeTail.Strip
