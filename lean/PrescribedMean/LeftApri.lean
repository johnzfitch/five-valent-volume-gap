/-
The left end, part 11: the bounds `Est` for all pairs `(F, G)` with the growth condition, by approximation of a cutoff with test functions.
-/
import PrescribedMean.LeftCore

namespace PrescribedMean.LeftApri

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore
open scoped ENNReal

theorem Est.mono {dn : ℕ} {S E E' : ℝ} {F : ℝ × ℝ → ℝ} (h : Est dn S E F) (hE : E ≤ E') : Est dn S E' F := by
  refine ⟨h.nn.trans hE, h.z, fun s hs t ht t' ht' => (h.hol s hs t ht t' ht').trans ?_, fun p hp => (h.c0 p hp).trans ?_, fun he p hp => (h.c1 he p hp).trans ?_⟩
  · have := hs.1; gcongr
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _)
  · exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hE) (Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _)

theorem box_closed {p : ℝ × ℝ} (hp : p ∈ box 1 1) : p ∈ closedStrip ∧ (p.1, Real.pi - p.2) ∈ closedStrip := by
  have := Real.pi_gt_three
  exact ⟨⟨hp.1.1.le, hp.2.1.le, by linarith [hp.2.2]⟩, hp.1.1.le, by linarith [hp.2.2], by linarith [hp.2.1]⟩

/-- The bounds pass to pointwise limits. -/
theorem Est.lim {dn : ℕ} {S E : ℝ} {e : ℕ → ℝ} {F : ℕ → ℝ × ℝ → ℝ} {P : ℝ × ℝ → ℝ} (hS : 1 ≤ S) (h : ∀ k, Est dn S (e k) (F k)) (he : Tendsto e atTop (𝓝 E))
    (hP : ∀ p ∈ closedStrip, p.1 ≤ S → Tendsto (fun k => F k p) atTop (𝓝 (P p))) : Est dn S E P := by
  have hpi := Real.pi_pos
  refine ⟨ge_of_tendsto' he fun k => (h k).nn, fun s hs => ?_, fun s hs t ht t' ht' => ?_, fun p hp => ?_, fun hd p hp => ?_⟩
  · refine tendsto_nhds_unique (hP (s, 0) ⟨hs.1, le_rfl, hpi.le⟩ hs.2) ?_
    simp_rw [fun k => (h k).z s hs]; exact tendsto_const_nhds
  · exact le_of_tendsto_of_tendsto' (((hP (s, t) ⟨hs.1, ht⟩ hs.2).sub (hP (s, t') ⟨hs.1, ht'⟩ hs.2)).pow 2) ((he.const_mul _).mul_const _)
      fun k => (h k).hol s hs t ht t' ht'
  · exact le_of_tendsto_of_tendsto' (hP p (box_closed hp).1 (hp.1.2.trans hS)).abs (he.sqrt.mul_const _) fun k => (h k).c0 p hp
  · exact le_of_tendsto_of_tendsto' (hP _ (box_closed hp).2 (hp.1.2.trans hS)).abs (he.sqrt.mul_const _) fun k => (h k).c1 hd p hp

/-- The double primitive is a bounded functional. -/
theorem dprim_inner {p : ℝ × ℝ} (hp : p.2 ≤ Real.pi) : ∃ z : H, ∀ x : H, dprim x p = inner ℝ x z := by
  have hf : (volume.restrict strip) (box p.1 p.2) ≠ ⊤ := ((Measure.restrict_apply_le _ _).trans_lt (volume_box_lt_top _ _)).ne
  refine ⟨indicatorConstLp 2 (measurableSet_box p.1 p.2) hf 1, fun x => ?_⟩
  rw [real_inner_comm, L2.inner_indicatorConstLp_one, dprim]
  have hle := (Measure.restrict_mono (μ := volume) (box_mono (le_refl p.1) hp) le_rfl).trans (restrict_box_le p.1)
  have e : (volume.restrict strip).restrict (box p.1 p.2) = volume.restrict (box p.1 p.2) := by
    refine le_antisymm (Measure.restrict_mono_measure Measure.restrict_le_self _) ?_
    have := Measure.restrict_mono_measure hle (box p.1 p.2)
    rwa [Measure.restrict_restrict (measurableSet_box _ _), inter_self] at this
  rw [e]

/-- The squared norm on a part of the strip. -/
theorem sq_cont {A : Set (ℝ × ℝ)} (hA : MeasurableSet A) (hs : A ⊆ strip) : Continuous fun x : H => ∫ p in A, x p ^ 2 := by
  have e : ∀ x : H, ∫ p in A, x p ^ 2 = ‖LpToLpRestrictCLM (ℝ × ℝ) ℝ ℝ (volume.restrict strip) 2 A x‖ ^ 2 := fun x => by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h1 : (volume.restrict strip).restrict A = volume.restrict A := by rw [Measure.restrict_restrict hA, inter_eq_left.2 hs]
    have h2 := LpToLpRestrictCLM_coeFn (p := 2) ℝ A x
    calc ∫ p in A, x p ^ 2 = ∫ p, x p ^ 2 ∂((volume.restrict strip).restrict A) := by rw [h1]
      _ = _ := integral_congr_ae (h2.mono fun p hp => by simp only [hp]; simp [pow_two])
  simp_rw [e]
  exact ((ContinuousLinearMap.continuous _).norm).pow 2

/-- The cutoff of a pair is in the graph. -/
theorem cut_mem {m dn : ℕ} {F G : ℝ × ℝ → ℝ} (h : Dom m (dn / 2) (Even dn) F G) (hg : Gr (mix m (dn / 2) F G)) {R : ℝ} (hR : 1 ≤ R) :
    ∃ q : H × H, q ∈ leftGraph m dn ∧ q.1 =ᵐ[volume.restrict strip] (fun p => ch R p.1 * F p) ∧
      q.2 =ᵐ[volume.restrict strip] fun p => ch R p.1 * G p + 2 * (deriv (ch R) p.1 * sprim (mix m (dn / 2) F G) p) := by
  obtain ⟨B₁, -, hk⟩ := hg
  have hR0 : 0 < R := by linarith
  have hd := h.cut (ch_smooth R (k := 1)) (ch_abs _) (comm_memLp hR (hk _ hR).1)
  have hF : MemLp (fun p => ch R p.1 * F p) 2 (volume.restrict strip) := by
    obtain ⟨M, hM, hb⟩ := exists_bound h.cont (2 * R)
    refine memLp_strip (S := 2 * R) (MemLp.of_bound (C := M) ?_ ?_) fun p hp => by rw [ch_zero hR0 hp.le, zero_mul]
    · exact ((ch_smooth _ (k := 0)).continuous.comp continuous_fst).aestronglyMeasurable.mul (ContinuousOn.aesm_box h.cont _)
    · filter_upwards [ae_restrict_mem (measurableSet_box _ _)] with p hp
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (ch_abs _ _)).trans (hb p hp)
  refine ⟨(hF.toLp _, hd.img.toLp _), mem_graph (hd.inDomain hF.coeFn_toLp hd.img.coeFn_toLp) (s₀ := 2 * R) ?_, hF.coeFn_toLp, hd.img.coeFn_toLp⟩
  filter_upwards [hF.coeFn_toLp] with p hp h2
  rw [hp, ch_zero hR0 h2, zero_mul]

theorem en_congr {S : ℝ} {F F' G G' : ℝ × ℝ → ℝ} (h1 : ∀ᵐ p ∂volume.restrict strip, p.1 < 2 → F p = F' p)
    (h2 : ∀ᵐ p ∂volume.restrict strip, p.1 < S → G p = G' p) : en S F G = en S F' G' := by
  have a1 : (Ioo 0 S ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := prod_mono Ioo_subset_Ioi_self le_rfl
  have a2 : (Ioo 1 2 ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) ⊆ strip := prod_mono (fun x hx => zero_lt_one.trans hx.1) le_rfl
  rw [en, en]
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono a1 le_rfl) h2, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hp2
    simp only [hp hp2.1.2]
  · refine integral_congr_ae ?_
    filter_upwards [ae_mono (Measure.restrict_mono a2 le_rfl) h1, ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp hp2
    simp only [hp hp2.1.2]

theorem core_dprim {closed : Prop} {F : ℝ × ℝ → ℝ} (hF : IsCore closed F) (m n : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    2 * F p = dprim (stripL m n 0 0 F) p - dprim (fun p => V m n p * F p) p := by
  have h1 := FreeEnd.LeftEnd.integrableOn_strip (S := p.1) (FreeEnd.LeftEnd.stripL_cont hF m n 0 0) (Q := box p.1 p.2)
    (prod_mono Ioc_subset_Icc_self fun x hx => ⟨hx.1.le, hx.2.trans hp.2.2⟩)
  have h2 := FreeEnd.LeftEnd.integrableOn_strip (S := p.1) (FreeEnd.LeftEnd.potF_cont hF m n 0 0) (Q := box p.1 p.2)
    (prod_mono Ioc_subset_Icc_self fun x hx => ⟨hx.1.le, hx.2.trans hp.2.2⟩)
  rw [← FreeEnd.LeftEnd.dprim_mx hF.1 hF.2.2.2.1 hF.2.2.2.2.1 hp.1 hp.2, ← dprim_const_mul, dprim, dprim, dprim, ← integral_sub h1 h2]
  refine setIntegral_congr_fun (measurableSet_box _ _) fun q hq => ?_
  rw [FreeEnd.LeftEnd.stripL_eq]; ring

/-- **The bounds for all pairs.** -/
theorem apri (m dn : ℕ) (hd : Even dn ∨ dn = 1) : ∃ C, 0 ≤ C ∧ ∀ F G, Dom m (dn / 2) (Even dn) F G → Gr (mix m (dn / 2) F G) → ∀ S, 2 ≤ S →
    Est dn S (C * en S F G) F := by
  obtain ⟨C, hC, hest⟩ := core_est m dn
  refine ⟨C, hC, fun F G h hg S hS => ?_⟩
  have hS1 : 1 ≤ S := by linarith
  have hS0 : 0 < S := by linarith
  obtain ⟨q, hq, q1, q2⟩ := cut_mem h hg hS1
  obtain ⟨f, x, f1, f2, f3, hx⟩ := exists_seq hq
  have hx1 : Tendsto (fun k => (x k).1) atTop (𝓝 q.1) := (continuous_fst.tendsto _).comp hx
  have hx2 : Tendsto (fun k => (x k).2) atTop (𝓝 q.2) := (continuous_snd.tendsto _).comp hx
  have q1' : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ S → q.1 p = F p := by
    filter_upwards [q1] with p hp h1
    rw [hp, ch_one hS0 h1, one_mul]
  have q2' : ∀ᵐ p ∂volume.restrict strip, p.1 < S → q.2 p = G p := by
    filter_upwards [q2] with p hp h1
    rw [hp, ch_one hS0 h1.le, one_mul, ch_deriv_zero hS0 (Or.inl h1)]; ring
  have he : Tendsto (fun k => C * en S (f k) (stripL m (dn / 2) 0 0 (f k))) atTop (𝓝 (C * en S F G)) := by
    refine Tendsto.const_mul C ?_
    have e1 : ∀ k, en S (f k) (stripL m (dn / 2) 0 0 (f k)) = en S (x k).1 (x k).2 := fun k =>
      en_congr ((f2 k).mono fun p hp _ => hp.symm) ((f3 k).mono fun p hp _ => hp.symm)
    have e2 : en S F G = en S q.1 q.2 := en_congr (q1'.mono fun p hp h => (hp (by linarith)).symm) (q2'.mono fun p hp h => (hp h).symm)
    simp_rw [e1]; rw [e2]
    exact (((sq_cont (measurableSet_Ioo.prod measurableSet_Ioo) (prod_mono Ioo_subset_Ioi_self le_rfl)).tendsto _).comp hx2).add
      (((sq_cont (measurableSet_Ioo.prod measurableSet_Ioo) (prod_mono (fun x hx => zero_lt_one.trans hx.1) le_rfl)).tendsto _).comp hx1)
  obtain ⟨M, hM⟩ := he.bddAbove_range
  have hfe : ∀ k, Est dn S (C * en S (f k) (stripL m (dn / 2) 0 0 (f k))) (f k) := fun k => hest (f k) (f1 k) S hS
  have hfM : ∀ k, Est dn S M (f k) := fun k => Est.mono (hfe k) (hM ⟨k, rfl⟩)
  obtain ⟨ψ, hψ, hae⟩ := (tendstoInMeasure_of_tendsto_Lp hx1).exists_seq_tendsto_ae
  have hae' : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ S → Tendsto (fun k => f (ψ k) p) atTop (𝓝 (F p)) := by
    filter_upwards [hae, q1', ae_all_iff.2 f2] with p a1 a2 a3 a4
    rw [← a2 a4]; simp_rw [← a3]; exact a1
  refine Est.lim hS1 (fun k => hfe (ψ k)) (he.comp hψ.tendsto_atTop) fun p hp hpS => ?_
  have hsm := fun k => cont_aesm (f1 (ψ k)).1.continuous.continuousOn
  have l1 := pot_lim (m := m) hd hS1 (fun k => hfM (ψ k)) hsm hae' hpS hp.2.2
  obtain ⟨z, hz⟩ := dprim_inner (p := p) hp.2.2
  have l2 : Tendsto (fun k => dprim (stripL m (dn / 2) 0 0 (f (ψ k))) p) atTop (𝓝 (dprim G p)) := by
    have e1 : dprim G p = dprim q.2 p := by
      refine (dprim_congr (S := p.1) (T := p.2) ?_ le_rfl le_rfl).symm
      filter_upwards [ae_box q2' (s := p.1) hp.2.2, ae_restrict_mem (measurableSet_box _ _), ae_restrict_of_ae (ae_fst_ne p.1)] with r a1 a2 a3
      exact a1 ((lt_of_le_of_ne a2.1.2 a3).trans_le hpS)
    have e2 : ∀ k, dprim (stripL m (dn / 2) 0 0 (f (ψ k))) p = dprim (x (ψ k)).2 p := fun k =>
      (dprim_congr (S := p.1) (T := p.2) (ae_box (f3 (ψ k)) hp.2.2) le_rfl le_rfl).symm
    rw [e1]; simp_rw [e2, hz]
    exact ((hx2.comp hψ.tendsto_atTop).inner tendsto_const_nhds)
  have hiV := h.int p.1 p.2 hp.1 hp.2
  have hiG : IntegrableOn G (box p.1 p.2) := (h.img.mono_measure ((Measure.restrict_mono (box_mono le_rfl hp.2.2) le_rfl).trans (restrict_box_le p.1))).integrable one_le_two
  have e3 : 2 * F p = dprim G p - dprim (fun p => V m (dn / 2) p * F p) p := by
    have i2 : IntegrableOn (fun p => V m (dn / 2) p * F p) (box p.1 p.2) :=
      (hiG.sub (hiV.const_mul 2)).congr (.of_forall fun q => by simp only [Pi.sub_apply, mix]; ring)
    rw [show F p = dprim (mix m (dn / 2) F G) p from h.eq p.1 p.2 hp.1 hp.2, ← dprim_const_mul, dprim, dprim, dprim, ← integral_sub hiG i2]
    congr 1; funext q; simp only [mix]; ring
  have l3 := (l2.sub l1).const_mul (1 / 2)
  have e4 : F p = 1 / 2 * (dprim G p - dprim (fun p => V m (dn / 2) p * F p) p) := by linarith
  rw [e4]
  refine l3.congr fun k => ?_
  have := core_dprim (f1 (ψ k)) m (dn / 2) hp
  change 1 / 2 * (dprim _ p - dprim _ p) = _
  linarith

/-- The whole quantity. -/
noncomputable def eg (F G : ℝ × ℝ → ℝ) : ℝ := (∫ p in strip, G p ^ 2) + ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2

theorem en_le {S : ℝ} {F G : ℝ × ℝ → ℝ} (hG : MemLp G 2 (volume.restrict strip)) : en S F G ≤ eg F G :=
  add_le_add (setIntegral_mono_set hG.integrable_sq (.of_forall fun _ => sq_nonneg _) (Set.prod_mono Ioo_subset_Ioi_self le_rfl).eventuallyLE) le_rfl

theorem apri' (m dn : ℕ) (hd : Even dn ∨ dn = 1) : ∃ C, 0 ≤ C ∧ ∀ F G, Dom m (dn / 2) (Even dn) F G → Gr (mix m (dn / 2) F G) → ∀ S, 2 ≤ S →
    Est dn S (C * eg F G) F := by
  obtain ⟨C, hC, h⟩ := apri m dn hd
  exact ⟨C, hC, fun F G h1 h2 S hS => Est.mono (h F G h1 h2 S hS) (mul_le_mul_of_nonneg_left (en_le h1.img) hC)⟩

theorem sol_of_gr {m dn : ℕ} (hd : Even dn ∨ dn = 1) {F G : ℝ × ℝ → ℝ} (h1 : Dom m (dn / 2) (Even dn) F G) (h2 : Gr (mix m (dn / 2) F G)) : Sol m dn F G := by
  obtain ⟨C, -, h⟩ := apri' m dn hd
  exact ⟨h1, _, h F G h1 h2⟩

theorem apri_sol (m dn : ℕ) (hd : Even dn ∨ dn = 1) : ∃ C, 0 ≤ C ∧ ∀ F G, Sol m dn F G → ∀ S, 2 ≤ S → Est dn S (C * eg F G) F := by
  obtain ⟨C, hC, h⟩ := apri' m dn hd
  exact ⟨C, hC, fun F G h1 => h F G h1.1 (h1.gr hd)⟩

theorem Sol.add_smul {m dn : ℕ} (hd : Even dn ∨ dn = 1) {F G F' G' : ℝ × ℝ → ℝ} (h : Sol m dn F G) (h' : Sol m dn F' G') (c : ℝ) :
    Sol m dn (fun p => F p + c * F' p) (fun p => G p + c * G' p) := by
  refine sol_of_gr hd (h.1.add_smul h'.1 c) ?_
  have e : mix m (dn / 2) (fun p => F p + c * F' p) (fun p => G p + c * G' p) = fun p => mix m (dn / 2) F G p + c * mix m (dn / 2) F' G' p := by
    funext p; simp only [mix]; ring
  rw [e]
  refine LeftSol.Gr.add (fun S hS => h.1.int S _ hS pi_mem) (fun S hS => (h'.1.int S _ hS pi_mem).const_mul c) (h.gr hd) ?_
  obtain ⟨B, hB, h1⟩ := h'.gr hd
  refine ⟨c ^ 2 * B, by positivity, fun R hR => ⟨((h1 R hR).1.const_mul c).ae_eq (.of_forall fun p => (sprim_const_mul c _ p).symm), ?_⟩⟩
  simp_rw [sprim_const_mul, mul_pow]
  rw [integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h1 R hR).2 (sq_nonneg c)

theorem Sol.img_mem {m dn : ℕ} (hd : Even dn ∨ dn = 1) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) : h.1.img.toLp _ ∈ rng m dn := LeftRange.img_mem h.1 (h.gr hd)

end PrescribedMean.LeftApri
