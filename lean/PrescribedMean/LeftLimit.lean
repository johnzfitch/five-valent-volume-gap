/-
The left end, part 12: compactness of the pairs. A sequence of pairs with bounded images and bounded mass on `1 < s < 2`, whose images converge weakly,
has a subsequence that converges at each point to a pair with the weak limit as its image.
-/
import PrescribedMean.LeftApri
import FreeEnd.LowerExtract
import FreeEnd.LowerRight

namespace PrescribedMean.LeftLimit

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri

theorem Dom.two_eq {m n : ℝ} {closed : Prop} {F G : ℝ × ℝ → ℝ} (h : Dom m n closed F G) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    2 * F p = dprim G p - dprim (fun p => V m n p * F p) p := by
  have hiV := h.int p.1 p.2 hp.1 hp.2
  have hiG : IntegrableOn G (box p.1 p.2) := (h.img.mono_measure ((Measure.restrict_mono (box_mono le_rfl hp.2.2) le_rfl).trans (restrict_box_le p.1))).integrable one_le_two
  have i2 : IntegrableOn (fun p => V m n p * F p) (box p.1 p.2) :=
    (hiG.sub (hiV.const_mul 2)).congr (.of_forall fun q => by simp only [Pi.sub_apply, mix]; ring)
  rw [show F p = dprim (mix m n F G) p from h.eq p.1 p.2 hp.1 hp.2, ← dprim_const_mul, dprim, dprim, dprim, ← integral_sub hiG i2]
  congr 1; funext q; simp only [mix]; ring

/-- The primitive of the factor in `s`. -/
noncomputable def om (s : ℝ) : ℝ := ∫ x in (0 : ℝ)..s, af (3 / 8) x

theorem af_ii (a b : ℝ) : IntervalIntegrable (af (3 / 8)) volume a b := by
  refine IntervalIntegrable.add ?_ (by apply Continuous.intervalIntegrable; fun_prop)
  exact ((integrable_indicator_iff measurableSet_Ioc).2 (rpow_int (by norm_num) 1 zero_le_one)).intervalIntegrable

theorem om_cont : Continuous om := intervalIntegral.continuous_primitive af_ii 0

theorem om_sub {a b : ℝ} (h : a ≤ b) : ∫ x in Ioc a b, af (3 / 8) x = om b - om a := by
  rw [om, om, intervalIntegral.integral_interval_sub_left (af_ii _ _) (af_ii _ _), intervalIntegral.integral_of_le h]

theorem om_mono {a b : ℝ} (h : a ≤ b) : om a ≤ om b := by
  have h1 := om_sub h
  have h2 : 0 ≤ ∫ x in Ioc a b, af (3 / 8) x := integral_nonneg fun x => (af_pos _ _).le
  linarith

/-- The increments in `s`. -/
theorem incr (m dn : ℕ) (hd : Even dn ∨ dn = 1) : ∃ C, 0 ≤ C ∧ ∀ (F G : ℝ × ℝ → ℝ) (E : ℝ), ContinuousOn F closedStrip → MemLp G 2 (volume.restrict strip) →
    (∀ p ∈ closedStrip, 2 * F p = dprim G p - dprim (fun p => V m (dn / 2) p * F p) p) → (∀ S, 2 ≤ S → Est dn S E F) → ∫ p in strip, G p ^ 2 ≤ E →
    ∀ a b, 0 ≤ a → a ≤ b → ∀ t ∈ Icc 0 Real.pi, |F (b, t) - F (a, t)| ≤ C * √E * (√(b - a) + (om b - om a)) := by
  obtain ⟨K, hK, hmaj⟩ := maj m dn hd
  have hpi := Real.pi_pos
  set B := ∫ t in Ioo 0 Real.pi, bf (7 / 8) t with hB
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo fun t ht => (bf_pos ht).le
  refine ⟨√Real.pi + K * B, by positivity, fun F G E hF hG he hE hGE a b ha hab t ht => ?_⟩
  set Q : Set (ℝ × ℝ) := Ioc a b ×ˢ Ioc 0 t with hQ
  have hQb : Q ⊆ box b t := prod_mono (Ioc_subset_Ioc_left ha) le_rfl
  have hdis : Disjoint (box a t) Q := by
    rw [Set.disjoint_left]; intro p hp hq; exact absurd hp.1.2 (not_le.2 hq.1.1)
  have hun : box b t = box a t ∪ Q := by
    rw [box, box, hQ, ← union_prod, Ioc_union_Ioc_eq_Ioc ha hab]
  have hQs : ∀ᵐ p ∂volume.restrict Q, p ∈ strip :=
    ae_mono ((Measure.restrict_mono (hQb.trans (box_mono le_rfl ht.2)) le_rfl).trans (restrict_box_le b)) (ae_restrict_mem measurableSet_strip)
  have hQle : volume.restrict Q ≤ volume.restrict strip := (Measure.restrict_mono (hQb.trans (box_mono le_rfl ht.2)) le_rfl).trans (restrict_box_le b)
  have hle : volume.restrict (box b t) ≤ volume.restrict strip := (Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le b)
  have hsplit : ∀ {f : ℝ × ℝ → ℝ}, IntegrableOn f (box b t) → dprim f (b, t) - dprim f (a, t) = ∫ p in Q, f p := fun {f} hf => by
    rw [dprim, dprim]
    simp only
    rw [hun, setIntegral_union hdis (measurableSet_Ioc.prod measurableSet_Ioc) (hf.mono_set (box_mono hab le_rfl)) (hf.mono_set hQb)]; ring
  have iG : IntegrableOn G (box b t) := (hG.mono_measure hle).integrable one_le_two
  have hS : b ≤ max b 2 := le_max_left _ _
  have hE2 := hE _ (le_max_right b 2)
  have iV := pot_int hd (m := m) (by linarith [le_max_right b 2]) hE2 (cont_aesm hF) hS ht.2
  have h1 : 2 * (F (b, t) - F (a, t)) = (∫ p in Q, G p) - ∫ p in Q, V m (dn / 2) p * F p := by
    rw [← hsplit iG, ← hsplit iV]
    have e1 := he (b, t) ⟨ha.trans hab, ht⟩
    have e2 := he (a, t) ⟨ha, ht⟩
    linarith
  have hE0 := hE2.nn
  have v1 : volume.real Q = (b - a) * t := by
    rw [hQ, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioc, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), sub_zero, ENNReal.toReal_ofReal ht.1]
  have hfin : IsFiniteMeasure (volume.restrict Q) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono hQb).trans_lt (volume_box_lt_top _ _)⟩
  have h2 : |∫ p in Q, G p| ≤ √Real.pi * √E * √(b - a) := by
    have hc := FreeEnd.Lower.Right.cs_mul (μ := volume.restrict Q) (memLp_const (1 : ℝ)) (hG.mono_measure hQle)
    simp only [one_mul, one_pow] at hc
    rw [integral_const, measureReal_restrict_apply_univ, v1, smul_eq_mul, mul_one] at hc
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hpi.le, Real.sq_sqrt hE0, Real.sq_sqrt (by linarith)]
    have h3 : ∫ p in Q, G p ^ 2 ≤ E := (integral_mono_measure hQle (.of_forall fun _ => sq_nonneg _) hG.integrable_sq).trans hGE
    calc _ ≤ (b - a) * t * E := hc.trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg (by linarith) ht.1))
      _ ≤ (b - a) * Real.pi * E := by have := ht.2; have : 0 ≤ b - a := by linarith
                                      gcongr
      _ = _ := by ring
  have iM : Integrable (fun p : ℝ × ℝ => K * √E * (af (3 / 8) p.1 * bf (7 / 8) p.2)) (volume.restrict strip) :=
    (prod_int (af_int (by norm_num)) (bf_int (by norm_num))).const_mul _
  have h3 : |∫ p in Q, V m (dn / 2) p * F p| ≤ K * B * √E * (om b - om a) := by
    have h4 : ∀ᵐ p ∂volume.restrict Q, ‖V m (dn / 2) p * F p‖ ≤ K * √E * (af (3 / 8) p.1 * bf (7 / 8) p.2) := by
      filter_upwards [hQs, ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p hp hp2
      have := hmaj _ E F (by linarith [le_max_right b 2]) hE2 (3 / 8) le_rfl (by norm_num) p hp (hp2.1.2.trans hS)
      rwa [show (5 / 4 - 3 / 8 : ℝ) = 7 / 8 by norm_num] at this
    refine (norm_integral_le_of_norm_le (iM.mono_measure hQle) h4).trans ?_
    have hsub : Ioc a b ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (fun x hx => ha.trans_lt hx.1) le_rfl
    have hae : (Q : Set (ℝ × ℝ)) ≤ᵐ[volume] (Ioc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) := by
      have : (Ioc a b ×ˢ Ioo 0 Real.pi : Set (ℝ × ℝ)) =ᵐ[volume] Ioc a b ×ˢ Ioc 0 Real.pi := Measure.set_prod_ae_eq .rfl Ioo_ae_eq_Ioc
      exact (Set.prod_mono le_rfl (Ioc_subset_Ioc_right ht.2)).eventuallyLE.trans this.symm.le
    calc _ ≤ ∫ p in Ioc a b ×ˢ Ioo 0 Real.pi, K * √E * (af (3 / 8) p.1 * bf (7 / 8) p.2) := by
          refine setIntegral_mono_set (iM.mono_measure (Measure.restrict_mono hsub le_rfl)) ?_ hae
          refine (ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)).mono fun p hp => ?_
          exact mul_nonneg (by positivity) (mul_nonneg (af_pos _ _).le (bf_pos hp.2).le)
      _ = K * √E * ((om b - om a) * B) := by
          rw [integral_const_mul, Measure.volume_eq_prod, setIntegral_prod_mul, om_sub hab]
      _ = _ := by ring
  have h5 : |2 * (F (b, t) - F (a, t))| ≤ √Real.pi * √E * √(b - a) + K * B * √E * (om b - om a) := by
    rw [h1]; exact (abs_sub _ _).trans (add_le_add h2 h3)
  rw [abs_mul, abs_two] at h5
  have hw : 0 ≤ om b - om a := sub_nonneg.2 (om_mono hab)
  have q1 : 0 ≤ √Real.pi * √E * (om b - om a) := by positivity
  have q2 : 0 ≤ K * B * √E * √(b - a) := by positivity
  have q3 := abs_nonneg (F (b, t) - F (a, t))
  nlinarith

/-- Near `s = 0` the function is `O(√s)`. -/
theorem om_near {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : om s ≤ 3 * √s := by
  have e : om s = ∫ x in (0 : ℝ)..s, (x ^ (-(3 / 8) : ℝ) + Real.exp (-(1 / 2) * x)) := by
    refine intervalIntegral.integral_congr_ae (.of_forall fun x hx => ?_)
    rw [uIoc_of_le hs.1] at hx
    rw [af, indicator_of_mem (show x ∈ Ioc (0 : ℝ) 1 from ⟨hx.1, hx.2.trans hs.2⟩)]
  rw [e]
  have i1 := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := s) (r := -(3 / 8)) (by norm_num)
  have i2 : IntervalIntegrable (fun x : ℝ => Real.exp (-(1 / 2) * x)) volume 0 s := by apply Continuous.intervalIntegrable; fun_prop
  rw [intervalIntegral.integral_add i1 i2, integral_rpow (Or.inl (by norm_num))]
  have h2 : ∫ x in (0 : ℝ)..s, Real.exp (-(1 / 2) * x) ≤ s := by
    calc _ ≤ ∫ x in (0 : ℝ)..s, (1 : ℝ) := intervalIntegral.integral_mono_on hs.1 i2 (by simp) fun x hx => Real.exp_le_one_iff.2 (by linarith [hx.1])
      _ = s := by simp
  have h3 : s ≤ √s := Real.le_sqrt_of_sq_le (by nlinarith [hs.1, hs.2])
  have h4 : s ^ (-(3 / 8) + 1 : ℝ) ≤ √s := by
    rw [Real.sqrt_eq_rpow]
    rcases hs.1.eq_or_lt with h0 | h0
    · rw [← h0, Real.zero_rpow (by norm_num), Real.zero_rpow (by norm_num)]
    · exact Real.rpow_le_rpow_of_exponent_ge h0 hs.2 (by norm_num)
  rw [Real.zero_rpow (by norm_num), sub_zero, show (-(3 / 8) + 1 : ℝ) = 5 / 8 by norm_num]
  rw [show (-(3 / 8) + 1 : ℝ) = 5 / 8 by norm_num] at h4
  have h5 : s ^ (5 / 8 : ℝ) / (5 / 8) ≤ 2 * √s := by rw [div_le_iff₀ (by norm_num)]; linarith [Real.sqrt_nonneg s]
  linarith

theorem cor_of {F : ℝ × ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B) (h : ∀ p ∈ closedStrip, p.1 ≤ 1 → |F p| ≤ B * √p.1) : Cor F := by
  refine ⟨1 / 2, by norm_num, B, fun p hp => ?_⟩
  have key : ∀ y : ℝ, dist p (0, y) ≤ 1 → |F p| ≤ B * dist p (0, y) ^ (1 / 2 : ℝ) := fun y hy => by
    have h2 : p.1 ≤ dist p (0, y) := by
      rw [Prod.dist_eq, Real.dist_eq]; exact le_max_of_le_left (by rw [sub_zero]; exact le_abs_self _)
    refine (h p hp (h2.trans hy)).trans ?_
    rw [← Real.sqrt_eq_rpow]; gcongr
  exact ⟨key 0, key Real.pi⟩

/-- **Compactness.** -/
theorem limit {m dn : ℕ} (hd : Even dn ∨ dn = 1) {F G : ℕ → ℝ × ℝ → ℝ} (h : ∀ k, Sol m dn (F k) (G k)) {M : ℝ} (hM : ∀ k, eg (F k) (G k) ≤ M) {g : H}
    (hg : ∀ z : H, Tendsto (fun k => inner ℝ ((h k).1.img.toLp _) z) atTop (𝓝 (inner ℝ g z))) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ P, Sol m dn P g ∧ ∀ p ∈ closedStrip, Tendsto (fun k => F (ψ k) p) atTop (𝓝 (P p)) := by
  obtain ⟨C, hC, hap⟩ := apri_sol m dn hd
  obtain ⟨D, hD, hinc⟩ := incr m dn hd
  have hpi := Real.pi_pos
  have hsq : ∀ k, 0 ≤ ∫ p in strip, G k p ^ 2 := fun k => integral_nonneg fun _ => sq_nonneg _
  have hms : ∀ k, 0 ≤ ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F k p ^ 2 := fun k => integral_nonneg fun _ => sq_nonneg _
  have hM0 : 0 ≤ M := (add_nonneg (hsq 0) (hms 0)).trans (hM 0)
  set E := (C + 1) * M with hE
  have hE0 : 0 ≤ E := by positivity
  have he : ∀ k S, 2 ≤ S → Est dn S E (F k) := fun k S hS => Est.mono (hap _ _ (h k) S hS) (by
    rw [hE]; nlinarith [hM k, add_nonneg (hsq k) (hms k), mul_le_mul_of_nonneg_left (hM k) hC])
  have hGE : ∀ k, ∫ p in strip, G k p ^ 2 ≤ E := fun k => by
    have h1 := hM k; rw [eg] at h1
    rw [hE]; nlinarith [hms k, mul_nonneg hC hM0]
  have hin := fun k => hinc (F k) (G k) E (h k).1.cont (h k).1.img (fun p hp => Dom.two_eq (h k).1 hp) (he k) (hGE k)
  have hin' : ∀ k, ∀ a b, 0 ≤ a → 0 ≤ b → ∀ t ∈ Icc 0 Real.pi, |F k (b, t) - F k (a, t)| ≤ D * √E * (√|b - a| + |om b - om a|) := fun k a b ha hb t ht => by
    rcases le_total a b with hab | hab
    · rw [abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg (sub_nonneg.2 (om_mono hab))]; exact hin k a b ha hab t ht
    · rw [abs_sub_comm, abs_sub_comm b a, abs_sub_comm (om b), abs_of_nonneg (sub_nonneg.2 hab), abs_of_nonneg (sub_nonneg.2 (om_mono hab))]
      exact hin k b a hb hab t ht
  have hho : ∀ k, ∀ s, 0 ≤ s → ∀ t ∈ Icc 0 Real.pi, ∀ t' ∈ Icc 0 Real.pi, |F k (s, t) - F k (s, t')| ≤ √((1 + s) * E * |t - t'|) := fun k s hs t ht t' ht' =>
    Real.abs_le_sqrt ((he k (max s 2) (le_max_right _ _)).hol s ⟨hs, le_max_left _ _⟩ t ht t' ht')
  have : Nonempty closedStrip := ⟨⟨(0, 0), mem_Ici.2 le_rfl, le_rfl, hpi.le⟩⟩
  obtain ⟨ψ, hψ, P₀, hP₀, hlim⟩ := FreeEnd.Lower.Extract.extract (X := closedStrip) (f := fun k p => F k p) (fun x => by
      refine ⟨√((1 + x.1.1) * E * |x.1.2 - 0|), .of_forall fun k => ?_⟩
      have := hho k x.1.1 x.2.1 x.1.2 x.2.2 0 ⟨le_rfl, hpi.le⟩
      rwa [(h k).1.zt _ x.2.1, sub_zero] at this) (fun x ε hε => by
      have c1 : Continuous fun y : closedStrip => D * √E * (√|y.1.1 - x.1.1| + |om y.1.1 - om x.1.1|) + √((1 + x.1.1) * E * |y.1.2 - x.1.2|) := by
        have := om_cont; fun_prop
      have c2 := c1.tendsto x
      simp only [sub_self, abs_zero, Real.sqrt_zero, add_zero, mul_zero] at c2
      obtain ⟨δ, hδ, h1⟩ := Metric.eventually_nhds_iff.1 (c2.eventually (gt_mem_nhds hε))
      refine ⟨δ, hδ, .of_forall fun k y hy => le_trans ?_ (h1 hy).le⟩
      calc |F k y - F k x| = |(F k (y.1.1, y.1.2) - F k (x.1.1, y.1.2)) + (F k (x.1.1, y.1.2) - F k (x.1.1, x.1.2))| := by congr 1; ring
        _ ≤ _ := (abs_add_le _ _).trans (add_le_add (hin' k _ _ x.2.1 y.2.1 _ y.2.2) (hho k _ x.2.1 _ y.2.2 _ x.2.2)))
  classical
  set P : ℝ × ℝ → ℝ := fun p => if hp : p ∈ closedStrip then P₀ ⟨p, hp⟩ else 0 with hPd
  have hPc : ContinuousOn P closedStrip := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine hP₀.congr fun x => ?_
    simp only [domRestrict_apply, hPd, x.2, dite_true]
  have hl : ∀ p ∈ closedStrip, Tendsto (fun k => F (ψ k) p) atTop (𝓝 (P p)) := fun p hp => by
    simp only [hPd, hp, dite_true]; exact hlim ⟨p, hp⟩
  have hPe : ∀ S, 2 ≤ S → Est dn S E P := fun S hS => Est.lim (by linarith) (fun k => he (ψ k) S hS) tendsto_const_nhds fun p hp _ => hl p hp
  have h2 : ∀ p ∈ closedStrip, 2 * P p = dprim g p - dprim (fun p => V m (dn / 2) p * P p) p := fun p hp => by
    have l1 := pot_lim (m := m) hd (by linarith [le_max_right p.1 2] : 1 ≤ max p.1 2) (fun k => he (ψ k) _ (le_max_right p.1 2)) (fun k => cont_aesm (h (ψ k)).1.cont)
      ((ae_restrict_mem measurableSet_strip).mono fun p hp _ => hl p (strip_subset_closedStrip hp)) (le_max_left _ _) hp.2.2
    obtain ⟨z, hz⟩ := dprim_inner (p := p) hp.2.2
    have l2 : Tendsto (fun k => dprim (G (ψ k)) p) atTop (𝓝 (dprim g p)) := by
      have e2 : ∀ k, dprim (G (ψ k)) p = dprim ((h (ψ k)).1.img.toLp _) p := fun k =>
        (dprim_congr (S := p.1) (T := p.2) (ae_box (h (ψ k)).1.img.coeFn_toLp hp.2.2) le_rfl le_rfl).symm
      simp_rw [e2, hz]
      exact (hg z).comp hψ.tendsto_atTop
    refine tendsto_nhds_unique ((hl p hp).const_mul 2) ((l2.sub l1).congr fun k => ?_)
    rw [Dom.two_eq (h (ψ k)).1 hp]
  have i1 : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn g (box s t) ∧ IntegrableOn (fun p => V m (dn / 2) p * P p) (box s t) := fun s t hs ht =>
    ⟨((Lp.memLp g).mono_measure ((Measure.restrict_mono (box_mono le_rfl ht.2) le_rfl).trans (restrict_box_le s))).integrable one_le_two,
      pot_int hd (by linarith [le_max_right s 2] : 1 ≤ max s 2) (hPe _ (le_max_right _ _)) (cont_aesm hPc) (le_max_left _ _) ht.2⟩
  have hz0 : ∀ t ∈ Icc 0 Real.pi, P (0, t) = 0 := fun t ht => by
    refine tendsto_nhds_unique (hl (0, t) ⟨mem_Ici.2 le_rfl, ht⟩) ?_
    simp_rw [fun k => (h (ψ k)).1.z0 t ht]; exact tendsto_const_nhds
  have hg0 : 0 ≤ ∫ p in strip, g p ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hom0 : om 0 = 0 := intervalIntegral.integral_same
  refine ⟨ψ, hψ, P, ⟨⟨Lp.memLp g, hPc, hz0, fun s hs => ?_, fun hc s hs => ?_, ?_, fun s t hs ht => ((i1 s t hs ht).1.sub (i1 s t hs ht).2).div_const 2,
    fun s t hs ht => ?_⟩, E, hPe⟩, hl⟩
  · refine tendsto_nhds_unique (hl (s, 0) ⟨hs, le_rfl, hpi.le⟩) ?_
    simp_rw [fun k => (h (ψ k)).1.zt s hs]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hl (s, Real.pi) ⟨hs, hpi.le, le_rfl⟩) ?_
    simp_rw [fun k => (h (ψ k)).1.zp hc s hs]; exact tendsto_const_nhds
  · refine cor_of (B := D * √(E + ∫ p in strip, g p ^ 2) * 4) (by positivity) fun p hp hp1 => ?_
    have h3 := hinc P g (E + ∫ p in strip, g p ^ 2) hPc (Lp.memLp g) h2 (fun S hS => Est.mono (hPe S hS) (by linarith)) (by linarith) 0 p.1 le_rfl hp.1 p.2 hp.2
    rw [hz0 p.2 hp.2, sub_zero, sub_zero, hom0, sub_zero] at h3
    refine h3.trans ?_
    rw [mul_assoc (D * _)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    linarith [om_near ⟨hp.1, hp1⟩]
  · have h3 := h2 (s, t) ⟨hs, ht⟩
    have h4 : dprim (mix m (dn / 2) P g) (s, t) = 1 / 2 * (dprim g (s, t) - dprim (fun p => V m (dn / 2) p * P p) (s, t)) := by
      rw [dprim, dprim, dprim, ← integral_sub (i1 s t hs ht).1 (i1 s t hs ht).2, ← integral_const_mul]
      congr 1; funext q; simp only [mix]; ring
    rw [h4]; linarith

end PrescribedMean.LeftLimit
