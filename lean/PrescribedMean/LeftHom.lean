/-
The left end, part 13: the pairs with the image zero are the combinations of the `m` products. If `F` is orthogonal to the products on `1 < s < 2`, its mass
there is bounded by the norm of its image. So the closure of the range of `H` is the set of the images of the pairs.
-/
import PrescribedMean.LeftLimit
import FreeEnd.LeftEndUnique
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

namespace PrescribedMean.LeftHom

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange LeftEst LeftSol LeftCore LeftApri LeftLimit
open FreeEnd.LeftEnd (fam tr zz' Om)
open scoped Polynomial

variable {m dn : ℕ}

theorem om_eq : Om = strip := rfl

theorem closure_strip : closure strip = closedStrip := by rw [strip, closure_prod_eq, closure_Ioi, closure_Ioo Real.pi_pos.ne]; rfl

theorem eqOn_closed {f g : ℝ × ℝ → ℝ} (hf : ContinuousOn f closedStrip) (hg : ContinuousOn g closedStrip) (h : ∀ p ∈ strip, f p = g p) :
    ∀ p ∈ closedStrip, f p = g p :=
  EqOn.of_subset_closure h hf hg strip_subset_closedStrip closure_strip.ge

theorem fam_cont (m dn j : ℕ) : ContinuousOn (fam m dn j) closedStrip := FreeEnd.LeftEnd.zz_cont _ _ _ _

/-- The pairs with the image zero. -/
theorem hom_span (hmn : Even dn → 2 * m ≤ dn) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) (h0 : G =ᵐ[volume.restrict strip] 0) :
    ∃ c : ℕ → ℝ, ∀ p ∈ closedStrip, F p = ∑ j ∈ Finset.range m, c j * fam m dn j p := by
  have h1 : Dom m (dn / 2) (Even dn) F 0 := h.1.congr h0
  have hL : FreeEnd.IsLeft m (dn / 2) (Even dn) F := by
    refine ⟨h1.cont, h1.z0, h1.zt, h1.zp, h1.cor, fun s t hs ht => ⟨?_, ?_⟩⟩
    · refine ((h1.int s t hs ht).const_mul (-2)).congr (.of_forall fun p => ?_)
      simp only [mix, Pi.zero_apply]; ring
    · rw [h1.eq s t hs ht, dprim, ← integral_const_mul]
      congr 1; funext p; simp only [mix, Pi.zero_apply]; ring
  obtain ⟨c, hc⟩ := FreeEnd.LeftEnd.sl_span (decide (Even dn)) (fun j => FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j)) ((dn : ℝ) / 2) m
    (fun j hj => ⟨FreeEnd.LeftEnd.fam_eig_y hmn hj, FreeEnd.LeftEnd.qp_one _ _ _⟩) F (FreeEnd.LeftEnd.sl_of_isLeft hL)
  exact ⟨c, eqOn_closed h1.cont (continuousOn_finsetSum _ fun j _ => continuousOn_const.mul (fam_cont _ _ _)) hc⟩

theorem tr_smooth (cl : Bool) (j : ℕ) (p q : ℝ[X]) : ContDiff ℝ 1 (tr cl j p q) := by
  have e : tr cl j p q = fun t => (if cl then Real.sin t else √2 * Real.sin (t / 2)) ^ (2 * j + 1) * p.eval (-Real.cos t) * q.eval (Real.cos t) :=
    funext fun t => FreeEnd.LeftEnd.tr_eq cl j p q t
  have h1 : ContDiff ℝ 1 fun t => p.eval (-Real.cos t) := by
    have h : ContDiff ℝ 1 fun x : ℝ => p.eval x := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) p 1
    exact h.comp Real.contDiff_cos.neg
  have h2 : ContDiff ℝ 1 fun t => q.eval (Real.cos t) := by
    have h : ContDiff ℝ 1 fun x : ℝ => q.eval x := by simpa using Polynomial.contDiff_aeval (𝕜 := ℝ) q 1
    exact h.comp Real.contDiff_cos
  rw [e]
  refine (ContDiff.mul ?_ h1).mul h2
  cases cl
  · simp only [Bool.false_eq_true, ite_false]; fun_prop
  · simp only [ite_true]; fun_prop

/-- The products are pairs with the image zero. -/
theorem fam_sol (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) {j : ℕ} (hj : j < m) : Sol m dn (fam m dn j) 0 := by
  have hL := FreeEnd.LeftEnd.fam_isLeft hmn hj
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hL
  have e : mix m (dn / 2) (fam m dn j) 0 = fun p => FreeEnd.LeftEnd.cc m (dn / 2) p * fam m dn j p := by
    funext p; rw [FreeEnd.LeftEnd.cc_eq]; simp only [mix, Pi.zero_apply]; ring
  have hD : Dom m (dn / 2) (Even dn) (fam m dn j) 0 := by
    refine ⟨MemLp.zero, h1, h2, h3, h4, h5, fun s t hs ht => ?_, fun s t hs ht => ?_⟩
    · refine ((h6 s t hs ht).1.const_mul (-(1 / 2))).congr (.of_forall fun p => ?_)
      simp only [mix, Pi.zero_apply]; ring
    · rw [(h6 s t hs ht).2, dprim, ← integral_const_mul]
      congr 1; funext p; simp only [mix, Pi.zero_apply]; ring
  refine sol_of_gr hd hD ?_
  obtain ⟨C, hC, hr⟩ := FreeEnd.LeftEnd.zz_rate (decide (Even dn)) j (FreeEnd.LeftEnd.xp j (m - 1 - j)) (FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j))
  obtain ⟨D, hD1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
    ((tr_smooth (decide (Even dn)) j (FreeEnd.LeftEnd.xp j (m - 1 - j)) (FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j))).continuous_deriv le_rfl).continuousOn
  have hb : ∀ p ∈ strip, 1 ≤ p.1 → |sprim (mix m (dn / 2) (fam m dn j) 0) p| ≤ C + |D| := fun p hp hp1 => by
    rw [e, ← ((FreeEnd.LeftEnd.sl_of_isLeft hL).prim p hp).1.deriv]
    have h7 := (hr p.1 hp1).2 p.2 hp.2
    have h8 := (hD1 p.2 ⟨hp.2.1.le, hp.2.2.le⟩).trans (le_abs_self _)
    rw [Real.norm_eq_abs] at h8
    have h9 : C * Real.exp (-p.1) ≤ C := mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by linarith))
    have h10 := abs_sub_abs_le_abs_sub (deriv (fun x => fam m dn j (p.1, x)) p.2)
      (deriv (tr (decide (Even dn)) j (FreeEnd.LeftEnd.xp j (m - 1 - j)) (FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j))) p.2)
    have h11 : |deriv (fun x => fam m dn j (p.1, x)) p.2 - deriv (tr (decide (Even dn)) j (FreeEnd.LeftEnd.xp j (m - 1 - j))
      (FreeEnd.LeftEnd.qp (decide (Even dn)) j (FreeEnd.LeftEnd.kk dn j))) p.2| ≤ C * Real.exp (-p.1) := h7
    linarith
  refine ⟨(C + |D|) ^ 2 * Real.pi, by have := Real.pi_pos; positivity, fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hvol : volume.real (band R) = R * Real.pi := by
    rw [band, measureReal_def, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Ioo, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by linarith), sub_zero, ENNReal.toReal_ofReal Real.pi_pos.le]; ring
  have hfin : IsFiniteMeasure (volume.restrict (band R)) := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono (band_sub_box hR0)).trans_lt (volume_box_lt_top _ _)⟩
  have hae : ∀ᵐ p ∂volume.restrict (band R), |sprim (mix m (dn / 2) (fam m dn j) 0) p| ≤ C + |D| :=
    (ae_restrict_mem (band_meas R)).mono fun p hp => hb p (band_sub hR0 hp) (hR.trans hp.1.1)
  have hm : MemLp (sprim (mix m (dn / 2) (fam m dn j) 0)) 2 (volume.restrict (band R)) :=
    MemLp.of_bound ((aestronglyMeasurable_sprim (hD.int (2 * R) Real.pi (by linarith) pi_mem).aestronglyMeasurable).mono_measure
      (Measure.restrict_mono (band_sub_box hR0) le_rfl)) (C + |D|) hae
  refine ⟨hm, ?_⟩
  calc _ ≤ ∫ p in band R, (C + |D|) ^ 2 := integral_mono_ae hm.integrable_sq (integrable_const _) (hae.mono fun p hp => by
        simp only; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2)
    _ = (C + |D|) ^ 2 * Real.pi * R := by rw [setIntegral_const, hvol, smul_eq_mul]; ring
    _ ≤ _ := by have := Real.pi_pos; gcongr; nlinarith

/-- The band where the mass is measured. -/
abbrev Bn : Set (ℝ × ℝ) := Ioo 1 2 ×ˢ Ioo 0 Real.pi

theorem bn_sub : Bn ⊆ strip := prod_mono (fun _ hx => zero_lt_one.trans hx.1) le_rfl

theorem bn_box : Bn ⊆ Icc 0 2 ×ˢ Icc 0 Real.pi := prod_mono (fun x hx => ⟨by linarith [hx.1], hx.2.le⟩) Ioo_subset_Icc_self

instance : IsFiniteMeasure (volume.restrict Bn) := ⟨by
  rw [Measure.restrict_apply_univ]; exact (measure_mono bn_box).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top⟩

theorem memLp_bn {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) : MemLp F 2 (volume.restrict Bn) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn (hF.mono (FreeEnd.LeftEnd.closed_box_sub 2))
  exact MemLp.of_bound ((cont_aesm hF).mono_measure (Measure.restrict_mono bn_sub le_rfl)) M
    ((ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp => hM p (bn_box hp))

theorem sol_zero (m dn : ℕ) : Sol m dn 0 0 := by
  have h : Dom m (dn / 2) (Even dn) 0 0 := by
    have e : mix m (dn / 2) 0 0 = 0 := by funext p; simp [mix]
    refine ⟨MemLp.zero, continuousOn_const, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ⟨1, one_pos, 0, fun p _ => ⟨fun _ => by simp, fun _ => by simp⟩⟩,
      fun s t _ _ => ?_, fun s t _ _ => ?_⟩
    · rw [e]; exact integrable_zero _ _ _
    · rw [e]; simp [dprim]
  exact ⟨h, 0, fun S _ => ⟨le_rfl, fun _ _ => rfl, fun _ _ _ _ _ _ => by simp, fun _ _ => by simp, fun _ _ _ => by simp⟩⟩

theorem Sol.congr {F G G' : ℝ × ℝ → ℝ} (h : Sol m dn F G) (e : G =ᵐ[volume.restrict strip] G') : Sol m dn F G' := ⟨h.1.congr e, h.2⟩

theorem Sol.smul (hd : Even dn ∨ dn = 1) {F G : ℝ × ℝ → ℝ} (h : Sol m dn F G) (c : ℝ) : Sol m dn (fun p => c * F p) fun p => c * G p := by
  simpa using LeftApri.Sol.add_smul hd (sol_zero m dn) h c

theorem norm_toLp_sq {G : ℝ × ℝ → ℝ} (h : MemLp G 2 (volume.restrict strip)) : ‖h.toLp G‖ ^ 2 = ∫ p in strip, G p ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae (h.coeFn_toLp.mono fun p hp => ?_)
  simp only [hp]; simp [pow_two]

/-- **The mass on `1 < s < 2`.** -/
theorem mass (hd : Even dn ∨ dn = 1) (hmn : Even dn → 2 * m ≤ dn) : ∃ C, 0 ≤ C ∧ ∀ F G, Sol m dn F G → (∀ j < m, ∫ p in Bn, F p * fam m dn j p = 0) →
    ∫ p in Bn, F p ^ 2 ≤ C * ∫ p in strip, G p ^ 2 := by
  by_contra hcon
  push Not at hcon
  choose F G h1 h2 h3 using fun k : ℕ => hcon k (Nat.cast_nonneg k)
  have hI : ∀ k, 0 ≤ ∫ p in strip, G k p ^ 2 := fun k => integral_nonneg fun _ => sq_nonneg _
  have hb : ∀ k, 0 < ∫ p in Bn, F k p ^ 2 := fun k => (mul_nonneg (Nat.cast_nonneg k) (hI k)).trans_lt (h3 k)
  set a : ℕ → ℝ := fun k => (√(∫ p in Bn, F k p ^ 2))⁻¹ with ha
  have ha2 : ∀ k, a k ^ 2 * ∫ p in Bn, F k p ^ 2 = 1 := fun k => by
    rw [ha]; simp only; rw [inv_pow, Real.sq_sqrt (hb k).le, inv_mul_cancel₀ (hb k).ne']
  have hS := fun k => Sol.smul hd (h1 k) (a k)
  have m1 : ∀ k, ∫ p in Bn, (a k * F k p) ^ 2 = 1 := fun k => by simp_rw [mul_pow]; rw [integral_const_mul, ha2]
  have m2 : ∀ k : ℕ, 0 < k → ∫ p in strip, (a k * G k p) ^ 2 ≤ 1 / k := fun k hk => by
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    simp_rw [mul_pow]; rw [integral_const_mul, le_div_iff₀ hk']
    calc _ = a k ^ 2 * (k * ∫ p in strip, G k p ^ 2) := by ring
      _ ≤ a k ^ 2 * ∫ p in Bn, F k p ^ 2 := mul_le_mul_of_nonneg_left (h3 k).le (sq_nonneg _)
      _ = 1 := ha2 k
  have l0 : Tendsto (fun k => ∫ p in strip, (a k * G k p) ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun k => integral_nonneg fun _ => sq_nonneg _) ?_ tendsto_one_div_atTop_nhds_zero_nat
    filter_upwards [eventually_gt_atTop 0] with k hk using m2 k hk
  obtain ⟨M, hM⟩ := l0.bddAbove_range
  have hg : Tendsto (fun k => (hS k).1.img.toLp _) atTop (𝓝 (0 : H)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have := l0.sqrt
    rw [Real.sqrt_zero] at this
    refine this.congr fun k => ?_
    rw [← norm_toLp_sq (hS k).1.img, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨ψ, hψ, P, hP, hl⟩ := limit hd hS (M := M + 1) (fun k => add_le_add (hM ⟨k, rfl⟩) (m1 k).le) (g := 0) (fun z => hg.inner tendsto_const_nhds)
  obtain ⟨C, hC, hap⟩ := apri_sol m dn hd
  -- limits of integrals over the band
  have hbd : ∀ k, ∀ p ∈ Bn, |a (ψ k) * F (ψ k) p| ≤ √(3 * (C * (M + 1)) * 4) := fun k p hp => by
    have h4 := Est.mono (hap _ _ (hS (ψ k)) 2 le_rfl) (mul_le_mul_of_nonneg_left (add_le_add (hM ⟨ψ k, rfl⟩) (m1 (ψ k)).le : eg _ _ ≤ M + 1) hC)
    have hp1 : 0 ≤ p.1 := by linarith [hp.1.1]
    have h5 := h4.hol p.1 ⟨hp1, hp.1.2.le⟩ p.2 ⟨hp.2.1.le, hp.2.2.le⟩ 0 ⟨le_rfl, Real.pi_pos.le⟩
    rw [h4.z p.1 ⟨hp1, hp.1.2.le⟩, sub_zero, sub_zero, abs_of_pos hp.2.1] at h5
    refine Real.abs_le_sqrt (h5.trans ?_)
    refine mul_le_mul (mul_le_mul_of_nonneg_right (by linarith [hp.1.2]) h4.nn) (by linarith [hp.2.2, Real.pi_lt_four]) hp.2.1.le (mul_nonneg (by norm_num) h4.nn)
  have hae : ∀ᵐ p ∂volume.restrict Bn, Tendsto (fun k => a (ψ k) * F (ψ k) p) atTop (𝓝 (P p)) :=
    (ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)).mono fun p hp => hl p (strip_subset_closedStrip (bn_sub hp))
  have hsm : ∀ k, AEStronglyMeasurable (fun p => a (ψ k) * F (ψ k) p) (volume.restrict Bn) := fun k => (memLp_bn (hS (ψ k)).1.cont).aestronglyMeasurable
  have e1 : ∫ p in Bn, P p ^ 2 = 1 := by
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun _ => √(3 * (C * (M + 1)) * 4) ^ 2) (fun k => (hsm k).pow 2) (integrable_const _)
      (fun k => ?_) (hae.mono fun p hp => hp.pow 2)) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      change ‖(a (ψ k) * F (ψ k) p) ^ 2‖ ≤ _
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd k p hp) 2
    · exact tendsto_const_nhds.congr fun k => (m1 (ψ k)).symm
  have e2 : ∀ j < m, ∫ p in Bn, P p * fam m dn j p = 0 := fun j hj => by
    have hfb := memLp_bn (fam_cont m dn j)
    refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (fun p => √(3 * (C * (M + 1)) * 4) * ‖fam m dn j p‖)
      (fun k => (hsm k).mul hfb.aestronglyMeasurable) ((hfb.integrable one_le_two).norm.const_mul _)
      (fun k => ?_) (hae.mono fun p hp => hp.mul_const _)) ?_
    · filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod measurableSet_Ioo)] with p hp
      change ‖a (ψ k) * F (ψ k) p * fam m dn j p‖ ≤ _
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hbd k p hp) (norm_nonneg _)
    · have : ∀ k, ∫ p in Bn, a (ψ k) * F (ψ k) p * fam m dn j p = 0 := fun k => by
        simp_rw [mul_assoc]; rw [integral_const_mul, h2 (ψ k) j hj, mul_zero]
      exact tendsto_const_nhds.congr fun k => (this k).symm
  obtain ⟨c, hc⟩ := hom_span hmn hP (Lp.coeFn_zero _ _ _)
  have e3 : ∫ p in Bn, P p ^ 2 = ∑ j ∈ Finset.range m, c j * ∫ p in Bn, P p * fam m dn j p := by
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum (f := fun j p => c j * (P p * fam m dn j p)) _
      fun j _ => (((memLp_bn hP.1.cont).integrable_mul (memLp_bn (fam_cont m dn j))).const_mul (c j))]
    refine setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    change P p ^ 2 = ∑ j ∈ Finset.range m, c j * (P p * fam m dn j p)
    rw [pow_two]; nth_rw 2 [hc p (strip_subset_closedStrip (bn_sub hp))]
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
  rw [e1, Finset.sum_eq_zero fun j hj => by rw [e2 j (Finset.mem_range.1 hj), mul_zero]] at e3
  exact one_ne_zero e3

end PrescribedMean.LeftHom
