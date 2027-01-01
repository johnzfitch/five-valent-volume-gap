/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a pair of functions with `2 F_{st} + V F = A`, `2 G_{st} + V G = B`, the boundary values and the
size at the corners. The function `F` is the double primitive of `(A - V F) / 2` up to the corner. The proofs are those of `PhaseRule/LinearTest*.lean`, where `A = σ G` and `B = σ F`.
-/
import LevelCrossing.ThirdProf

namespace LevelCrossing.ThirdProf

open MeasureTheory Filter Topology Set HalfStrip HalfStrip.Corner PhaseRule.LinearTest

variable {m n lam c : ℝ} {F G Fs Gs A B : ℝ × ℝ → ℝ} {closed : Prop}

namespace Data

variable (P : Data (potential m n lam c) closed F G Fs Gs A B)
include P

theorem vf_bound (S : ℝ) : ∃ D, 0 ≤ D ∧ ∀ p ∈ box S Real.pi, |potential m n lam c p * F p| ≤
    D * ((p.1 * p.2) ^ (-(3 / 4) : ℝ) + (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ) + 1) := by
  obtain ⟨C, r, hC, hr, hr1, h⟩ := P.corner
  obtain ⟨D₁, hD1, h1⟩ := near_bound m n lam c hC
  obtain ⟨D₂, hD2, h2⟩ := near_bound n m (-lam) c hC
  obtain ⟨D₃, hD3, h3⟩ := exists_potential_bound m n lam c S hr
  obtain ⟨C₄, hC4, h4⟩ := P.bound
  refine ⟨D₁ + D₂ + D₃ * C₄, by positivity, fun p hp => ?_⟩
  have hpD := box_sub S hp
  have x1 : 0 ≤ (p.1 * p.2) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (mul_nonneg hp.1.1.le hp.2.1.le) _
  have x2 : 0 ≤ (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ) := Real.rpow_nonneg (mul_nonneg hp.1.1.le (sub_nonneg.2 hp.2.2)) _
  have x3 : 0 ≤ D₃ * C₄ := mul_nonneg hD3 hC4
  generalize hA : (p.1 * p.2) ^ (-(3 / 4) : ℝ) = A at *
  generalize hB : (p.1 * (Real.pi - p.2)) ^ (-(3 / 4) : ℝ) = B at *
  have y1 := mul_nonneg hD1 x1
  have y2 := mul_nonneg hD1 x2
  have y3 := mul_nonneg hD2 x1
  have y4 := mul_nonneg hD2 x2
  have y5 := mul_nonneg x3 x1
  have y6 := mul_nonneg x3 x2
  by_cases c1 : dist p (0, 0) ≤ r
  · have h5 := c1.trans hr1
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hp.1.1, abs_of_pos hp.2.1] at h5
    have h6 := h1 p ⟨⟨hp.1.1, (le_max_left _ _).trans h5⟩, hp.2.1, (le_max_right _ _).trans h5⟩ (F p) ((h p hpD).1 c1).1
    rw [hA] at h6
    nlinarith
  by_cases c2 : dist p (0, Real.pi) ≤ r
  · by_cases hpp : p.2 = Real.pi
    · have : potential m n lam c p = 0 := by simp [potential, hpp]
      rw [this, zero_mul, abs_zero]; nlinarith
    have hlt : 0 < Real.pi - p.2 := sub_pos.2 (lt_of_le_of_ne hp.2.2 hpp)
    have h5 := c2.trans hr1
    rw [← dist_flip_zero, Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at h5
    simp only [Corner.flip, abs_of_pos hp.1.1, abs_of_pos hlt] at h5
    have h6 := h2 (Corner.flip p) ⟨⟨hp.1.1, (le_max_left _ _).trans h5⟩, hlt, (le_max_right _ _).trans h5⟩ (F p)
      (by rw [dist_flip_zero]; exact ((h p hpD).2 c2).1)
    rw [potential_flip, Corner.flip_flip, neg_mul, abs_neg] at h6
    simp only [Corner.flip, hB] at h6
    nlinarith
  · have h5 := h3 p ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2.1.le, hp.2.2⟩ (lt_of_not_ge c1).le (lt_of_not_ge c2).le
    have h6 : |F p| ≤ C₄ := (h4 p hpD).1.trans (mul_le_of_le_one_right hC4 (Real.exp_le_one_iff.2 (by linarith [hp.1.1])))
    rw [abs_mul]
    have h7 := mul_le_mul h5 h6 (abs_nonneg _) hD3
    nlinarith

/-- The right side of the equation for `F` is integrable on bounded strips. -/
theorem integrable_rhs (S : ℝ) : IntegrableOn (fun p => A p - potential m n lam c p * F p) (box S Real.pi) := by
  obtain ⟨D, hD, h⟩ := P.vf_bound S
  obtain ⟨C, hC, h'⟩ := P.size
  have hF : AEStronglyMeasurable F (volume.restrict (box S Real.pi)) := (P.cF.mono (box_sub S)).aestronglyMeasurable (measurableSet_box _ _)
  have hG : AEStronglyMeasurable A (volume.restrict (box S Real.pi)) := (P.cA.mono (box_sub S)).aestronglyMeasurable (measurableSet_box _ _)
  have hc : ∀ a : ℝ, IntegrableOn (fun _ : ℝ × ℝ => a) (box S Real.pi) := fun a => integrableOn_const (volume_box_lt_top _ _).ne
  refine Integrable.sub ?_ ?_
  · refine (hc C).mono' hG ?_
    filter_upwards [ae_restrict_mem (measurableSet_box S Real.pi)] with p hp
    exact (h' p (box_sub S hp)).trans (mul_le_of_le_one_right hC (Real.exp_le_one_iff.2 (by linarith [hp.1.1])))
  · refine ((((integrableOn_rpow_mul (a := -(3 / 4)) (by norm_num) S Real.pi).add (integrableOn_reflected S)).add (hc 1)).const_mul D).mono'
      ((measurable_potential m n lam c).aestronglyMeasurable.mul hF) ?_
    filter_upwards [ae_restrict_mem (measurableSet_box S Real.pi)] with p hp
    exact h p hp

/-- The mixed differences of `F`. -/
theorem rect {s t ε ε' : ℝ} (h1 : 0 < ε) (h2 : ε ≤ s) (h3 : 0 < ε') (h4 : ε' ≤ t) (ht : t ≤ Real.pi) :
    ∫ p in Ioc ε s ×ˢ Ioc ε' t, (A p - potential m n lam c p * F p) / 2 = F (s, t) - F (ε, t) - (F (s, ε') - F (ε, ε')) := by
  have hsub : Ioc ε s ×ˢ Ioc ε' t ⊆ box s Real.pi := fun p hp => ⟨⟨h1.trans hp.1.1, hp.1.2⟩, h3.trans hp.2.1, hp.2.2.trans ht⟩
  have hi := ((P.integrable_rhs s).mono_set hsub).div_const 2
  have hH : ContinuousOn (fun p => (A p - potential m n lam c p * F p) / 2) Dm :=
    ((P.cA).sub (cont_potential.mul P.cF)).div_const 2
  have hD : ∀ x ∈ Icc ε s, ∀ y ∈ Icc ε' t, (x, y) ∈ Dm := fun x hx y hy => mem_Dm_of_pos (h1.trans_le hx.1) ⟨h3.le.trans hy.1, hy.2.trans ht⟩
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [setIntegral_prod _ hi]
  have inner : ∀ x ∈ Ioc ε s, ∫ y in Ioc ε' t, (A (x, y) - potential m n lam c (x, y) * F (x, y)) / 2 = Fs (x, t) - Fs (x, ε') := fun x hx => by
    have hx := Ioc_subset_Icc_self hx
    rw [← intervalIntegral.integral_of_le h4]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y => Fs (x, y)) (fun y hy => ?_) (ContinuousOn.intervalIntegrable ?_)
    · rw [uIcc_of_le h4] at hy; exact P.dFt _ (hD x hx y hy)
    · rw [uIcc_of_le h4]
      exact hH.comp (f := fun y : ℝ => (x, y)) (by fun_prop) fun y hy => hD x hx y hy
  rw [setIntegral_congr_fun measurableSet_Ioc inner, ← intervalIntegral.integral_of_le h2]
  have cont : ∀ y ∈ Icc ε' t, IntervalIntegrable (fun x => Fs (x, y)) volume ε s := fun y hy => by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le h2]
    exact P.cFs.comp (f := fun x : ℝ => (x, y)) (by fun_prop) fun x hx => hD x hx y hy
  have prim : ∀ y ∈ Icc ε' t, ∫ x in ε..s, Fs (x, y) = F (s, y) - F (ε, y) := fun y hy =>
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => F (x, y)) (fun x hx => by
      rw [uIcc_of_le h2] at hx; exact P.dF _ (hD x hx y hy)) (cont y hy)
  rw [intervalIntegral.integral_sub (cont t ⟨h4, le_rfl⟩) (cont ε' ⟨le_rfl, h4⟩), prim t ⟨h4, le_rfl⟩, prim ε' ⟨le_rfl, h4⟩]

/-- `F` is the double primitive, up to the corner. -/
theorem prim {s t : ℝ} (hs : 0 ≤ s) (ht : t ∈ Icc 0 Real.pi) : F (s, t) = 1 / 2 * ∫ p in box s t, (A p - potential m n lam c p * F p) := by
  rcases hs.eq_or_lt with rfl | hs
  · rw [P.left t ht, box, Ioc_self, empty_prod, setIntegral_empty, mul_zero]
  rcases ht.1.eq_or_lt with rfl | ht0
  · rw [P.low s hs.le, box, Ioc_self, prod_empty, setIntegral_empty, mul_zero]
  let e : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have he : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hep : ∀ k, 0 < e k := fun k => by positivity
  have hanti : Antitone e := fun a b hab => one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hU : ⋃ k, Ioc (e k) s ×ˢ Ioc (e k) t = box s t := by
    ext p
    simp only [mem_iUnion, box, mem_prod, mem_Ioc]
    constructor
    · rintro ⟨k, ⟨a, b⟩, a', b'⟩; exact ⟨⟨(hep k).trans a, b⟩, (hep k).trans a', b'⟩
    · rintro ⟨⟨a, b⟩, a', b'⟩
      obtain ⟨k, h1, h2⟩ := ((he.eventually_lt_const a).and (he.eventually_lt_const a')).exists
      exact ⟨k, ⟨h1, b⟩, h2, b'⟩
  have hi : IntegrableOn (fun p => (A p - potential m n lam c p * F p) / 2) (box s t) :=
    ((P.integrable_rhs s).mono_set (box_mono le_rfl ht.2)).div_const 2
  have lim1 : Tendsto (fun k => ∫ p in Ioc (e k) s ×ˢ Ioc (e k) t, (A p - potential m n lam c p * F p) / 2) atTop
      (𝓝 (∫ p in box s t, (A p - potential m n lam c p * F p) / 2)) := by
    rw [← hU] at hi ⊢
    exact tendsto_setIntegral_of_monotone (fun k => measurableSet_Ioc.prod measurableSet_Ioc)
      (fun a b hab => prod_mono (Ioc_subset_Ioc_left (hanti hab)) (Ioc_subset_Ioc_left (hanti hab))) hi
  have hpt : ∀ (u : ℝ → ℝ × ℝ), Continuous u → u 0 ∈ closedStrip → (∀ᶠ k in atTop, u (e k) ∈ closedStrip) → Tendsto (fun k => F (u (e k))) atTop (𝓝 (F (u 0))) :=
    fun u hu h0 hk => (P.contF _ h0).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hu.tendsto 0).comp he, hk⟩)
  have hes : ∀ᶠ k in atTop, e k ≤ s ∧ e k ≤ t := ((he.eventually_lt_const hs).and (he.eventually_lt_const ht0)).mono fun k h => ⟨h.1.le, h.2.le⟩
  have l1 := hpt (fun x => (x, t)) (by fun_prop) ⟨mem_Ici.2 le_rfl, ht⟩ (Eventually.of_forall fun k => ⟨(hep k).le, ht⟩)
  have l2 := hpt (fun x => (s, x)) (by fun_prop) ⟨hs.le, le_rfl, Real.pi_pos.le⟩ (hes.mono fun k h => ⟨hs.le, (hep k).le, h.2.trans ht.2⟩)
  have l3 := hpt (fun x => (x, x)) (by fun_prop) zero_mem (hes.mono fun k h => ⟨(hep k).le, (hep k).le, h.2.trans ht.2⟩)
  rw [P.left t ht] at l1
  rw [P.low s hs.le] at l2
  rw [P.low 0 le_rfl] at l3
  have lim2 := ((tendsto_const_nhds (x := F (s, t))).sub l1).sub (l2.sub l3)
  simp only [sub_zero] at lim2
  have := tendsto_nhds_unique lim1 (lim2.congr' (hes.mono fun k h => (P.rect (hep k) h.1 (hep k) h.2 ht.2).symm))
  rw [← this, integral_div]; ring

/-- The pair `(F, A)` is in the domain. -/
theorem inDomain {q : H × H} (h1 : q.1 =ᵐ[volume.restrict strip] F) (h2 : q.2 =ᵐ[volume.restrict strip] fun p => A p) :
    InDomain m n lam c closed q := by
  have hbox : ∀ {s t : ℝ}, t ≤ Real.pi → (fun p => q.2 p - potential m n lam c p * F p) =ᵐ[volume.restrict (box s t)]
      fun p => A p - potential m n lam c p * F p := fun {s t} ht => by
    have h3 := (ae_restrict_iff' (measurableSet_Ioi.prod measurableSet_Ioo)).1 h2
    filter_upwards [ae_restrict_of_ae h3, ae_restrict_of_ae (ae_snd_ne Real.pi), ae_restrict_mem (measurableSet_box s t)] with p a b hp
    rw [a ⟨hp.1.1, hp.2.1, lt_of_le_of_ne (hp.2.2.trans ht) b⟩]
  refine ⟨F, P.contF, h1, P.left, P.low, P.high, ⟨1 / 2, by norm_num, ?_⟩, fun s t hs ht => ⟨?_, ?_⟩⟩
  · obtain ⟨C, r, hC, hr, hr1, h⟩ := P.corner
    obtain ⟨M, hM, h'⟩ := P.bound
    have e0 : F (0, 0) = 0 := P.low 0 le_rfl
    have e1 : F (0, Real.pi) = 0 := P.left _ ⟨Real.pi_pos.le, le_rfl⟩
    have far : ∀ p ∈ Dm, ∀ d : ℝ, r < d → |F p| ≤ (C + M / r ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := fun p hp d hd => by
      have h3 : |F p| ≤ M := (h' p hp).1.trans (mul_le_of_le_one_right hM (Real.exp_le_one_iff.2 (by linarith [show (0 : ℝ) ≤ p.1 from hp.1.1])))
      have h4 : r ^ (1 / 2 : ℝ) ≤ d ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hr.le hd.le (by norm_num)
      have h5 : 0 < r ^ (1 / 2 : ℝ) := by positivity
      calc |F p| ≤ M / r ^ (1 / 2 : ℝ) * r ^ (1 / 2 : ℝ) := by rwa [div_mul_cancel₀ _ h5.ne']
        _ ≤ (C + M / r ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := by gcongr; linarith
    have near : ∀ x d : ℝ, 0 ≤ d → x ≤ C * d ^ (1 / 2 : ℝ) → x ≤ (C + M / r ^ (1 / 2 : ℝ)) * d ^ (1 / 2 : ℝ) := fun x d hd hx =>
      hx.trans (by gcongr; exact le_add_of_nonneg_right (by positivity))
    refine ⟨C + M / r ^ (1 / 2 : ℝ), fun p hp => ?_⟩
    by_cases c1 : p = (0, 0)
    · rw [c1, e0, abs_zero]; exact ⟨fun _ => by positivity, fun _ => by positivity⟩
    by_cases c2 : p = (0, Real.pi)
    · rw [c2, e1, abs_zero]; exact ⟨fun _ => by positivity, fun _ => by positivity⟩
    have hpD : p ∈ Dm := ⟨hp, c1, c2⟩
    constructor <;> intro _
    · rcases le_or_gt (dist p (0, 0)) r with h3 | h3
      · exact near _ _ dist_nonneg ((h p hpD).1 h3).1
      · exact far p hpD _ h3
    · rcases le_or_gt (dist p (0, Real.pi)) r with h3 | h3
      · exact near _ _ dist_nonneg ((h p hpD).2 h3).1
      · exact far p hpD _ h3
  · exact ((P.integrable_rhs s).mono_set (box_mono le_rfl ht.2)).congr (hbox ht.2).symm
  · rw [P.prim hs ht]
    congr 1
    exact (integral_congr_ae (hbox ht.2)).symm

end Data

end LevelCrossing.ThirdProf
