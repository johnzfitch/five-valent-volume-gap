/-
The left end, part 7: for half-odd common spin the range of `H` is dense, so there are no zero modes. For integral common spin the range together
with the functions of `s` is dense, so the mean determines the zero mode.
-/
import PrescribedMean.LeftRange
import FreeEnd.LeftEndEstimate

namespace PrescribedMean.LeftDense

open MeasureTheory Set HalfStrip HalfStrip.Corner Filter Topology LeftDom LeftRange

/-- The potential away from `s = 0`. -/
theorem pot_far (m n : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ closedStrip, δ ≤ p.1 → |V m n p| ≤ C * Real.exp (-p.1) := by
  obtain ⟨C, hC, h1⟩ := FreeEnd.LeftEnd.pot_decay m n
  obtain ⟨K, hK, h2⟩ := FreeEnd.LeftEnd.exists_pot_bound m n hδ
  refine ⟨C + K * Real.exp 1, by positivity, fun p hp hd => ?_⟩
  have h3 := Real.exp_pos (-p.1)
  rcases le_or_gt 1 p.1 with h | h
  · refine (h1 p.1 h p.2 hp.2).trans ?_
    gcongr
    linarith [mul_nonneg hK (Real.exp_pos 1).le]
  · refine (h2 p ⟨⟨hp.1, by linarith⟩, hp.2⟩ (Or.inl hd)).trans ?_
    have h4 : 1 ≤ Real.exp 1 * Real.exp (-p.1) := by rw [← Real.exp_add]; exact Real.one_le_exp (by linarith)
    calc K ≤ K * (Real.exp 1 * Real.exp (-p.1)) := le_mul_of_one_le_right hK h4
      _ ≤ (C + K * Real.exp 1) * Real.exp (-p.1) := by nlinarith [mul_nonneg hC h3.le]

/-- A square integrable mixed derivative gives the growth condition. -/
theorem gr_of_memLp {u k : ℝ × ℝ → ℝ} (hu : MemLp u 2 (volume.restrict strip)) (e : k =ᵐ[volume.restrict strip] u) : Gr k := by
  refine ⟨4 * ∫ p in strip, u p ^ 2, mul_nonneg (by norm_num) (integral_nonneg fun p => sq_nonneg _), fun R hR => ?_⟩
  have hR0 : 0 < R := by linarith
  have hk : MemLp k 2 (volume.restrict strip) := hu.ae_eq e.symm
  have hb : MemLp k 2 (volume.restrict (box (2 * R) Real.pi)) := hk.mono_measure (restrict_box_le _)
  have hs := memLp_sprim (by linarith : 0 ≤ 2 * R) hb
  have hsub : band R ⊆ box (2 * R) Real.pi := fun p hp => ⟨⟨hR0.trans_le hp.1.1, hp.1.2⟩, hp.2.1, hp.2.2.le⟩
  refine ⟨hs.mono_measure (Measure.restrict_mono hsub le_rfl), ?_⟩
  have h1 := lintegral_sprim_le (by linarith : 0 ≤ 2 * R) hb.aestronglyMeasurable
  have h2 : ∫ p in band R, sprim k p ^ 2 ≤ ∫ p in box (2 * R) Real.pi, sprim k p ^ 2 :=
    setIntegral_mono_set hs.integrable_sq (.of_forall fun p => sq_nonneg _) hsub.eventuallyLE
  have h3 : ∫ p in box (2 * R) Real.pi, sprim k p ^ 2 ≤ (2 * R) ^ 2 * ∫ p in box (2 * R) Real.pi, k p ^ 2 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hs.integrable_sq (.of_forall fun p => sq_nonneg _),
      ← ofReal_integral_eq_lintegral_ofReal hb.integrable_sq (.of_forall fun p => sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (integral_nonneg fun p => sq_nonneg _))).1 h1
  have h4 : ∫ p in box (2 * R) Real.pi, k p ^ 2 ≤ ∫ p in strip, u p ^ 2 := by
    rw [← integral_congr_ae (e.mono fun p hp => by simp only [hp] : (fun p => k p ^ 2) =ᵐ[volume.restrict strip] fun p => u p ^ 2)]
    exact integral_mono_measure (restrict_box_le _) (.of_forall fun p => sq_nonneg _) hk.integrable_sq
  calc _ ≤ (2 * R) ^ 2 * ∫ p in strip, u p ^ 2 := h2.trans (h3.trans (by gcongr))
    _ = _ := by ring

/-- The part of the potential used by the equation. -/
noncomputable def Ad (m n δ : ℝ) (p : ℝ × ℝ) : ℝ := {p : ℝ × ℝ | δ < p.1}.indicator (fun p => V m n p / 2) p

theorem ms (δ : ℝ) : MeasurableSet {p : ℝ × ℝ | δ < p.1} := measurableSet_lt measurable_const measurable_fst

theorem ad_meas (m n δ : ℝ) : Measurable (Ad m n δ) := ((measurable_potential m n 0 0).div_const 2).indicator (ms δ)

theorem ad_bound (m n : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ C, 0 ≤ C ∧ ∀ p ∈ strip, |Ad m n δ p| ≤ C * Real.exp (-p.1) := by
  obtain ⟨C, hC, h⟩ := pot_far m n hδ
  refine ⟨C, hC, fun p hp => ?_⟩
  by_cases hd : p ∈ {p : ℝ × ℝ | δ < p.1}
  · rw [Ad, indicator_of_mem hd, abs_div, abs_two]
    have := h p (strip_subset_closedStrip hp) (le_of_lt hd)
    have := abs_nonneg (V m n p)
    linarith
  · rw [Ad, indicator_of_notMem hd, abs_zero]; positivity

theorem dprim_vanish {u : ℝ × ℝ → ℝ} {δ : ℝ} (h0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → u p = 0) {p : ℝ × ℝ} (hp : p ∈ strip) (hd : p.1 ≤ δ) :
    dprim u p = 0 := by
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [ae_box h0 (s := p.1) hp.2.2.le, ae_restrict_mem (measurableSet_box _ _)] with q a1 a2
  exact a1 (a2.1.2.trans hd)

theorem ad_eq {m n δ : ℝ} {u : ℝ × ℝ → ℝ} (h0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → u p = 0) {p : ℝ × ℝ} (hp : p ∈ strip) :
    2 * (Ad m n δ p * dprim u p) = V m n p * dprim u p := by
  by_cases hd : p ∈ {p : ℝ × ℝ | δ < p.1}
  · rw [Ad, indicator_of_mem hd]; ring
  · rw [dprim_vanish h0 hp (not_lt.1 hd)]; ring

/-- The equation for a free wall. -/
theorem solve_free (m n : ℝ) {δ : ℝ} (hδ : 0 < δ) {G : ℝ × ℝ → ℝ} (hG : MemLp G 2 (volume.restrict strip))
    (h0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → G p = 0) : ∃ F, Dom m n False F G ∧ Gr (mix m n F G) := by
  obtain ⟨C, hC, hb⟩ := ad_bound m n hδ
  obtain ⟨u, hu, he⟩ := LeftVolt.volt_free (ad_meas m n δ) hC hb (hG.const_mul (1 / 2))
  have hu0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → u p = 0 := by
    filter_upwards [he, h0] with p a1 a2 hp
    rw [a1, a2 hp, Ad, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | δ < p.1} from not_lt.2 hp)]; ring
  have he' : ∀ᵐ p ∂volume.restrict strip, 2 * u p = G p - V m n p * dprim u p := by
    filter_upwards [he, ae_restrict_mem measurableSet_strip] with p a1 a2
    rw [← ad_eq hu0 a2]; nth_rw 1 [a1]; ring
  refine ⟨dprim u, of_mix (fun S => hu.mono_measure (restrict_box_le S)) hG hδ hu0 he' (fun h => h.elim), gr_of_memLp hu ?_⟩
  filter_upwards [he'] with p hp
  rw [mix]; linarith

/-- The equation for closed walls, up to a function of `s`. -/
theorem solve_closed (m n : ℝ) {δ : ℝ} (hδ : 0 < δ) {G : ℝ × ℝ → ℝ} (hG : MemLp G 2 (volume.restrict strip))
    (h0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → G p = 0) : ∃ (F : ℝ × ℝ → ℝ) (h : ℝ → ℝ), MemLp h 2 (volume.restrict (Ioi 0)) ∧
      (∀ p ∈ strip, p.1 ≤ δ → F p = 0) ∧
      Dom m n True F (fun p => G p - h p.1) ∧ Gr (mix m n F fun p => G p - h p.1) := by
  obtain ⟨C, hC, hb⟩ := ad_bound m n hδ
  obtain ⟨u, h, hu, hh, hm, he⟩ := LeftVolt.volt_mean (ad_meas m n δ) hC hb (hG.const_mul (1 / 2))
  have e1 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → u p = -h p.1 := by
    filter_upwards [he, h0] with p a1 a2 hp
    rw [a1, a2 hp, Ad, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | δ < p.1} from not_lt.2 hp)]; ring
  have e2 : ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)), s ≤ δ → h s = 0 := by
    filter_upwards [LeftMean.ae_slices e1, hm] with s a1 a2 hs
    rw [integral_congr_ae (a1.mono fun t ht => ht hs), setIntegral_const, Real.volume_real_Ioo_of_le Real.pi_pos.le, smul_eq_mul] at a2
    have := Real.pi_pos
    rcases mul_eq_zero.1 a2 with h | h <;> linarith
  have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict strip) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [LeftMean.strip_prod]; exact Measure.quasiMeasurePreserving_fst
  have hu0 : ∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → u p = 0 := by
    filter_upwards [e1, q1.ae e2] with p a1 a2 hp
    rw [a1 hp, a2 hp, neg_zero]
  have hh' : MemLp (fun p : ℝ × ℝ => h p.1) 2 (volume.restrict strip) := by
    have h3 : MemLp (fun p : ℝ × ℝ => h p.1) 2 ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 Real.pi))) := hh.comp_fst _
    rwa [← LeftMean.strip_prod] at h3
  have he' : ∀ᵐ p ∂volume.restrict strip, 2 * u p = (G p - 2 * h p.1) - V m n p * dprim u p := by
    filter_upwards [he, ae_restrict_mem measurableSet_strip] with p a1 a2
    rw [← ad_eq hu0 a2]; nth_rw 1 [a1]; ring
  refine ⟨dprim u, fun s => 2 * h s, hh.const_mul 2, fun p hp hd => dprim_vanish hu0 hp hd,
    of_mix (fun S => hu.mono_measure (restrict_box_le S)) (hG.sub (hh'.const_mul 2)) hδ hu0 he' (fun _ => hm), gr_of_memLp hu ?_⟩
  filter_upwards [he'] with p hp
  rw [mix]; linarith

/-- A function orthogonal to the functions that vanish near `s = 0` is zero. -/
theorem zero_of_far {Z : H} (h : ∀ δ > 0, ∀ G : H, (∀ᵐ p ∂volume.restrict strip, p.1 ≤ δ → G p = 0) → inner ℝ G Z = 0) : Z = 0 := by
  have h1 : ∀ k : ℕ, ∀ᵐ p ∂volume.restrict strip, 1 / ((k : ℝ) + 1) < p.1 → Z p = 0 := fun k => by
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ : 0 < δ := by positivity
    have hG : MemLp ({p : ℝ × ℝ | δ < p.1}.indicator Z) 2 (volume.restrict strip) := (Lp.memLp Z).indicator (ms δ).nullMeasurableSet
    have h2 := h δ hδ (hG.toLp _) (by
      filter_upwards [hG.coeFn_toLp] with p hp h3
      rw [hp, indicator_of_notMem (show p ∉ {p : ℝ × ℝ | δ < p.1} from not_lt.2 h3)])
    rw [L2.inner_def] at h2
    have h3 : ∫ p in strip, ({p : ℝ × ℝ | δ < p.1}.indicator Z p) ^ 2 = 0 := by
      rw [← h2]
      refine integral_congr_ae ?_
      filter_upwards [hG.coeFn_toLp] with p hp
      rw [hp]
      by_cases h4 : p ∈ {p : ℝ × ℝ | δ < p.1}
      · simp only [indicator_of_mem h4]; simp [pow_two]
      · simp only [indicator_of_notMem h4]; simp
    rw [integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) hG.integrable_sq] at h3
    filter_upwards [h3] with p hp h4
    have := pow_eq_zero_iff two_ne_zero |>.1 hp
    rwa [indicator_of_mem (show p ∈ {p : ℝ × ℝ | δ < p.1} from h4)] at this
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 h1, ae_restrict_mem measurableSet_strip, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p a1 a2 a3
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (show 0 < p.1 from a2.1)
  rw [a3, a1 k hk]; rfl

theorem mem_zeroModes {m dn : ℕ} {Z : H} : Z ∈ zeroModes (leftGraph m dn) ↔ Z ∈ (rng m dn)ᗮ := by
  rw [rng, Submodule.orthogonal_closure]; rfl

/-- For half-odd common spin there are no zero modes at the left end. -/
theorem no_zeroModes {m dn : ℕ} (hn : Odd dn) : zeroModes (leftGraph m dn) = ⊥ := by
  suffices h : ∀ Z : H, Z ∈ (rng m dn)ᗮ → Z = 0 from (Submodule.eq_bot_iff _).2 fun Z hZ => h Z (mem_zeroModes.1 hZ)
  intro Z hZ
  have e : Even dn = False := eq_false (Nat.not_even_iff_odd.2 hn)
  refine zero_of_far fun δ hδ G hG => ?_
  obtain ⟨F, h1, h2⟩ := solve_free m (dn / 2) hδ (Lp.memLp G) hG
  have h3 : Dom m (dn / 2) (Even dn) F G := by rwa [e]
  have h4 := (Submodule.mem_orthogonal _ _).1 hZ _ (img_mem h3 h2)
  rwa [Lp.toLp_coeFn] at h4

/-- The class of a function of `s`. -/
theorem fst_toLp {h : ℝ → ℝ} (hh : MemLp h 2 (volume.restrict (Ioi 0))) (hh' : MemLp (fun p : ℝ × ℝ => h p.1) 2 (volume.restrict strip)) :
    hh'.toLp _ = √Real.pi • LeftMean.jm (hh.toLp _) := by
  refine Lp.ext ?_
  have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict strip) (volume.restrict (Ioi (0 : ℝ))) := by
    rw [LeftMean.strip_prod]; exact Measure.quasiMeasurePreserving_fst
  filter_upwards [hh'.coeFn_toLp, Lp.coeFn_smul (√Real.pi) (LeftMean.jm (hh.toLp _)), LeftMean.jm_ae (hh.toLp _), q1.ae hh.coeFn_toLp] with p a1 a2 a3 a4
  rw [a1, a2, Pi.smul_apply, a3, a4, smul_eq_mul, mul_div_cancel₀ _ (Real.sqrt_pos.2 Real.pi_pos).ne']

/-- The mean determines the zero mode. -/
theorem injective {m n : ℕ} {Z : H} (hZ : Z ∈ (rng m (2 * n))ᗮ) (h0 : LeftMean.tm Z = 0) : Z = 0 := by
  have e : Even (2 * n) = True := eq_true (even_two_mul n)
  refine zero_of_far fun δ hδ G hG => ?_
  obtain ⟨F, h, hh, -, h1, h2⟩ := solve_closed m (((2 * n : ℕ) : ℝ) / 2) hδ (Lp.memLp G) hG
  have h3 : Dom m (((2 * n : ℕ) : ℝ) / 2) (Even (2 * n)) F fun p => G p - h p.1 := by rwa [e]
  have h4 := (Submodule.mem_orthogonal _ _).1 hZ _ (img_mem h3 h2)
  have hh' : MemLp (fun p : ℝ × ℝ => h p.1) 2 (volume.restrict strip) := by
    have h3 : MemLp (fun p : ℝ × ℝ => h p.1) 2 ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo 0 Real.pi))) := hh.comp_fst _
    rwa [← LeftMean.strip_prod] at h3
  have h5 : h1.img.toLp _ = G - √Real.pi • LeftMean.jm (hh.toLp _) := by
    rw [← fst_toLp hh hh', ← sub_eq_zero]
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_sub (h1.img.toLp _) (G - hh'.toLp _), Lp.coeFn_sub G (hh'.toLp _), h1.img.coeFn_toLp, hh'.coeFn_toLp,
      Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p a1 a2 a3 a4 a5
    rw [a1, a5, Pi.sub_apply, a2, Pi.sub_apply, a3, a4, sub_self]; rfl
  rw [show h3.img.toLp _ = _ from h5, inner_sub_left, inner_smul_left, LeftMean.inner_jm, h0, inner_zero_right, mul_zero, sub_zero] at h4
  exact h4

end PrescribedMean.LeftDense
