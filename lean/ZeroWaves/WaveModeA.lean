/-
"Which Wave at Zero?" (`masses.tex`), Section 4: the coefficient of a zero mode at an angular frequency decays at `y = ∞`.
-/
import ZeroWaves.WaveOvD

namespace ZeroWaves.ModeA

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.LeftC ZeroWaves.Wall ZeroWaves.OvC
open scoped ContDiff

variable {E : End} (Z : Cyl E.rad)

/-- The weighted zero mode. -/
noncomputable def wz (p : ℝ × ℝ) : ℝ := if 0 < p.1 then Real.exp (-(p.1 / 2)) * |Z p| else 0

theorem wz_nonneg (p : ℝ × ℝ) : 0 ≤ wz Z p := by unfold wz; split_ifs <;> positivity

theorem strip_sub : cyl (Ioi 0) ⊆ cyl E.rad := prod_mono (fun _ hy => rad_pos hy) le_rfl

theorem sq_int : Integrable (fun p => Z p ^ 2) (volume.restrict (cyl E.rad)) := (Lp.memLp Z).integrable_sq

theorem norm_sq : ∫ p in cyl E.rad, Z p ^ 2 = ‖Z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Pair.inner_int (ae_eq_refl _) (ae_eq_refl _)]
  exact integral_congr_ae (Eventually.of_forall fun p => by simp only; ring)

theorem wz_int : IntegrableOn (wz Z) (cyl E.rad) := by
  have mP : MeasurableSet (cyl (Ioi 0)) := measurableSet_Ioi.prod measurableSet_Ioo
  have h1 : IntegrableOn (fun p : ℝ × ℝ => Real.exp (-p.1)) (cyl (Ioi 0)) := by
    have a1 : Integrable (fun y : ℝ => Real.exp (-y)) (volume.restrict (Ioi 0)) := integrableOn_exp_neg_Ioi 0
    have a2 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Ioo 0 Real.pi)) := by
      have : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Ioo 0 Real.pi) := integrableOn_const (by simp) (by simp)
      exact this
    have := a1.mul_prod a2
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at this
    simpa [IntegrableOn, cyl] using this
  have h2 : IntegrableOn (fun p => Real.exp (-(p.1 / 2)) * |Z p|) (cyl (Ioi 0)) := by
    refine Integrable.mono' ((h1.add ((sq_int Z).mono_measure (Measure.restrict_mono strip_sub le_rfl))).const_mul (1 / 2)) ?_ (Eventually.of_forall fun p => ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (((Lp.aestronglyMeasurable Z).mono_measure (Measure.restrict_mono strip_sub le_rfl)).norm)
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have e : Real.exp (-p.1) = Real.exp (-(p.1 / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      simp only [Pi.add_apply]
      rw [e, ← sq_abs (Z p)]; linarith [sq_nonneg (Real.exp (-(p.1 / 2)) - |Z p|)]
  have h3 : IntegrableOn (wz Z) (cyl (Ioi 0)) := h2.congr_fun (fun p hp => by exact (ite_eq_left (show 0 < p.1 from hp.1)).symm) mP
  exact h3.of_forall_sdiff_eq_zero (CutW.meas E) fun p hp => by
    exact ite_eq_right fun h => hp.2 ⟨h, hp.1.2⟩

/-- The total of the weighted zero mode. -/
noncomputable def wt : ℝ := ∫ p in cyl E.rad, wz Z p

theorem wt_nonneg : 0 ≤ wt Z := integral_nonneg fun _ => wz_nonneg Z _

theorem le_wt {f : ℝ × ℝ → ℝ} {K : ℝ} (h : ∀ p ∈ cyl E.rad, |f p| ≤ K * wz Z p) : |∫ p in cyl E.rad, f p| ≤ K * wt Z := by
  rw [wt, ← integral_const_mul]
  exact norm_integral_le_of_norm_le (f := f) ((wz_int Z).const_mul K) ((ae_restrict_iff' (CutW.meas E)).2 (Eventually.of_forall fun p hp => by rw [Real.norm_eq_abs]; exact h p hp))

theorem below : Tendsto (fun Y => ∫ p in cyl (E.rad ∩ Iio Y), Z p ^ 2) atTop (𝓝 (‖Z‖ ^ 2)) := by
  have hU : ⋃ Y : ℝ, cyl (E.rad ∩ Iio Y) = cyl E.rad := by
    ext p; simp only [mem_iUnion]
    exact ⟨fun ⟨Y, h⟩ => ⟨h.1.1, h.2⟩, fun h => ⟨p.1 + 1, ⟨h.1, by simp⟩, h.2⟩⟩
  have := tendsto_setIntegral_of_monotone (μ := volume) (f := fun p => Z p ^ 2) (s := fun Y : ℝ => cyl (E.rad ∩ Iio Y))
    (fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo) (fun a b hab => prod_mono (inter_subset_inter_right _ (Iio_subset_Iio hab)) le_rfl) (by rw [hU]; exact sq_int Z)
  rwa [hU, norm_sq] at this

theorem band_abs_int {Y : ℝ} (hY : Y ∈ E.rad) : IntegrableOn (fun p => |Z p|) (bnd Y) := by
  have hs : bnd Y ⊆ cyl E.rad := prod_mono (fun _ hy => rad_up hY hy.1) le_rfl
  have : IsFiniteMeasure (volume.restrict (bnd Y)) := ⟨by rw [Measure.restrict_apply_univ, bnd_vol]; exact ENNReal.ofReal_lt_top⟩
  exact (((Lp.memLp Z).mono_measure (Measure.restrict_mono hs le_rfl)).integrable (by norm_num)).abs

/-- The band integrals of `|Z|` tend to zero. -/
theorem band_abs : Tendsto (fun Y => ∫ p in bnd Y, |Z p|) atTop (𝓝 0) := by
  have h1 : Tendsto (fun Y => ∫ p in bnd Y, Z p ^ 2) atTop (𝓝 0) := by
    have h2 := ((below Z).comp (tendsto_atTop_add_const_right atTop 1 tendsto_id)).sub (below Z)
    rw [sub_self] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with Y hY
    have hd : Disjoint (cyl (E.rad ∩ Iio Y)) (bnd Y) := disjoint_left.2 fun p h1 h2 => absurd h1.1.2 (not_lt.2 h2.1.1)
    have hu : cyl (E.rad ∩ Iio (Y + 1)) = cyl (E.rad ∩ Iio Y) ∪ bnd Y := by
      ext p; constructor
      · intro h
        rcases lt_or_ge p.1 Y with h3 | h3
        · exact Or.inl ⟨⟨h.1.1, h3⟩, h.2⟩
        · exact Or.inr ⟨⟨h3, h.1.2⟩, h.2⟩
      · rintro (h | h)
        · exact ⟨⟨h.1.1, lt_trans h.1.2 (lt_add_one Y)⟩, h.2⟩
        · exact ⟨⟨rad_pos (hY.trans_le h.1.1), h.1.2⟩, h.2⟩
    have hs1 : cyl (E.rad ∩ Iio Y) ⊆ cyl E.rad := prod_mono inter_subset_left le_rfl
    have hs2 : bnd Y ⊆ cyl E.rad := prod_mono (fun _ hy => rad_pos (hY.trans_le hy.1)) le_rfl
    have i : IntegrableOn (fun p => Z p ^ 2) (cyl E.rad) := sq_int Z
    show (∫ p in cyl (E.rad ∩ Iio (Y + 1)), Z p ^ 2) - _ = _
    rw [hu, setIntegral_union hd (bnd_meas Y) (i.mono_set hs1) (i.mono_set hs2)]; ring
  have hp := Real.pi_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := ε / (Real.pi + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  filter_upwards [h1.eventually (gt_mem_nhds (show 0 < δ ^ 2 by positivity)), eventually_gt_atTop 0] with Y hY hY0
  have hYr : Y ∈ E.rad := rad_pos hY0
  have hs2 : bnd Y ⊆ cyl E.rad := prod_mono (fun _ hy => rad_up hYr hy.1) le_rfl
  have i2 : IntegrableOn (fun p => Z p ^ 2) (bnd Y) := IntegrableOn.mono_set (sq_int Z) hs2
  have ic : IntegrableOn (fun _ : ℝ × ℝ => δ / 2) (bnd Y) := integrableOn_const (by rw [bnd_vol]; exact ENNReal.ofReal_ne_top) (by simp)
  have h2 : ∫ p in bnd Y, |Z p| ≤ ∫ p in bnd Y, (δ / 2 + 1 / (2 * δ) * Z p ^ 2) := by
    refine setIntegral_mono_on (band_abs_int Z hYr) (ic.add (i2.const_mul _)) (bnd_meas Y) fun p _ => ?_
    have h3 : δ / 2 + 1 / (2 * δ) * Z p ^ 2 - |Z p| = (|Z p| - δ) ^ 2 / (2 * δ) := by rw [← sq_abs (Z p)]; field_simp; ring
    have h4 : 0 ≤ (|Z p| - δ) ^ 2 / (2 * δ) := by positivity
    linarith
  have hv : (volume : Measure (ℝ × ℝ)).real (bnd Y) = Real.pi := by rw [Measure.real, bnd_vol, ENNReal.toReal_ofReal hp.le]
  rw [integral_add ic (i2.const_mul _), integral_const_mul, setIntegral_const, hv, smul_eq_mul] at h2
  have h5 : 1 / (2 * δ) * ∫ p in bnd Y, Z p ^ 2 < δ / 2 := by
    rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => abs_nonneg _)]
  have h6 : δ * (Real.pi + 1) = ε := by rw [hδ]; field_simp
  nlinarith

variable {Z}

/-- **The test of a zero mode** with `ψ(y) sin (r t)`: for a profile `w` on the band. -/
theorem profile (hZ : Z ∈ zeroModes E.graph) {R : ℕ} (hR : E.Freq R) {C : ℝ} (hC : ∀ y ≥ 1, ∀ t : ℝ, |E.pot (y, t)| ≤ C * Real.exp (-y)) {χ : ℝ → ℝ} {Y m : ℝ}
    (h : Cut χ Y (Y + 1)) (hY : 1 ≤ Y) (hm : ∀ y, |deriv χ y| ≤ m) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) {B : ℝ} (hB : ∀ y ∈ Icc Y (Y + 1), |w y| ≤ B) :
    |∫ p in cyl E.rad, 2 * (deriv χ p.1 * w p.1 * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p| ≤ C * (m * B) * Real.exp (-(Y / 2)) * wt Z := by
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB Y ⟨le_rfl, by linarith⟩)
  have hC0 : 0 ≤ C := by
    have := (abs_nonneg _).trans (hC 1 le_rfl 0)
    exact nonneg_of_mul_nonneg_left this (Real.exp_pos _)
  have hs1 : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 h.smooth).2
  have hsw : ContDiff ℝ ∞ fun y => deriv χ y * w y := hs1.mul hw
  let ψ : ℝ → ℝ := fun y => ∫ s in Y..y, deriv χ s * w s
  have dψ : ∀ y, HasDerivAt ψ (deriv χ y * w y) y := fun y => (hsw.continuous.integral_hasStrictDerivAt Y y).hasDerivAt
  have sψ : ContDiff ℝ ∞ ψ := contDiff_infty_iff_deriv.2 ⟨fun y => (dψ y).differentiableAt, by rw [show deriv ψ = _ from funext fun y => (dψ y).deriv]; exact hsw⟩
  have z1 : ∀ y ≤ Y, ψ y = 0 := fun y hy => by
    show ∫ s in Y..y, deriv χ s * w s = 0
    rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_, intervalIntegral.integral_zero]
    rw [uIcc_of_ge hy] at hs
    simp only [h.d_one hs.2, zero_mul]
  have bψ1 : ∀ y ∈ Icc Y (Y + 1), |ψ y| ≤ m * B := fun y hy => by
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := Y) (b := y) (f := fun s => deriv χ s * w s) (C := m * B) fun s hs => by
      rw [uIoc_of_le hy.1] at hs
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hm s) (hB s ⟨hs.1.le, hs.2.trans hy.2⟩) (abs_nonneg _) hm0
    refine this.trans (mul_le_of_le_one_right (by positivity) ?_)
    rw [abs_of_nonneg (by linarith [hy.1])]; linarith [hy.2]
  have bψ2 : ∀ y, Y + 1 ≤ y → ψ y = ψ (Y + 1) := fun y hy => by
    have e := intervalIntegral.integral_add_adjacent_intervals (hsw.continuous.intervalIntegrable (μ := volume) Y (Y + 1)) (hsw.continuous.intervalIntegrable (Y + 1) y)
    have e2 : ∫ s in (Y + 1)..y, deriv χ s * w s = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => 0) fun s hs => ?_, intervalIntegral.integral_zero]
      rw [uIcc_of_le hy] at hs
      simp only [h.d_zero hs.1, zero_mul]
    show ∫ s in Y..y, deriv χ s * w s = ∫ s in Y..(Y + 1), deriv χ s * w s
    linarith
  have bψ : ∀ y, |ψ y| ≤ m * B := fun y => by
    rcases le_total y Y with h1 | h1
    · rw [z1 y h1, abs_zero]; positivity
    rcases le_total y (Y + 1) with h2 | h2
    · exact bψ1 y ⟨h1, h2⟩
    · rw [bψ2 y h2]; exact bψ1 _ ⟨by linarith, le_rfl⟩
  obtain ⟨ρ, m₀, r1, r2, r3, r4, r5⟩ := PrescribedMean.Right.exists_cut
  let a : ℝ → ℝ := fun t => Real.sin (R / 2 * t)
  have ha : ContDiff ℝ ∞ a := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have da : ∀ t, deriv a t = Real.cos (R / 2 * t) * (R / 2) := fun t => by
    have : HasDerivAt (fun t : ℝ => (R : ℝ) / 2 * t) (R / 2) t := by simpa using (hasDerivAt_id t).const_mul ((R : ℝ) / 2)
    exact this.sin.deriv
  -- for every distant cutoff
  have main : ∀ N, Y + 1 ≤ N → |∫ p in cyl E.rad, 2 * (deriv χ p.1 * w p.1 * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p| ≤
      C * (m * B) * Real.exp (-(Y / 2)) * wt Z + 2 * (m * B) * |m₀| * (R / 2) * ∫ p in bnd N, |Z p| := by
    intro N hN
    have hNr : N ∈ E.rad := rad_pos (by linarith)
    let ζ : ℝ → ℝ := fun y => ρ (y - N)
    have dζ : ∀ y, HasDerivAt ζ (deriv ρ (y - N)) y := fun y => by
      have h1 := ((r1.differentiable (by simp) (y - N)).hasDerivAt.comp y ((hasDerivAt_id y).sub_const N))
      exact h1.congr_deriv (mul_one _)
    have hρ0 : ∀ y, y ∉ Ico N (N + 1) → deriv ρ (y - N) = 0 := fun y hy => by
      have hc : Cut ρ 0 1 := ⟨r1, r2, r3⟩
      rcases lt_or_ge y N with h1 | h1
      · exact hc.d_one (by linarith)
      · exact hc.d_zero (by by_contra h2; exact hy ⟨h1, by linarith⟩)
    let η : ℝ → ℝ := fun y => ψ y * ζ y
    have dη : ∀ y, deriv η y = deriv χ y * w y + ψ y * deriv ρ (y - N) := fun y => by
      rw [show deriv η y = _ from ((dψ y).mul (dζ y)).deriv]
      congr 1
      rcases le_total y (Y + 1) with h1 | h1
      · rw [show ζ y = 1 from r2 _ (by linarith), mul_one]
      · rw [h.d_zero h1, zero_mul, zero_mul]
    have T : Tst E η Y (N + 1) := ⟨sψ.mul (r1.comp (contDiff_id.sub contDiff_const)), by linarith, hYr, fun y hy => by
      rcases le_or_gt y Y with h1 | h1
      · simp only [η, z1 y h1, zero_mul]
      · simp only [η]; rw [show ζ y = 0 from r3 _ (by by_contra h2; exact hy ⟨h1, by linarith⟩), mul_zero]⟩
    obtain ⟨x, y, hx, hy⟩ := vec T ha
    have hmem := mem_graph T ha (by simp [a]) (fun hc => by
      obtain ⟨k, hk⟩ := hR.2.2 hc
      show Real.sin (R / 2 * Real.pi) = 0
      rw [show (R : ℝ) / 2 * Real.pi = k * Real.pi by rw [hk]; push_cast; ring, Real.sin_nat_mul_pi]) (x := (x, y)) hx hy
    have h0 : inner ℝ y Z = 0 := (Submodule.mem_orthogonal _ _).1 hZ y (Submodule.mem_map.2 ⟨_, hmem, rfl⟩)
    have hyi : Integrable (fun p => endOp E.pot (fun p => η p.1 * a p.2) p * Z p) (volume.restrict (cyl E.rad)) := Pair.integrable_mul hy (ae_eq_refl _)
    rw [Pair.inner_int hy (ae_eq_refl _)] at h0
    -- the second and the third term
    let f2 : ℝ × ℝ → ℝ := fun p => 2 * (ψ p.1 * deriv ρ (p.1 - N) * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p
    let f3 : ℝ × ℝ → ℝ := fun p => E.pot p * (η p.1 * a p.2) * Z p
    have mem := ae_restrict_mem (μ := volume) (CutW.meas E)
    have mZ := Lp.aestronglyMeasurable Z
    have cρ' : Continuous (deriv ρ) := r1.continuous_deriv (by simp)
    have cψ := sψ.continuous
    have cη := T.smooth.continuous
    have ca := ha.continuous
    have hE0 : ∀ p ∈ cyl E.rad, endOp E.pot (fun p => η p.1 * a p.2) p * Z p = 2 * (deriv χ p.1 * w p.1 * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p + f2 p + f3 p := fun p hp => by
      rw [op_tst T ha hp, dη, da]; simp only [f2, f3]; ring
    have b3 : ∀ p ∈ cyl E.rad, |f3 p| ≤ C * (m * B) * Real.exp (-(Y / 2)) * wz Z p := fun p hp => by
      rcases le_or_gt p.1 Y with h1 | h1
      · simp only [f3, η, z1 _ h1, zero_mul, mul_zero, abs_zero]
        exact mul_nonneg (by positivity) (wz_nonneg Z p)
      · have hp1 : 1 ≤ p.1 := by linarith
        rw [wz, ite_eq_left (by linarith : 0 < p.1)]
        have e1 := hC p.1 hp1 p.2
        have e2 : |η p.1 * a p.2| ≤ m * B := by
          simp only [η]; rw [abs_mul, abs_mul]
          have k1 := bψ p.1
          have k2 : |ζ p.1| ≤ 1 := r4 _
          have k3 : |a p.2| ≤ 1 := Real.abs_sin_le_one _
          calc _ ≤ (m * B) * 1 * 1 := mul_le_mul (mul_le_mul k1 k2 (abs_nonneg _) (by positivity)) k3 (abs_nonneg _) (by positivity)
            _ = _ := by ring
        have e3 : Real.exp (-p.1) ≤ Real.exp (-(Y / 2)) * Real.exp (-(p.1 / 2)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
        simp only [f3]
        rw [abs_mul, abs_mul]
        calc _ ≤ (C * (Real.exp (-(Y / 2)) * Real.exp (-(p.1 / 2)))) * (m * B) * |Z p| := by
              refine mul_le_mul_of_nonneg_right (mul_le_mul (e1.trans (mul_le_mul_of_nonneg_left e3 hC0)) e2 (abs_nonneg _) (by positivity)) (abs_nonneg _)
          _ = _ := by ring
    have i3 : IntegrableOn f3 (cyl E.rad) := by
      refine Integrable.mono' ((wz_int Z).const_mul (C * (m * B) * Real.exp (-(Y / 2)))) ?_ ((ae_restrict_iff' (CutW.meas E)).2 (Eventually.of_forall b3))
      exact ((((pot_cont E).mono (prod_mono le_rfl Ioo_subset_Icc_self)).aestronglyMeasurable (CutW.meas E)).mul (Continuous.aestronglyMeasurable (by fun_prop))).mul mZ
    have hsN : bnd N ⊆ cyl E.rad := prod_mono (fun _ hy => rad_up hNr hy.1) le_rfl
    have z2 : ∀ p : ℝ × ℝ, p.1 ∉ Ico N (N + 1) → f2 p = 0 := fun p hp => by simp only [f2, hρ0 _ hp]; ring
    have b2 : ∀ p ∈ bnd N, |f2 p| ≤ 2 * (m * B) * |m₀| * (R / 2) * |Z p| := fun p _ => by
      simp only [f2]
      rw [abs_mul, abs_mul, abs_two, abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ R / 2)]
      have k1 := bψ p.1
      have k2 : |deriv ρ (p.1 - N)| ≤ |m₀| := (r5 _).trans (le_abs_self _)
      have k3 := Real.abs_cos_le_one (R / 2 * p.2)
      calc _ ≤ 2 * ((m * B) * |m₀| * (1 * (R / 2))) * |Z p| := by gcongr
        _ = _ := by ring
    have i2' : IntegrableOn f2 (bnd N) := by
      refine Integrable.mono' ((band_abs_int Z hNr).const_mul (2 * (m * B) * |m₀| * (R / 2))) ?_ ((ae_restrict_iff' (bnd_meas N)).2 (Eventually.of_forall b2))
      exact (Continuous.aestronglyMeasurable (by fun_prop)).mul (mZ.mono_measure (Measure.restrict_mono hsN le_rfl))
    have i2 : IntegrableOn f2 (cyl E.rad) := i2'.of_forall_sdiff_eq_zero (CutW.meas E) fun p hp => z2 p fun h1 => hp.2 ⟨h1, hp.1.2⟩
    have e4 := setIntegral_congr_fun (μ := volume) (CutW.meas E) hE0
    have i1 : IntegrableOn (fun p => 2 * (deriv χ p.1 * w p.1 * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p) (cyl E.rad) := by
      refine (((IntegrableOn.congr_fun hyi hE0 (CutW.meas E)).sub i3).sub i2).congr (Eventually.of_forall fun p => ?_)
      simp only [Pi.sub_apply]; ring
    rw [h0] at e4
    have e5 : ∫ p in cyl E.rad, (2 * (deriv χ p.1 * w p.1 * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p + f2 p + f3 p) =
        (∫ p in cyl E.rad, 2 * (deriv χ p.1 * w p.1 * (Real.cos (R / 2 * p.2) * (R / 2))) * Z p) + (∫ p in cyl E.rad, f2 p) + ∫ p in cyl E.rad, f3 p := by
      exact (integral_add (i1.add i2) i3).trans (congrArg (· + _) (integral_add i1 i2))
    rw [e5] at e4
    have g3 := le_wt Z b3
    have g2 : |∫ p in cyl E.rad, f2 p| ≤ 2 * (m * B) * |m₀| * (R / 2) * ∫ p in bnd N, |Z p| := by
      rw [to_bnd (rad_meas E) (fun _ hy => rad_up hNr hy.1) z2, ← integral_const_mul]
      exact norm_integral_le_of_norm_le (f := f2) ((band_abs_int Z hNr).const_mul _) ((ae_restrict_iff' (bnd_meas N)).2 (Eventually.of_forall b2))
    rw [abs_le] at g2 g3 ⊢
    constructor <;> linarith [g2.1, g2.2, g3.1, g3.2]
  have hl := ((band_abs Z).const_mul (2 * (m * B) * |m₀| * (R / 2))).const_add (C * (m * B) * Real.exp (-(Y / 2)) * wt Z)
  rw [mul_zero, add_zero] at hl
  exact ge_of_tendsto hl (by filter_upwards [eventually_ge_atTop (Y + 1)] with N hN using main N hN)

end ZeroWaves.ModeA
