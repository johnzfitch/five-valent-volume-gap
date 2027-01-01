/-
"Which Wave at Zero?" (`masses.tex`), Theorem 1.2, last part: a zero mode is orthogonal to the wave at zero energy, in the limit, at a frequency that is not free.
-/
import ZeroWaves.WaveModeA
import ZeroWaves.WaveGood

namespace ZeroWaves.ModeB

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.Pair ZeroWaves.LeftC ZeroWaves.OvC ZeroWaves.ModeA
open scoped ContDiff

variable {E : End} {R : ℕ} {θ : ℝ → ℝ}

theorem sin_zero (P : Good.Ph E R θ) (hf : ¬E.Free R) : Real.sin (θ 0) = 0 := by
  have h := P.zero
  rw [Good.eps, ite_eq_right hf, Complex.ofReal_one, Complex.exp_eq_one_iff] at h
  obtain ⟨n, hn⟩ := h
  have h1 : θ 0 = n * Real.pi := by
    have h2 : (2 * Complex.I) * ((θ 0 : ℝ) : ℂ) = (2 * Complex.I) * ((n * Real.pi : ℝ) : ℂ) := by push_cast; linear_combination hn
    exact_mod_cast mul_left_cancel₀ (mul_ne_zero two_ne_zero Complex.I_ne_zero) h2
  rw [h1, Real.sin_int_mul_pi]

theorem root_le : √(2 / Real.pi) ≤ 1 := by
  refine (Real.sqrt_le_sqrt ((div_le_one Real.pi_pos).2 Real.two_le_pi)).trans (by simp)

/-- The bound with a cutoff, uniform in the energy. -/
theorem cut_bound (P : Good.Ph E R θ) (hR : E.Freq R) (hf : ¬E.Free R) {Z : Cyl E.rad} (hZ : Z ∈ zeroModes E.graph) (m : ℝ) :
    ∃ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ Y ≥ 1, ∀ χ, Cut χ Y (Y + 1) → (∀ y, |deriv χ y| ≤ m) → ∀ σ ∈ Icc (-1 : ℝ) 1, σ ≠ 0 →
      |∫ p in cyl E.rad, χ p.1 * Gs (pa E) R θ l0 σ p * Z p| ≤ e Y := by
  obtain ⟨C, -, -, n3, -⟩ := OvA.four P.good 1
  obtain ⟨V, hV0, hV⟩ := Uniq.pot_decay (E := E) (rad_pos one_pos)
  have hC := n3.nonneg
  have dθ : Differentiable ℝ θ := fun s => (P.good.hol.analyticAt s).differentiableAt
  have cdθ : ContinuousOn (deriv θ) (Icc (-1) 1) := fun s _ => (P.good.hol.analyticAt s).deriv.continuousAt.continuousWithinAt
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn cdθ
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0 m0)
  have lθ : ∀ σ ∈ Icc (-1 : ℝ) 1, |θ σ - θ 0| ≤ L * |σ| := fun σ hσ => by
    have := OvA.lip dθ hL m0 hσ; rwa [zero_sub, abs_neg] at this
  have hRp : (0 : ℝ) < R := by exact_mod_cast hR.1
  have s0 := sin_zero P hf
  refine ⟨fun Y => 2 * m * C * Real.exp (-(Y / 4)) * wt Z + V * (m * ((Y + 1) / R + L)) * Real.exp (-(Y / 2)) * wt Z, ?_, fun Y hY χ h hm σ hσ hne => ?_⟩
  · have t1 : Tendsto (fun Y : ℝ => Real.exp (-(Y / 4))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const (by norm_num))
    have t2 : Tendsto (fun Y : ℝ => Y / 2) atTop atTop := tendsto_id.atTop_div_const two_pos
    have t3 : Tendsto (fun Y : ℝ => Real.exp (-(Y / 2))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp t2
    have t4 : Tendsto (fun Y : ℝ => (Y / 2) ^ 1 * Real.exp (-(Y / 2))) atTop (𝓝 0) := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp t2
    have := (t1.const_mul (2 * m * C * wt Z)).add ((t4.const_mul (V * m * wt Z * (2 / R))).add (t3.const_mul (V * m * wt Z * (1 / R + L))))
    simp only [mul_zero, add_zero] at this
    refine this.congr fun Y => ?_
    ring
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have h1r : (1 : ℝ) ∈ E.rad := rad_pos one_pos
  have hm0 : 0 ≤ m := (abs_nonneg _).trans (hm 0)
  have hσ0 : 0 < |σ| := abs_pos.2 hne
  obtain ⟨f, u, p, r, c⟩ := exists_cutd (Close.cut_all P hR σ) h hYr
  have o1 : inner ℝ (σ • u + p) Z = 0 := (Submodule.mem_orthogonal _ _).1 hZ _ (Submodule.mem_map.2 ⟨_, c.graph, rfl⟩)
  rw [inner_add_left, real_inner_smul_left, inner_int c.hu (ae_eq_refl _), inner_int c.hp (ae_eq_refl _)] at o1
  let w : ℝ → ℝ := fun y => √(2 / Real.pi) * Real.sin (σ / R * y + θ σ)
  have hw : ContDiff ℝ ∞ w := by simp only [w]; fun_prop
  have hB : ∀ y ∈ Icc Y (Y + 1), |w y| ≤ |σ| * ((Y + 1) / R + L) := fun y hy => by
    simp only [w]
    have hx : Real.sin (σ / R * y + θ σ) = Real.sin (σ / R * y + (θ σ - θ 0)) * Real.cos (θ 0) := by
      rw [show σ / R * y + θ σ = (σ / R * y + (θ σ - θ 0)) + θ 0 by ring, Real.sin_add, s0, mul_zero, add_zero]
    rw [abs_mul, hx, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    have k1 : |Real.sin (σ / R * y + (θ σ - θ 0))| ≤ |σ| * ((Y + 1) / R + L) := by
      refine (Real.abs_sin_le_abs).trans ((abs_add_le _ _).trans ?_)
      have k2 : |σ / R * y| ≤ |σ| * ((Y + 1) / R) := by
        rw [abs_mul, abs_div, abs_of_pos hRp, abs_of_nonneg (by linarith [hy.1] : 0 ≤ y), div_mul_eq_mul_div, ← mul_div_assoc]
        gcongr; exact hy.2
      linarith [lθ σ hσ]
    have k3 := Real.abs_cos_le_one (θ 0)
    have k4 : 0 ≤ |σ| * ((Y + 1) / R + L) := by positivity
    calc _ ≤ 1 * ((|σ| * ((Y + 1) / R + L)) * 1) := mul_le_mul root_le (mul_le_mul k1 k3 (abs_nonneg _) k4) (by positivity) zero_le_one
      _ = _ := by ring
  have pr := profile hZ hR hV h hY hm hw hB
  -- the remainder
  have hθ0 : DifferentiableAt ℝ θ 0 := dθ 0
  let D : ℝ × ℝ → ℝ := fun x => dt (Fs (pa E) R θ l0 σ) x - dt (Fs 0 R θ l0 σ) x
  have eD : ∀ x : ℝ × ℝ, dt (Fs 0 R θ l0 σ) x = w x.1 * (Real.cos (R / 2 * x.2) * (R / 2)) := fun x => by
    rw [Fs0 R θ hθ0, (OvB.dfree R σ (θ σ) x).1]; simp only [w]; ring
  have z0 : ∀ x : ℝ × ℝ, 1 ≤ x.1 → dt (Fs (pa E) R θ l0 0) x - dt (Fs 0 R θ l0 0) x = 0 := fun x hx => by
    have e1 : dt (Fs (pa E) R θ l0 0) x = 0 := by
      rw [dt, show (fun t => Fs (pa E) R θ l0 0 (x.1, t)) = fun _ => 0 from funext fun t => (P.pure (rad_up h1r hx) t).2 hf, deriv_const]
    rw [e1, Fs0 R θ hθ0, (OvB.dfree R 0 (θ 0) x).1, zero_div, zero_mul, zero_add, s0]; ring
  have bD : ∀ x : ℝ × ℝ, 1 ≤ x.1 → |D x| ≤ C * Real.exp (-(3 / 4 * x.1)) * |σ| := fun x hx => by
    have := n3.ld 0 m0 σ hσ x hx
    rwa [z0 x hx, sub_zero, zero_sub, abs_neg] at this
  have zb : ∀ y, y ∉ Icc Y (Y + 1) → deriv χ y = 0 := fun y hy => by
    rcases le_total y Y with h1 | h1
    · exact h.d_one h1
    · exact h.d_zero (le_of_not_ge fun h2 => hy ⟨h1, h2⟩)
  have b2 : ∀ x ∈ cyl E.rad, |2 * (deriv χ x.1 * D x) * Z x| ≤ 2 * m * C * |σ| * Real.exp (-(Y / 4)) * wz Z x := fun x hx => by
    by_cases hb : x.1 ∈ Icc Y (Y + 1)
    · have hx1 : 1 ≤ x.1 := hY.trans hb.1
      rw [wz, ite_eq_left (by linarith : 0 < x.1), abs_mul, abs_mul, abs_mul, abs_two]
      have e3 : Real.exp (-(3 / 4 * x.1)) ≤ Real.exp (-(Y / 4)) * Real.exp (-(x.1 / 2)) := by rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hb.1])
      calc _ ≤ 2 * (m * (C * (Real.exp (-(Y / 4)) * Real.exp (-(x.1 / 2))) * |σ|)) * |Z x| := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul (hm _) ((bD x hx1).trans ?_) (abs_nonneg _) hm0) zero_le_two) (abs_nonneg _)
            gcongr
        _ = _ := by ring
    · rw [zb _ hb, zero_mul, mul_zero, zero_mul, abs_zero]
      exact mul_nonneg (by positivity) (wz_nonneg Z x)
  have rem := le_wt Z b2
  have cχ' := h.cont'
  have i0 : Integrable (fun x : ℝ × ℝ => 2 * deriv χ x.1 * dt (Fs (pa E) R θ l0 σ) x * Z x) (volume.restrict (cyl E.rad)) := integrable_mul c.hp (ae_eq_refl _)
  have i1 : Integrable (fun x : ℝ × ℝ => 2 * (deriv χ x.1 * w x.1 * (Real.cos (R / 2 * x.2) * (R / 2))) * Z x) (volume.restrict (cyl E.rad)) := by
    have cw := hw.continuous
    exact (Wall.memLp_box (c := Y) (d := Y + 1) (f := fun x : ℝ × ℝ => 2 * (deriv χ x.1 * w x.1 * (Real.cos (R / 2 * x.2) * (R / 2)))) hYr
      (Continuous.continuousOn (by fun_prop)) fun x _ hb => by rw [zb _ hb]; ring).integrable_mul (Lp.memLp Z)
  have e : ∫ x in cyl E.rad, 2 * (deriv χ x.1 * D x) * Z x = (∫ x in cyl E.rad, 2 * deriv χ x.1 * dt (Fs (pa E) R θ l0 σ) x * Z x) -
      ∫ x in cyl E.rad, 2 * (deriv χ x.1 * w x.1 * (Real.cos (R / 2 * x.2) * (R / 2))) * Z x := by
    rw [← integral_sub i0 i1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [D, eD]; ring
  have fin : |σ| * |∫ x in cyl E.rad, χ x.1 * Gs (pa E) R θ l0 σ x * Z x| ≤
      |σ| * (2 * m * C * Real.exp (-(Y / 4)) * wt Z + V * (m * ((Y + 1) / R + L)) * Real.exp (-(Y / 2)) * wt Z) := by
    rw [← abs_mul]
    have e2 : σ * ∫ x in cyl E.rad, χ x.1 * Gs (pa E) R θ l0 σ x * Z x = -((∫ x in cyl E.rad, 2 * (deriv χ x.1 * D x) * Z x) +
        ∫ x in cyl E.rad, 2 * (deriv χ x.1 * w x.1 * (Real.cos (R / 2 * x.2) * (R / 2))) * Z x) := by rw [e]; linarith
    rw [e2, abs_neg]
    refine (abs_add_le _ _).trans ((add_le_add rem pr).trans (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left fin hσ0

/-- **The mixed term.** -/
theorem cross (P : Good.Ph E R θ) (hR : E.Freq R) (hf : ¬E.Free R) {Z : Cyl E.rad} (hZ : Z ∈ zeroModes E.graph) :
    (∀ Y, IntegrableOn (fun p => Gs (pa E) R θ l0 0 p * Z p) (cyl (E.rad ∩ Iio Y))) ∧
      Tendsto (fun Y => ∫ p in cyl (E.rad ∩ Iio Y), Gs (pa E) R θ l0 0 p * Z p) atTop (𝓝 0) := by
  obtain ⟨ρ, m, r1, r2, r3, r4, r5⟩ := PrescribedMean.Right.exists_cut
  have hcut : ∀ Y : ℝ, Cut (fun y => ρ (y - Y)) Y (Y + 1) := fun Y => ⟨r1.comp (contDiff_id.sub contDiff_const), fun y hy => r2 _ (by linarith), fun y hy => r3 _ (by linarith)⟩
  have hm : ∀ Y y, |deriv (fun y => ρ (y - Y)) y| ≤ m := fun Y y => by rw [deriv_comp_sub_const]; exact r5 _
  obtain ⟨e, he, hb⟩ := cut_bound P hR hf hZ m
  obtain ⟨C, -, n2, -, -⟩ := OvA.four P.good 1
  have mJ : ∀ Y, MeasurableSet (cyl (E.rad ∩ Iio Y)) := fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
  have low : ∀ Y : ℝ, ∀ p : ℝ × ℝ, p.1 ≤ Y → ρ (p.1 - Y) = 1 := fun Y p hp => r2 _ (by linarith)
  have iU : ∀ Y ∈ E.rad, IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) * Gs (pa E) R θ l0 0 p * Z p) (cyl E.rad) := fun Y hYr => by
    obtain ⟨f, u, p, r, c⟩ := exists_cutd (Close.cut_all P hR 0) (hcut Y) hYr
    exact integrable_mul c.hu (ae_eq_refl _)
  -- the bound at zero energy
  have b0 : ∀ Y ≥ 1, |∫ p in cyl E.rad, ρ (p.1 - Y) * Gs (pa E) R θ l0 0 p * Z p| ≤ e Y := fun Y hY => by
    obtain ⟨f, u, p, r, c, t, fn, un, h1, h2, -, h4⟩ := Close.seq P hR (hcut Y) (rad_pos (by linarith)) 0
    rw [← inner_int c.hu (ae_eq_refl _)]
    refine le_of_tendsto (h4.inner (tendsto_const_nhds (x := Z))).abs ?_
    filter_upwards [h2.eventually (Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) one_pos)] with n hn
    obtain ⟨hne, pn, rn, cn⟩ := h1 n
    rw [inner_int cn.hu (ae_eq_refl _)]
    exact hb Y hY _ (hcut Y) (hm Y) (t n) hn hne
  refine ⟨fun Y => ?_, ?_⟩
  · have h1 : max Y 1 ∈ E.rad := rad_pos (by positivity)
    refine IntegrableOn.congr_fun ((iU _ h1).mono_set (prod_mono inter_subset_left le_rfl)) (fun p hp => ?_) (mJ Y)
    rw [low _ p (le_of_lt (lt_of_lt_of_le hp.1.2 (le_max_left _ _))), one_mul]
  have m0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by constructor <;> norm_num
  have hz : Tendsto (fun Y => e Y + (C + 1) * ∫ p in bnd Y, |Z p|) atTop (𝓝 0) := by simpa using he.add ((band_abs Z).const_mul (C + 1))
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [eventually_ge_atTop 1] with Y hY
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have s1 := split (rad_meas E) (Y := Y) rfl (fun y hy => rad_up hYr hy.1) (iU Y hYr) fun p hp => by rw [r3 _ (by linarith)]; ring
  have t1 : ∫ p in cyl (E.rad ∩ Iio Y), ρ (p.1 - Y) * Gs (pa E) R θ l0 0 p * Z p = ∫ p in cyl (E.rad ∩ Iio Y), Gs (pa E) R θ l0 0 p * Z p :=
    setIntegral_congr_fun (mJ Y) fun p hp => by rw [low Y p (le_of_lt hp.1.2), one_mul]
  rw [t1] at s1
  have b1 : |∫ p in bnd Y, ρ (p.1 - Y) * Gs (pa E) R θ l0 0 p * Z p| ≤ (C + 1) * ∫ p in bnd Y, |Z p| := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (f := fun p : ℝ × ℝ => ρ (p.1 - Y) * Gs (pa E) R θ l0 0 p * Z p) ((band_abs_int Z hYr).const_mul _) ((ae_restrict_iff' (bnd_meas Y)).2 (Eventually.of_forall fun p hp => ?_))
    have hp1 : 1 ≤ p.1 := hY.trans hp.1.1
    have k1 := n2.d 0 m0 p hp1
    have k2 : C * Real.exp (-(3 / 4 * p.1)) ≤ C := mul_le_of_le_one_right n2.nonneg (Real.exp_le_one_iff.2 (by linarith))
    have k3 : |Gs 0 R θ l0 0 p| ≤ 1 := by
      rw [Gs0 R θ (P.good.hol.analyticAt 0).differentiableAt]
      simp only [freeWave]
      rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      calc _ ≤ (1 : ℝ) * (1 * 1) := mul_le_mul (Real.abs_cos_le_one _) (mul_le_mul root_le (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one) (by positivity) zero_le_one
        _ = 1 := by norm_num
    have k4 : |Gs (pa E) R θ l0 0 p| ≤ C + 1 := by
      have := abs_add_le (Gs (pa E) R θ l0 0 p - Gs 0 R θ l0 0 p) (Gs 0 R θ l0 0 p)
      rw [sub_add_cancel] at this; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    calc _ ≤ 1 * (C + 1) := mul_le_mul (r4 _) k4 (abs_nonneg _) zero_le_one
      _ = _ := one_mul _
  rw [Real.norm_eq_abs]
  have b2 := b0 Y hY
  rw [s1] at b2
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end ZeroWaves.ModeB
