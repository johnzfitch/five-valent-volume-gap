/-
"Which Wave at Zero?" (`masses.tex`), Section 3: equal energies, and the overlaps through `Y`.
-/
import ZeroWaves.WaveOvC

namespace ZeroWaves.OvC

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.Ser ZeroWaves.Pair ZeroWaves.LeftC ZeroWaves.OvB
open scoped ContDiff

variable {E : End} {R L : ℕ} {θ θ' : ℝ → ℝ} {χ : ℝ → ℝ} {Y M : ℝ}

/-- The limit is continuous along the diagonal. -/
theorem lm_tendsto (hθ : Differentiable ℝ θ) (hs : R = L → θ = θ') (s : ℝ) {t : ℕ → ℝ} (h1 : ∀ n, t n ≠ s) (h2 : Tendsto t atTop (𝓝 s)) :
    Tendsto (fun n => lm R L θ θ' s (t n)) atTop (𝓝 (lm R L θ θ' s s)) := by
  by_cases hRL : R = L
  · obtain rfl := hs hRL
    have d : HasDerivAt (fun x => Real.sin (θ s - θ x)) (-deriv θ s) s := by
      have := ((hasDerivAt_const s (θ s)).sub (hθ s).hasDerivAt).sin
      refine this.congr_deriv ?_
      simp
    have h3 := (d.tendsto_slope.comp (tendsto_nhdsWithin_iff.2 ⟨h2, Eventually.of_forall h1⟩)).const_mul (-(R : ℝ))
    have e1 : lm R L θ θ s s = -(R : ℝ) * -deriv θ s := by simp only [lm, hRL, ite_true]; ring
    rw [e1]
    refine h3.congr fun n => ?_
    simp only [Function.comp_apply, slope_def_field, lm, hRL, ite_true]
    rw [ite_eq_right (h1 n).symm, sub_self, Real.sin_zero, sub_zero]
    have a1 : t n - s ≠ 0 := sub_ne_zero.2 (h1 n)
    have a2 : s - t n ≠ 0 := sub_ne_zero.2 (h1 n).symm
    field_simp; ring
  · simp only [lm, hRL, ite_false]; exact tendsto_const_nhds

/-- All energies. -/
theorem ov_all (P : Good.Ph E R θ) (P' : Good.Ph E L θ') (hR : E.Freq R) (hL : E.Freq L) (hs : R = L → θ = θ') {S C : ℝ}
    (hC : ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 →
      |(ub E R L θ θ' σ τ p - fb R L σ τ (θ σ) (θ' τ) p) - (ub E R L θ θ' σ σ p - fb R L σ σ (θ σ) (θ' σ) p)| ≤ C * Real.exp (-(p.1 / 2)) * |σ - τ|)
    (h : Cut χ Y (Y + 1)) (hY : 1 ≤ Y) (hM : ∀ y, |2 * χ y * deriv χ y| ≤ M) {σ τ : ℝ} (hσ : σ ∈ Ioo (-S) S) (hτ : τ ∈ Icc (-S) S) :
    |ov E R L θ θ' χ Y σ τ - lm R L θ θ' σ τ| ≤ M * (C * Real.exp (-(Y / 2))) * Real.pi := by
  by_cases hne : σ = τ
  swap
  · exact ov_ne P P' hR hL hs hC h hY hM (Ioo_subset_Icc_self hσ) hτ hne
  subst hne
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have pc : Even R ↔ Even L := hR.2.trans hL.2.symm
  obtain ⟨f, u, p, r, c1⟩ := exists_cutd (Close.cut_all P hR σ) h hYr
  obtain ⟨f', u', p', r', c2, t, fn, un, h1, h2, h3, h4⟩ := Close.seq P' hL h hYr σ
  have dθ : Differentiable ℝ θ := fun s => (P.good.hol.analyticAt s).differentiableAt
  have dθ' : Differentiable ℝ θ' := fun s => (P'.good.hol.analyticAt s).differentiableAt
  have a1 : Tendsto (fun n => inner ℝ f (fn n) + inner ℝ u (un n)) atTop (𝓝 (inner ℝ f f' + inner ℝ u u')) := (tendsto_const_nhds.inner h3).add (tendsto_const_nhds.inner h4)
  have a2 := ((J_cont hR.1 pc h (by linarith) σ (θ σ) dθ'.continuous).tendsto σ).comp h2
  have a3 : Tendsto (fun n => ov E R L θ θ' χ Y σ (t n)) atTop (𝓝 (ov E R L θ θ' χ Y σ σ)) := by
    rw [ov, ← (inner_ud c1 c2).2]
    refine (a1.sub a2).congr fun n => ?_
    obtain ⟨-, pn, rn, c3⟩ := h1 n
    rw [(inner_ud c1 c3).2]; rfl
  refine le_of_tendsto (a3.sub (lm_tendsto dθ hs σ (fun n => (h1 n).1) h2)).abs ?_
  filter_upwards [h2.eventually (Icc_mem_nhds hσ.1 hσ.2)] with n hn
  exact ov_ne P P' hR hL hs hC h hY hM (Ioo_subset_Icc_self hσ) hn (h1 n).1.symm

/-- **Theorem 1.1**, second part, for the constructed waves. -/
theorem overlap (P : Good.Ph E R θ) (P' : Good.Ph E L θ') (hR : E.Freq R) (hL : E.Freq L) (hs : R = L → θ = θ') (σ τ : ℝ) :
    (∀ Y, IntegrableOn (ud E R L θ θ' σ τ) (cyl (E.rad ∩ Iio Y))) ∧
      Tendsto (fun Y => (∫ p in cyl (E.rad ∩ Iio Y), ud E R L θ θ' σ τ p) - ∫ p in cyl (Ioo 0 Y), fd R L σ τ (θ σ) (θ' τ) p) atTop (𝓝 (lm R L θ θ' σ τ)) := by
  obtain ⟨ρ, m, r1, r2, r3, r4, r5⟩ := PrescribedMean.Right.exists_cut
  have hcut : ∀ Y : ℝ, Cut (fun y => ρ (y - Y)) Y (Y + 1) := fun Y => ⟨r1.comp (contDiff_id.sub contDiff_const), fun y hy => r2 _ (by linarith), fun y hy => r3 _ (by linarith)⟩
  have iU : ∀ Y ∈ E.rad, IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p) (cyl E.rad) := fun Y hYr => by
    obtain ⟨f, u, p, r, c1⟩ := exists_cutd (Close.cut_all P hR σ) (hcut Y) hYr
    obtain ⟨f', u', p', r', c2⟩ := exists_cutd (Close.cut_all P' hL τ) (hcut Y) hYr
    exact (inner_ud c1 c2).1
  have low : ∀ Y : ℝ, ∀ p : ℝ × ℝ, p.1 ≤ Y → ρ (p.1 - Y) ^ 2 = 1 := fun Y p hp => by rw [r2 _ (by linarith), one_pow]
  have mJ : ∀ Y, MeasurableSet (cyl (E.rad ∩ Iio Y)) := fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
  refine ⟨fun Y => ?_, ?_⟩
  · have h1 : max Y 1 ∈ E.rad := rad_pos (by positivity)
    refine ((iU _ h1).mono_set (prod_mono inter_subset_left le_rfl)).congr_fun (fun p hp => ?_) (mJ Y)
    simp only
    rw [low _ p (le_of_lt (lt_of_lt_of_le hp.1.2 (le_max_left _ _))), one_mul]
  set S := |σ| + |τ| + 1 with hS
  have mσ : σ ∈ Ioo (-S) S := ⟨by linarith [neg_abs_le σ, abs_nonneg τ], by linarith [le_abs_self σ, abs_nonneg τ]⟩
  have mτ : τ ∈ Icc (-S) S := ⟨by linarith [neg_abs_le τ, abs_nonneg σ], by linarith [le_abs_self τ, abs_nonneg σ]⟩
  obtain ⟨C, hC, hd⟩ := OvA.dens P.good P'.good S
  have hub : ∀ σ ∈ Icc (-S) S, ∀ τ ∈ Icc (-S) S, ∀ p : ℝ × ℝ, 1 ≤ p.1 →
      |(ub E R L θ θ' σ τ p - fb R L σ τ (θ σ) (θ' τ) p) - (ub E R L θ θ' σ σ p - fb R L σ σ (θ σ) (θ' σ) p)| ≤ C * Real.exp (-(p.1 / 2)) * |σ - τ| := fun σ hσ τ hτ p hp => by
    have := (hd σ hσ τ hτ p hp).2
    rwa [(fd_eq P.good P'.good σ τ p).2, (fd_eq P.good P'.good σ σ p).2] at this
  have hm : ∀ Y y, |2 * ρ (y - Y) * deriv (fun y => ρ (y - Y)) y| ≤ 2 * |m| := fun Y y => by
    rw [deriv_comp_sub_const, abs_mul, abs_mul, abs_two]
    have h1 := r4 (y - Y)
    have h2 := (r5 (y - Y)).trans (le_abs_self m)
    have := mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hz : Tendsto (fun Y : ℝ => (2 * |m| * C * Real.pi + C * Real.pi) * Real.exp (-(Y / 2))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun Y : ℝ => Real.exp (-(Y / 2))) atTop (𝓝 0) := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_div_const two_pos)
    simpa using h1.const_mul (2 * |m| * C * Real.pi + C * Real.pi)
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hz
  filter_upwards [eventually_ge_atTop 1] with Y hY
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have cρ : Continuous fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 := by have := r1.continuous; fun_prop
  have zz : ∀ g : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, Y + 1 ≤ p.1 → ρ (p.1 - Y) ^ 2 * g p = 0 := fun g p hp => by rw [r3 _ (by linarith)]; ring
  have iV : IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * fd R L σ τ (θ σ) (θ' τ) p) (cyl (Ioo 0 (Y + 1))) :=
    ((cρ.mul (fd_cont ..)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have s1 := split (rad_meas E) (Y := Y) rfl (fun y hy => rad_up hYr hy.1) (iU Y hYr) (zz _)
  have s2 := split measurableSet_Ioo (Y := Y) (J := Ioo 0 Y) (by ext y; constructor; exacts [fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩])
    (fun y hy => ⟨by linarith [hy.1], hy.2⟩) iV (zz _)
  have t1 : ∫ p in cyl (E.rad ∩ Iio Y), ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p = ∫ p in cyl (E.rad ∩ Iio Y), ud E R L θ θ' σ τ p :=
    setIntegral_congr_fun (mJ Y) fun p hp => by rw [low Y p (le_of_lt hp.1.2), one_mul]
  have t2 : ∫ p in cyl (Ioo 0 Y), ρ (p.1 - Y) ^ 2 * fd R L σ τ (θ σ) (θ' τ) p = ∫ p in cyl (Ioo 0 Y), fd R L σ τ (θ σ) (θ' τ) p :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => by rw [low Y p (le_of_lt hp.1.2), one_mul]
  rw [t1] at s1
  rw [t2] at s2
  have j1 : IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p) (bnd Y) := (iU Y hYr).mono_set (prod_mono (fun y hy => rad_up hYr hy.1) le_rfl)
  have j2 : IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * fd R L σ τ (θ σ) (θ' τ) p) (bnd Y) := iV.mono_set (prod_mono (fun y hy => ⟨by linarith [hy.1], hy.2⟩) le_rfl)
  have b1 : |(∫ p in bnd Y, ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p) - ∫ p in bnd Y, ρ (p.1 - Y) ^ 2 * fd R L σ τ (θ σ) (θ' τ) p| ≤ C * Real.exp (-(Y / 2)) * Real.pi := by
    rw [← integral_sub j1 j2]
    refine bnd_le fun p hp => ?_
    have h5 : Y ≤ p.1 := hp.1.1
    have h1 := (hd σ (Ioo_subset_Icc_self mσ) τ mτ p (hY.trans h5)).1
    rw [(fd_eq P.good P'.good σ τ p).1] at h1
    have h2 : ρ (p.1 - Y) ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (r4 _)
    rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg _)]
    calc _ ≤ 1 * (C * Real.exp (-(p.1 / 2))) := mul_le_mul h2 h1 (abs_nonneg _) zero_le_one
      _ ≤ C * Real.exp (-(Y / 2)) := by rw [one_mul]; gcongr
  have b2 := ov_all P P' hR hL hs hub (hcut Y) hY (hm Y) mσ mτ
  rw [ov, s1, s2] at b2
  rw [Real.norm_eq_abs]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end ZeroWaves.OvC
