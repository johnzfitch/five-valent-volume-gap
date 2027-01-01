/-
The transform, part 15: the overlaps of two waves on `y < Y`, uniformly on compact sets of energies. The proof is that of `ZeroWaves/WaveOvD.lean` with the constant kept.
-/
import ZeroWaves.WaveOverlap

namespace WaveTransform.Unif

open MeasureTheory Set Filter Topology PrescribedMean ZeroWaves ZeroWaves.Fun ZeroWaves.Fam ZeroWaves.OvC ZeroWaves.OvB ZeroWaves.Pair ZeroWaves.LeftC

variable {E : End} {R L : ℕ}

theorem overlap {θ θ' : ℝ → ℝ} (P : Good.Ph E R θ) (P' : Good.Ph E L θ') (hR : E.Freq R) (hL : E.Freq L) (hs : R = L → θ = θ') (S : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ Y ≥ 1, ∀ σ ∈ Ioo (-S) S, ∀ τ ∈ Icc (-S) S,
      |(∫ p in cyl (E.rad ∩ Iio Y), ud E R L θ θ' σ τ p) - (∫ p in cyl (Ioo 0 Y), fd R L σ τ (θ σ) (θ' τ) p) - lm R L θ θ' σ τ| ≤ K * Real.exp (-(Y / 2)) := by
  obtain ⟨ρ, m, r1, r2, r3, r4, r5⟩ := PrescribedMean.Right.exists_cut
  have hcut : ∀ Y : ℝ, Cut (fun y => ρ (y - Y)) Y (Y + 1) := fun Y => ⟨r1.comp (contDiff_id.sub contDiff_const), fun y hy => r2 _ (by linarith), fun y hy => r3 _ (by linarith)⟩
  have iU : ∀ σ τ : ℝ, ∀ Y ∈ E.rad, IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p) (cyl E.rad) := fun σ τ Y hYr => by
    obtain ⟨f, u, p, r, c1⟩ := exists_cutd (Close.cut_all P hR σ) (hcut Y) hYr
    obtain ⟨f', u', p', r', c2⟩ := exists_cutd (Close.cut_all P' hL τ) (hcut Y) hYr
    exact (inner_ud c1 c2).1
  have low : ∀ Y : ℝ, ∀ p : ℝ × ℝ, p.1 ≤ Y → ρ (p.1 - Y) ^ 2 = 1 := fun Y p hp => by rw [r2 _ (by linarith), one_pow]
  have mJ : ∀ Y, MeasurableSet (cyl (E.rad ∩ Iio Y)) := fun Y => ((rad_meas E).inter measurableSet_Iio).prod measurableSet_Ioo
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
  refine ⟨2 * |m| * C * Real.pi + C * Real.pi, by positivity, fun Y hY σ mσ τ mτ => ?_⟩
  have hYr : Y ∈ E.rad := rad_pos (by linarith)
  have cρ : Continuous fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 := by have := r1.continuous; fun_prop
  have zz : ∀ g : ℝ × ℝ → ℝ, ∀ p : ℝ × ℝ, Y + 1 ≤ p.1 → ρ (p.1 - Y) ^ 2 * g p = 0 := fun g p hp => by rw [r3 _ (by linarith)]; ring
  have iV : IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * fd R L σ τ (θ σ) (θ' τ) p) (cyl (Ioo 0 (Y + 1))) :=
    ((cρ.mul (fd_cont ..)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
  have s1 := split (rad_meas E) (Y := Y) rfl (fun y hy => rad_up hYr hy.1) (iU σ τ Y hYr) (zz _)
  have s2 := split measurableSet_Ioo (Y := Y) (J := Ioo 0 Y) (by ext y; constructor; exacts [fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith [h.2]⟩, h.2⟩])
    (fun y hy => ⟨by linarith [hy.1], hy.2⟩) iV (zz _)
  have t1 : ∫ p in cyl (E.rad ∩ Iio Y), ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p = ∫ p in cyl (E.rad ∩ Iio Y), ud E R L θ θ' σ τ p :=
    setIntegral_congr_fun (mJ Y) fun p hp => by rw [low Y p (le_of_lt hp.1.2), one_mul]
  have t2 : ∫ p in cyl (Ioo 0 Y), ρ (p.1 - Y) ^ 2 * fd R L σ τ (θ σ) (θ' τ) p = ∫ p in cyl (Ioo 0 Y), fd R L σ τ (θ σ) (θ' τ) p :=
    setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => by rw [low Y p (le_of_lt hp.1.2), one_mul]
  rw [t1] at s1
  rw [t2] at s2
  have j1 : IntegrableOn (fun p : ℝ × ℝ => ρ (p.1 - Y) ^ 2 * ud E R L θ θ' σ τ p) (bnd Y) := (iU σ τ Y hYr).mono_set (prod_mono (fun y hy => rad_up hYr hy.1) le_rfl)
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
  rw [show (2 * |m| * C * Real.pi + C * Real.pi) * Real.exp (-(Y / 2)) = 2 * |m| * (C * Real.exp (-(Y / 2))) * Real.pi + C * Real.exp (-(Y / 2)) * Real.pi by ring]
  rw [abs_le] at b1 b2 ⊢
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end WaveTransform.Unif
