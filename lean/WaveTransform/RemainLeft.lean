/-
Theorem 8.1, part 14: the left end. The solutions of `H F = G` are bounded by `√(1 + y) ‖G‖` up to products, so a small source gives a small distance from the zero modes.
-/
import WaveTransform.RemainAbs
import WaveTransform.RemainMass

namespace WaveTransform.RLeft

open Set Filter Topology MeasureTheory PrescribedMean PrescribedMean.LeftDom PrescribedMean.LeftSol PrescribedMean.LeftRange PrescribedMean.LeftApri HalfStrip Defect

variable {m dn : ℕ}

theorem inj (he : Even dn) (hmn : 2 * m ≤ dn) {Y : ℝ} (hY : 0 < Y) (h : Rad (Ioi Y))
    (hh : lift measurableSet_Ioi (Ioi_subset_Ioi hY.le) h ∈ (zeroModes (leftGraph m dn))ᗮ) : h = 0 := by
  obtain ⟨n, rfl⟩ := he
  rw [← two_mul] at hh hmn
  obtain ⟨X, hX, -⟩ := exists_ext (I := Ioi 0) (measurableSet_Ioi (a := Y)) (Ioi_subset_Ioi hY.le)
  have e : lift measurableSet_Ioi Subset.rfl (X h) = lift measurableSet_Ioi (Ioi_subset_Ioi hY.le) h := by
    refine Lp.ext ?_
    have q1 : QuasiMeasurePreserving Prod.fst (volume.restrict (cyl (Ioi 0))) (volume.restrict (Ioi (0 : ℝ))) := by rw [cyl_prod]; exact Measure.quasiMeasurePreserving_fst
    filter_upwards [lift_ae measurableSet_Ioi Subset.rfl (X h), lift_ae measurableSet_Ioi (Ioi_subset_Ioi hY.le) h, q1.ae (hX h), q1.ae (ae_restrict_mem measurableSet_Ioi)] with p a1 a2 a3 a4
    rw [a1, a2]
    change (Ioi (0 : ℝ)).indicator _ p.1 = (Ioi Y).indicator _ p.1
    rw [indicator_of_mem a4, a3]
    by_cases hp : p.1 ∈ Ioi Y
    · rw [indicator_of_mem hp, indicator_of_mem hp]
    · rw [indicator_of_notMem hp, indicator_of_notMem hp, zero_div]
  obtain ⟨g, -, -, f, f1, f2, -⟩ := Left.left_obstruction (m := m) (n := n) (by omega) (h := X h) fun f ⟨Z, hZ, hm⟩ => by
    rw [← inner_lift measurableSet_Ioi Subset.rfl hm, e]
    exact (Submodule.mem_orthogonal _ _).1 hh Z hZ
  have fz : ∀ s ∈ Ioo 0 Y, f s = 0 := by
    have hc : ContinuousOn f (Ioo 0 Y) := fun s hs => (f2 s hs.1).continuousAt.continuousWithinAt
    have ha : f =ᵐ[volume.restrict (Ioo 0 Y)] fun _ => (0 : ℝ) := by
      have hs : Ioo 0 Y ⊆ Ioi (0 : ℝ) := fun s hs => hs.1
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hs f1, ae_restrict_of_ae_restrict_of_subset hs (hX h), ae_restrict_mem measurableSet_Ioo] with s a1 a2 a3
      rw [← a1, a2, indicator_of_notMem (show s ∉ Ioi Y from fun h => absurd a3.2 (not_lt.2 (le_of_lt h)))]
    exact fun s hs => Measure.eqOn_open_of_ae_eq ha isOpen_Ioo hc continuousOn_const hs
  have fz2 : ∀ s ∈ Ioi (0 : ℝ), f s = 0 := by
    have ha : AnalyticOnNhd ℝ f (Ioi 0) := fun s hs => f2 s hs
    have h0 : Y / 2 ∈ Ioi (0 : ℝ) := half_pos hY
    refine fun s hs => ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Ioi h0 ?_ hs
    filter_upwards [Ioo_mem_nhds (half_pos hY) (half_lt_self hY)] with s hs using fz s hs
  refine Lp.ext ?_
  have hs : Ioi Y ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hY.le
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hs f1, ae_restrict_of_ae_restrict_of_subset hs (hX h), ae_restrict_mem measurableSet_Ioi, Lp.coeFn_zero ℝ 2 (volume.restrict (Ioi Y))] with s a1 a2 a3 a4
  rw [a4, ← indicator_of_mem a3 h, ← a2, a1]; exact fz2 s (hs a3)

/-- The estimate of the distance from the zero modes. -/
theorem edge_le (he : Even dn) (hmn : 2 * m ≤ dn) : ∃ C, 0 ≤ C ∧ ∀ (L ρ : Cyl (Ioi 0)), (∀ x ∈ leftGraph m dn, inner ℝ x.2 L = inner ℝ x.1 ρ) → Integrable (fun p => √(1 + p.1) * |ρ p|) (volume.restrict strip) →
    Metric.infDist L (zeroModes (leftGraph m dn) : Set (Cyl (Ioi 0))) ≤ C * ∫ p in strip, √(1 + p.1) * |ρ p| := by
  obtain ⟨C, hC, hp⟩ := LeftComp.exists_pair (m := m) (Or.inl he) fun _ => hmn
  obtain ⟨K, hK, hK2⟩ := LeftSeq.ptw m dn (Or.inl he)
  refine ⟨K * √C, by positivity, fun (L ρ : H) hL hi => ?_⟩
  have hcl : CompleteSpace (rng m dn) := (LeftComp.rng_closed m dn).completeSpace_coe
  set g := (rng m dn).starProjection L with hg
  have hgr : g ∈ rng m dn := Submodule.starProjection_apply_mem _ L
  have hz0 : L - g ∈ (rng m dn)ᗮ := Submodule.sub_starProjection_mem_orthogonal L
  have hz := LeftDense.mem_zeroModes.2 hz0
  have h1 : Metric.infDist L (zeroModes (leftGraph m dn) : Set (Cyl (Ioi 0))) ≤ ‖g‖ := by
    refine (Metric.infDist_le_dist_of_mem hz).trans (le_of_eq ?_)
    change dist (L : H) (L - g) = ‖g‖
    rw [dist_eq_norm]; congr 1; abel
  have hgg : inner ℝ g L = ‖g‖ ^ 2 := by
    have : inner ℝ g (L - g) = 0 := Submodule.inner_right_of_mem_orthogonal hgr hz0
    rw [inner_sub_right, real_inner_self_eq_norm_sq] at this; linarith
  obtain ⟨F, hF, hF2, -⟩ := hp g hgr
  have hFb := (hK2 F g _ hF hF2).2
  set I := ∫ p in strip, √(1 + p.1) * |ρ p|
  have hI : 0 ≤ I := integral_nonneg fun _ => by positivity
  have hgrr := Sol.gr (Or.inl he) hF
  have hs : √(C * ‖g‖ ^ 2) = √C * ‖g‖ := by rw [Real.sqrt_mul hC, Real.sqrt_sq (norm_nonneg _)]
  -- the inner products with the cut functions
  obtain ⟨B, hB, hcb⟩ := comm_bound hgrr
  let e : ℕ → ℝ × ℝ → ℝ := fun k p => deriv (ch ((k : ℝ) + 1)) p.1 * Corner.sprim (mix m (dn / 2) F g) p
  have hk1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + 1 := fun k => by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have e1 : ∀ k, MemLp (e k) 2 (volume.restrict strip) := fun k => comm_memLp (hk1 k) (hgrr.choose_spec.2 _ (hk1 k)).1
  have w1 := weak_zero e1 (fun k => hcb _ (hk1 k)) (fun k p _ hpk => by
    simp only [e]; rw [ch_deriv_zero (by linarith [hk1 k]) (Or.inl (by linarith)), zero_mul]) (Lp.memLp L)
  have i0 : Integrable (fun p => g p * L p) (volume.restrict strip) := (Lp.memLp g).integrable_mul (Lp.memLp L)
  have w2 : Tendsto (fun k : ℕ => ∫ p in strip, ch ((k : ℝ) + 1) p.1 * (g p * L p)) atTop (𝓝 (∫ p in strip, g p * L p)) := by
    refine tendsto_integral_of_dominated_convergence (fun p => |g p * L p|) (fun k => ?_) i0.abs (fun k => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · exact (((ch_smooth ((k : ℝ) + 1) (k := 0)).continuous.comp continuous_fst).aestronglyMeasurable).mul i0.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ch_abs _ _)
    · refine tendsto_const_nhds.congr' ?_
      obtain ⟨N, hN⟩ := exists_nat_ge p.1
      filter_upwards [eventually_ge_atTop N] with k hk
      have : (N : ℝ) ≤ k := by exact_mod_cast hk
      rw [ch_one (by linarith [hk1 k]) (by linarith), one_mul]
  have key : ∀ k : ℕ, (∫ p in strip, ch ((k : ℝ) + 1) p.1 * (g p * L p)) + 2 * ∫ p in strip, e k p * L p ≤ K * (√C * ‖g‖) * I := fun k => by
    obtain ⟨q, hq, q1, q2⟩ := cut_mem hF.1 hgrr (hk1 k)
    have a1 : inner ℝ (q.2 : H) L = inner ℝ (q.1 : H) ρ := hL q hq
    have i1 : Integrable (fun p => ch ((k : ℝ) + 1) p.1 * (g p * L p)) (volume.restrict strip) := by
      refine i0.abs.mono' ((((ch_smooth ((k : ℝ) + 1) (k := 0)).continuous.comp continuous_fst).aestronglyMeasurable).mul i0.aestronglyMeasurable) (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (ch_abs _ _)
    have i2 : Integrable (fun p => e k p * L p) (volume.restrict strip) := (e1 k).integrable_mul (Lp.memLp L)
    have a2 : inner ℝ (q.2 : H) L = (∫ p in strip, ch ((k : ℝ) + 1) p.1 * (g p * L p)) + 2 * ∫ p in strip, e k p * L p := by
      rw [← integral_const_mul, ← integral_add i1 (i2.const_mul 2), L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [q2] with p hp
      rw [hp]; simp only [e, RCLike.inner_apply, conj_trivial]; ring
    rw [← a2, a1, L2.inner_def]
    refine (le_abs_self _).trans (abs_integral_le_integral_abs.trans ?_)
    rw [← integral_const_mul]
    have i3 : Integrable (fun p => |inner ℝ (q.1 p) (ρ p)|) (volume.restrict strip) := (L2.integrable_inner q.1 ρ).abs
    refine integral_mono_ae i3 (hi.const_mul _) ?_
    have ms : MeasurableSet strip := measurableSet_Ioi.prod measurableSet_Ioo
    filter_upwards [q1, ae_restrict_mem ms] with p hp hps
    have b1 := hFb p ⟨le_of_lt (mem_Ioi.1 hps.1), Ioo_subset_Icc_self hps.2⟩
    rw [hs] at b1
    change |ρ p * q.1 p| ≤ _
    rw [hp, abs_mul, abs_mul]
    have b2 : |ch ((k : ℝ) + 1) p.1| * |F p| ≤ K * (√C * ‖g‖) * √(1 + p.1) := (mul_le_of_le_one_left (abs_nonneg _) (ch_abs _ _)).trans b1
    calc _ ≤ |ρ p| * (K * (√C * ‖g‖) * √(1 + p.1)) := mul_le_mul_of_nonneg_left b2 (abs_nonneg _)
      _ = _ := by ring
  have lim := le_of_tendsto (w2.add (w1.const_mul 2)) (Eventually.of_forall key)
  have e3 : ∫ p in strip, g p * L p = ‖g‖ ^ 2 := by
    rw [← hgg, L2.inner_def]; exact integral_congr_ae (ae_of_all _ fun p => mul_comm _ _)
  rw [e3, mul_zero, add_zero] at lim
  refine h1.trans ?_
  rcases (norm_nonneg g).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · have h2 : ‖g‖ * ‖g‖ ≤ K * √C * I * ‖g‖ := by linarith [lim]
    exact le_of_mul_le_mul_right h2 h0

end WaveTransform.RLeft
