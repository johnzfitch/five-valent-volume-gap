/-
The corner with two zero traces, part 14: the estimates for a pair of the domain, and the localisation at the corner, which stays in the domain.
-/
import HalfStrip.CornerCut

namespace HalfStrip.Corner

open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff

theorem cw_decay {α C x : ℝ} (hα : 0 < α) (hC : 0 ≤ C) {p : ℝ × ℝ} (hp : p ∈ box 1 1) (hx : |x| ≤ C * dist p (0, 0) ^ α) :
    |cw p * x| ≤ C * (p.1 * p.2) ^ (min α 1 / 2 - 1) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
  have h12 := mul_pos h1 h3
  set β := min α 1 with hβ
  have hβ0 : 0 < β := lt_min hα one_pos
  have hβ1 : β ≤ 1 := min_le_right _ _
  have hd : dist p (0, 0) = max p.1 p.2 := by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos h1, abs_of_pos h3]
  set R := p.1 ^ 2 + p.2 ^ 2 with hR
  have hR0 : 0 < R := by positivity
  have hd0 : 0 < dist p (0, 0) := by rw [hd]; exact lt_max_of_lt_left h1
  have hd2 : dist p (0, 0) ^ 2 ≤ R := by
    rw [hd]; rcases max_choice p.1 p.2 with h | h <;> rw [h, hR] <;> nlinarith
  have b1 : dist p (0, 0) ^ α ≤ R ^ (β / 2) := by
    calc _ ≤ dist p (0, 0) ^ β := Real.rpow_le_rpow_of_exponent_ge hd0 (by rw [hd]; exact max_le h2 h4) (min_le_left _ _)
      _ = (dist p (0, 0) ^ 2) ^ (β / 2) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; push_cast; ring
      _ ≤ _ := by gcongr
  have b2 : cw p = p.1 * p.2 * R ^ (-2 : ℝ) := by
    rw [cw, Real.rpow_neg hR0.le, div_eq_mul_inv, hR]; norm_cast
  have b3 : p.1 * p.2 ≤ R := by rw [hR]; nlinarith [sq_nonneg (p.1 - p.2)]
  rw [abs_mul, abs_of_nonneg (cw_nonneg h1.le h3.le)]
  calc cw p * |x| ≤ p.1 * p.2 * R ^ (-2 : ℝ) * (C * R ^ (β / 2)) := by
        rw [b2]; gcongr; exact hx.trans (by gcongr)
    _ = C * (p.1 * p.2 * R ^ (β / 2 - 2)) := by
        rw [show β / 2 - 2 = -2 + β / 2 by ring, Real.rpow_add hR0]; ring
    _ ≤ C * (p.1 * p.2 * (p.1 * p.2) ^ (β / 2 - 2)) := by
        have := Real.rpow_le_rpow_of_nonpos h12 b3 (show β / 2 - 2 ≤ 0 by linarith)
        gcongr
    _ = _ := by
        rw [show β / 2 - 1 = 1 + (β / 2 - 2) by ring, Real.rpow_add h12, Real.rpow_one]

theorem box_le_strip {ρ : ℝ} (hρ1 : ρ ≤ 1) : volume.restrict (box ρ ρ) ≤ volume.restrict strip :=
  (Measure.restrict_mono (box_mono le_rfl (by linarith [Real.pi_gt_three])) le_rfl).trans (restrict_box_le ρ)

/-- The estimates for a pair of the domain near the corner. -/
theorem corner_data {m : ℕ} {n lam c : ℝ} {q : H × H} {F : ℝ × ℝ → ℝ} (hF : ContinuousOn F closedStrip) {α C : ℝ} (hα : 0 < α)
    (hFα : ∀ p ∈ closedStrip, dist p (0, 0) ≤ 1 → |F p| ≤ C * dist p (0, 0) ^ α) {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) {h : ℝ × ℝ → ℝ}
    (hh : ∀ p, h p = (q.2 p - potential m n lam c p * F p) / 2)
    (hI : ∀ s t, 0 ≤ s → t ∈ Icc 0 Real.pi → IntegrableOn h (box s t) ∧ F (s, t) = dprim h (s, t)) :
    MemLp (sprim h) 2 (volume.restrict (box ρ ρ)) ∧ MemLp (tprimC h) 2 (volume.restrict (box ρ ρ)) ∧
      ∃ γ₁, 0 < γ₁ ∧ γ₁ ≤ 1 / 8 ∧ ∃ K, 0 ≤ K ∧ ∀ N, 8 ≤ N →
        ∫⁻ p in quad, ENNReal.ofReal (den (wt 0 γ₁ (1 / 2 - 1 / N)) p * (box ρ ρ).indicator h p ^ 2) ≤ ENNReal.ofReal (K * N ^ 2) := by
  have hpi := Real.pi_gt_three
  set B := box ρ ρ with hB
  have hBm : MeasurableSet B := measurableSet_box _ _
  have hB1 : B ⊆ box 1 1 := box_mono hρ1 hρ1
  have hBπ : B ⊆ box ρ Real.pi := box_mono le_rfl (by linarith)
  have hle := box_le_strip hρ1
  have hBs : B ⊆ closedStrip := hBπ.trans (box_subset_closedStrip ρ)
  have hmem : ∀ᵐ p ∂volume.restrict B, p ∈ B := ae_restrict_mem hBm
  set κ : ℝ := 4 * (m : ℝ) ^ 2 - 1 with hκ
  obtain ⟨D, hD0, hD⟩ := potential_bound m n lam c
  obtain ⟨M, hM0, hM⟩ := exists_bound hF ρ
  have hFm : AEStronglyMeasurable F (volume.restrict B) := (hF.mono hBs).aestronglyMeasurable hBm
  have hFL : MemLp F 2 (volume.restrict B) := MemLp.of_bound hFm M (hmem.mono fun p hp => by simpa using hM p (hBπ hp))
  have hG : MemLp (fun p => q.2 p) 2 (volume.restrict B) := (Lp.memLp q.2).mono_measure hle
  set g : ℝ × ℝ → ℝ := fun p => 1 / 2 * q.2 p - (potential m n lam c p / 2 + κ * cw p) * F p with hg
  have hgL : MemLp g 2 (volume.restrict B) := (hG.const_mul (1 / 2)).sub
    (memLp_two_of_bound hFL (by fun_prop) (hmem.mono fun p hp => hD p (hB1 hp)))
  have he : ∀ p, h p = g p + κ * (cw p * F p) := fun p => by rw [hh]; simp only [hg]; ring
  have hi : IntegrableOn h B := (hI ρ ρ hρ.le ⟨hρ.le, by linarith⟩).1
  have hFd : ∀ p ∈ B, F p = dprim h p := fun p hp => (hI p.1 p.2 hp.1.1.le ⟨hp.2.1.le, hp.2.2.trans (by linarith)⟩).2
  have hdec : ∀ p ∈ B, |cw p * F p| ≤ |C| * (p.1 * p.2) ^ (min α 1 / 2 - 1) := fun p hp => by
    refine cw_decay hα (abs_nonneg C) (hB1 hp) ((hFα p (hBs hp) ?_).trans (by gcongr; exact le_abs_self C))
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, abs_of_pos hp.1.1, abs_of_pos hp.2.1]
    exact max_le (hB1 hp).1.2 (hB1 hp).2.2
  obtain ⟨γ₁, hγ0, hγ1, K, hK, hstar⟩ := star m hρ hρ1 (a := min α 1 / 2) (by have := lt_min hα one_pos; positivity) hi hFd hgL (.of_forall he) hdec
  have h8 : ∫⁻ p in B, ENNReal.ofReal ((p.1 * p.2) ^ (1 / 4 : ℝ) * h p ^ 2) ≤ ENNReal.ofReal (K * 8 ^ 2) := by
    refine le_trans ?_ ((lintegral_mono_set (box_subset_quad ρ ρ)).trans (hstar 8 le_rfl))
    refine setLIntegral_mono' hBm fun p hp => ?_
    rw [den_zero (box_subset_quad _ _ hp), indicator_of_mem hp]
    norm_num
  have hF38 : ∀ p ∈ B, |F p| ≤ 4 / 3 * √(K * 8 ^ 2) * (p.1 * p.2) ^ (3 / 8 : ℝ) := fun p hp => by
    rw [hFd p hp]; exact dprim_bound (by positivity) hi h8 hp
  have hC0 : 0 ≤ 4 / 3 * √(K * 8 ^ 2) := by positivity
  have hk : IntegrableOn (fun p => κ * (cw p * F p)) B :=
    (hi.sub (hgL.integrable one_le_two)).congr (.of_forall fun p => by simp only [Pi.sub_apply, he p]; ring)
  refine ⟨memLp_sprim_of hρ.le hρ1 (C := |κ| * (4 / 3 * √(K * 8 ^ 2))) (by positivity) hgL hk (.of_forall he) fun p hp => ?_,
    memLp_tprimC_of hρ.le hρ1 (C := |κ| * (4 / 3 * √(K * 8 ^ 2))) (by positivity) hgL hk (.of_forall he) fun p hp => ?_, γ₁, hγ0, hγ1, K, hK, hstar⟩
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cw_mul_bound hC0 (box_subset_quad _ _ hp) (hF38 p hp)).1 (abs_nonneg _)
  · rw [abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (cw_mul_bound hC0 (box_subset_quad _ _ hp) (hF38 p hp)).2 (abs_nonneg _)

/-- A smooth cutoff: `1` up to `ρ/2` and `0` from `ρ` on. -/
noncomputable def thr (ρ x : ℝ) : ℝ := Real.smoothTransition (2 - 2 / ρ * x)

theorem contDiff_thr (ρ : ℝ) {k : ℕ∞} : ContDiff ℝ k (thr ρ) := Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem thr_one {ρ x : ℝ} (hρ : 0 < ρ) (h : x ≤ ρ / 2) : thr ρ x = 1 := by
  refine Real.smoothTransition.one_of_one_le ?_
  have : 2 / ρ * x ≤ 2 / ρ * (ρ / 2) := by gcongr
  have e : 2 / ρ * (ρ / 2) = 1 := by field_simp
  linarith

theorem thr_zero {ρ x : ℝ} (hρ : 0 < ρ) (h : ρ ≤ x) : thr ρ x = 0 := by
  refine Real.smoothTransition.zero_of_nonpos ?_
  have : 2 / ρ * ρ ≤ 2 / ρ * x := by gcongr
  have e : 2 / ρ * ρ = 2 := by field_simp
  linarith

theorem abs_thr_le (ρ x : ℝ) : |thr ρ x| ≤ 1 := by
  rw [thr, abs_of_nonneg (Real.smoothTransition.nonneg _)]; exact Real.smoothTransition.le_one _

theorem deriv_thr_zero {ρ x : ℝ} (hρ : 0 < ρ) (h : ρ < x) : deriv (thr ρ) x = 0 := by
  have : thr ρ =ᶠ[𝓝 x] fun _ => 0 := (eventually_gt_nhds h).mono fun y hy => thr_zero hρ hy.le
  rw [this.deriv_eq, deriv_const]

theorem deriv_thr_zero' {ρ x : ℝ} (hρ : 0 < ρ) (h : x < ρ / 2) : deriv (thr ρ) x = 0 := by
  have : thr ρ =ᶠ[𝓝 x] fun _ => 1 := (eventually_lt_nhds h).mono fun y hy => thr_one hρ hy.le
  rw [this.deriv_eq, deriv_const]

theorem exists_deriv_thr {ρ : ℝ} (hρ : 0 < ρ) : ∃ D, 0 ≤ D ∧ ∀ x, |deriv (thr ρ) x| ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := 0) (b := ρ)).exists_bound_of_continuousOn ((contDiff_thr ρ (k := 1)).continuous_deriv le_rfl).continuousOn
  refine ⟨|D|, abs_nonneg _, fun x => ?_⟩
  by_cases h : x ∈ Icc 0 ρ
  · exact (hD x h).trans (le_abs_self _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at h
    rcases h with h | h
    · rw [deriv_thr_zero' hρ (by linarith), abs_zero]; exact abs_nonneg _
    · rw [deriv_thr_zero hρ h, abs_zero]; exact abs_nonneg _

theorem memLp_strip_of {ρ : ℝ} (hρ1 : ρ ≤ 1) {f : ℝ × ℝ → ℝ} (hf : MemLp f 2 (volume.restrict (box ρ ρ)))
    (h0 : ∀ p ∈ strip, p ∉ box ρ ρ → f p = 0) : MemLp f 2 (volume.restrict strip) := by
  have hsub : box ρ ρ ⊆ strip := fun p hp => ⟨hp.1.1, hp.2.1, by linarith [hp.2.2, Real.pi_gt_three]⟩
  have h1 : MemLp ((box ρ ρ).indicator f) 2 (volume.restrict strip) := by
    rw [memLp_indicator_iff_restrict (measurableSet_box _ _).nullMeasurableSet, Measure.restrict_restrict (measurableSet_box _ _),
      inter_eq_self_of_subset_left hsub]
    exact hf
  refine h1.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_strip] with p hp
  by_cases h : p ∈ box ρ ρ
  · exact indicator_of_mem h f
  · rw [h0 p hp h]; exact indicator_of_notMem h f

end HalfStrip.Corner
