/-
The lower bound of `form_limit`, part 12: along a sequence `c → 0` the test functions are equicontinuous on bounded strips, and each limit
is a solution at the left end.
-/
import FreeEnd.LowerLocal
import FreeEnd.LowerExtract
import HalfStrip.CompactPrim

namespace FreeEnd.Lower.Limit

open MeasureTheory Set HalfStrip FreeEnd.RightMass FreeEnd.Lower.Calc FreeEnd.Lower.Pot FreeEnd.Lower.Energy FreeEnd.Lower.Corner
  FreeEnd.Lower.Local Filter Topology

variable {m dn : ℕ} {lam : ℤ} {X : ℝ}

/-- The increments in `s` on bounded strips. -/
theorem local_increment (m dn : ℕ) (lam : ℤ) (X : ℝ) (S : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ c F, Good m dn lam X c F → S + 1 ≤ len c + 4 →
    ∀ a b, 0 ≤ a → a ≤ b → b ≤ S → ∀ t ∈ Icc 0 Real.pi, |F (b, t) - F (a, t)| ≤ C * (√(b - a) + (b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ))) := by
  obtain ⟨C, hC0, hC⟩ := corner' m dn lam X
  set A := 2 * X ^ 2 + 2 * ((|(lam : ℝ)| + Real.exp 4) * Real.exp (S + 1)) ^ 2 with hA
  set I := ∫ t in Ioo 0 Real.pi, (t ^ (-(7 / 8) : ℝ) + (Real.pi - t) ^ (-(7 / 8) : ℝ)) with hI
  set K := kS m (dn / 2) S * C with hK
  have hpi := Real.pi_pos
  have hK0 : 0 ≤ K := mul_nonneg (kS_nonneg _ _ _) hC0
  have hI0 : 0 ≤ I := setIntegral_nonneg measurableSet_Ioo fun t ht => by
    have := ht.1; have : 0 < Real.pi - t := sub_pos.2 ht.2; positivity
  refine ⟨√(Real.pi * A) + K * (8 * I), by positivity, fun c F h hSL a b ha hab hb t ht => ?_⟩
  have hL := h.len_pos
  obtain ⟨-, iV, e⟩ := rect h ha hab ht
  have a2 := abs_img h (S := S + 1) ((h.near_img hSL).trans (div_le_self (by positivity) hL.le)) ha hab (by linarith) ht
  have hsub : rt a b t ⊆ Ioc a b ×ˢ Ioo 0 Real.pi := prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2)
  have hsub' : Ioc a b ×ˢ Ioo 0 Real.pi ⊆ strip := prod_mono (fun x hx => ha.trans_lt hx.1) subset_rfl
  have iD : IntegrableOn (dd (7 / 8)) (Ioc a b ×ˢ Ioo 0 Real.pi) :=
    (dd_int (by norm_num) (ha.trans hab)).mono_set (prod_mono (Ioc_subset_Ioc_left ha) subset_rfl)
  have hm : b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ) ≥ 0 := sub_nonneg.2 (Real.rpow_le_rpow ha hab (by norm_num))
  have a3 : |∫ p in rt a b t, potential m (dn / 2) 0 0 p * F p| ≤ K * (8 * I) * (b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ)) := by
    have h1 : |∫ p in rt a b t, potential m (dn / 2) 0 0 p * F p| ≤ ∫ p in rt a b t, K * dd (7 / 8) p := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((iD.mono_set hsub).const_mul _) ?_
      filter_upwards [ae_restrict_mem (rt_meas a b t)] with p hp
      have hps := hsub' (hsub hp)
      exact pot_dom m (dn / 2) hC0 hps (hp.1.2.trans hb)
        (hC c F h p.1 ⟨le_of_lt hps.1, by linarith [hp.1.2]⟩ p.2 ⟨hps.2.1.le, hps.2.2.le⟩)
    refine h1.trans ?_
    rw [integral_const_mul]
    have h2 : ∫ p in rt a b t, dd (7 / 8) p ≤ ∫ p in Ioc a b ×ˢ Ioo 0 Real.pi, dd (7 / 8) p := by
      refine setIntegral_mono_set iD ?_ hsub.eventuallyLE
      filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioo)] with p hp using dd_nonneg _ (hsub' hp)
    have h3 : ∫ p in Ioc a b ×ˢ Ioo 0 Real.pi, dd (7 / 8) p = 8 * (b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ)) * I := by
      rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
      unfold dd
      rw [integral_prod_mul (fun x : ℝ => x ^ (-(7 / 8) : ℝ)) fun t : ℝ => t ^ (-(7 / 8) : ℝ) + (Real.pi - t) ^ (-(7 / 8) : ℝ),
        ← intervalIntegral.integral_of_le hab, integral_rpow (.inl (by norm_num)), show (-(7 / 8 : ℝ) + 1) = 1 / 8 by norm_num]
      ring
    rw [h3] at h2
    exact (mul_le_mul_of_nonneg_left h2 hK0).trans (le_of_eq (by ring))
  have a4 : 2 * |F (b, t) - F (a, t)| ≤ √(Real.pi * A) * √(b - a) + K * (8 * I) * (b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ)) := by
    have h1 := congrArg abs e
    rw [abs_mul, abs_two] at h1
    rw [h1]
    exact (abs_sub _ _).trans (add_le_add a2 a3)
  have n1 : 0 ≤ √(Real.pi * A) * (b ^ (1 / 8 : ℝ) - a ^ (1 / 8 : ℝ)) := by positivity
  have n2 : 0 ≤ K * (8 * I) * √(b - a) := by positivity
  have := abs_nonneg (F (b, t) - F (a, t))
  linarith

variable {c : ℕ → ℝ} {F : ℕ → ℝ × ℝ → ℝ}

/-- A subsequence converges at each point of the closed strip to a continuous function. -/
theorem exists_limit (h : ∀ k, Good m dn lam X (c k) (F k)) (hL : Tendsto (fun k => len (c k)) atTop atTop) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ P : ℝ × ℝ → ℝ, ContinuousOn P closedStrip ∧
      ∀ p ∈ closedStrip, Tendsto (fun k => F (ψ k) p) atTop (𝓝 (P p)) := by
  have hpi := Real.pi_pos
  have : Nonempty closedStrip := ⟨⟨(0, 0), ⟨mem_Ici.2 le_rfl, le_rfl, hpi.le⟩⟩⟩
  obtain ⟨C, hC0, hC⟩ := corner' m dn lam X
  obtain ⟨Z, hZ0, hZ⟩ := energy m dn lam X
  have hb : ∀ x : closedStrip, ∃ M : ℝ, ∀ᶠ k in atTop, |F k x| ≤ M := fun x => by
    obtain ⟨⟨s, t⟩, hs, ht⟩ := x
    refine ⟨C * s ^ (1 / 4 : ℝ), ?_⟩
    filter_upwards [hL.eventually_ge_atTop s] with k hk
    exact hC _ _ (h k) s ⟨hs, by linarith⟩ t ht
  have he : ∀ x : closedStrip, ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ᶠ k in atTop, ∀ y : closedStrip, dist y x < δ → |F k y - F k x| ≤ ε := fun x ε hε => by
    obtain ⟨⟨s, t⟩, hs, ht⟩ := x
    have hs0 : 0 ≤ s := hs
    obtain ⟨D, hD0, hD⟩ := local_increment m dn lam X (s + 1)
    -- the modulus at the point
    have hc : Tendsto (fun x : ℝ => D * (√|x - s| + |x ^ (1 / 8 : ℝ) - s ^ (1 / 8 : ℝ)|) + √Z * √|x - s|) (𝓝 s) (𝓝 0) := by
      have h1 : ContinuousAt (fun x : ℝ => D * (√|x - s| + |x ^ (1 / 8 : ℝ) - s ^ (1 / 8 : ℝ)|) + √Z * √|x - s|) s := by
        have h2 : ContinuousAt (fun x : ℝ => x ^ (1 / 8 : ℝ)) s := Real.continuousAt_rpow_const _ _ (.inr (by norm_num))
        have h3 : ContinuousAt (fun x : ℝ => √|x - s|) s := by fun_prop
        exact ((h3.add (h2.sub continuousAt_const).abs).const_mul D).add (h3.const_mul _)
      have h2 := h1.tendsto
      simpa using h2
    have hc2 : Tendsto (fun x : ℝ => √Z * √|x - t|) (𝓝 t) (𝓝 0) := by
      have h1 : Continuous fun x : ℝ => √Z * √|x - t| := by fun_prop
      have h2 := h1.tendsto t
      simpa using h2
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 (hc.eventually_le_const (show (0 : ℝ) < ε / 2 by positivity))
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.1 (hc2.eventually_le_const (show (0 : ℝ) < ε / 2 by positivity))
    refine ⟨min 1 (min δ₁ δ₂), by positivity, ?_⟩
    filter_upwards [hL.eventually_ge_atTop (s + 2)] with k hk
    rintro ⟨⟨s', t'⟩, hs', ht'⟩ hy
    have hs'0 : 0 ≤ s' := hs'
    rw [Subtype.dist_eq, Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hy
    obtain ⟨⟨y1, y2, -⟩, -, -, y3⟩ := hy
    have b1 := h1 y2
    have b2 := h2 y3
    simp only at y1
    rw [Real.dist_eq, abs_lt] at y1
    have b3 : |F k (s', t') - F k (s', t)| ≤ √Z * √|t' - t| := F_sub_sq (h k) (hZ _ _ (h k)) ⟨hs'0, by linarith [y1.2]⟩ ht ht'
    have b4 : |F k (s', t) - F k (s, t)| ≤ D * (√|s' - s| + |s' ^ (1 / 8 : ℝ) - s ^ (1 / 8 : ℝ)|) := by
      rcases le_total s s' with h3 | h3
      · have := hD _ _ (h k) (by linarith) s s' hs0 h3 (by linarith [y1.2]) t ht
        rwa [abs_of_nonneg (sub_nonneg.2 h3), abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hs0 h3 (by norm_num)))]
      · have := hD _ _ (h k) (by linarith) s' s hs'0 h3 (by linarith) t ht
        rwa [abs_sub_comm, abs_sub_comm s' s, abs_sub_comm (s' ^ (1 / 8 : ℝ)), abs_of_nonneg (sub_nonneg.2 h3),
          abs_of_nonneg (sub_nonneg.2 (Real.rpow_le_rpow hs'0 h3 (by norm_num)))]
    have b5 : 0 ≤ √Z * √|s' - s| := by positivity
    have b6 := abs_add_le (F k (s', t') - F k (s', t)) (F k (s', t) - F k (s, t))
    rw [sub_add_sub_cancel] at b6
    change |F k (s', t') - F k (s, t)| ≤ ε
    linarith
  obtain ⟨ψ, hψ, g, hg, hl⟩ := Extract.extract (X := closedStrip) (f := fun k p => F k p) hb he
  classical
  refine ⟨ψ, hψ, fun p => if hp : p ∈ closedStrip then g ⟨p, hp⟩ else 0, ?_, fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hg using 1
    ext p
    simp
  · simp only [hp, dite_true]
    exact hl ⟨p, hp⟩

/-- The limit is a solution at the left end. -/
theorem isLeft (h : ∀ k, Good m dn lam X (c k) (F k)) (hL : Tendsto (fun k => len (c k)) atTop atTop) {P : ℝ × ℝ → ℝ}
    (hP : ContinuousOn P closedStrip) (hl : ∀ p ∈ closedStrip, Tendsto (fun k => F k p) atTop (𝓝 (P p))) :
    IsLeft m (dn / 2) (Even dn) P := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC0, hC⟩ := corner' m dn lam X
  have hrow : ∀ s, 0 ≤ s → ∀ t ∈ Icc 0 Real.pi, |P (s, t)| ≤ C * s ^ (1 / 4 : ℝ) := fun s hs t ht => by
    refine le_of_tendsto (hl (s, t) ⟨hs, ht⟩).abs ?_
    filter_upwards [hL.eventually_ge_atTop s] with k hk
    exact hC _ _ (h k) s ⟨hs, by linarith⟩ t ht
  refine ⟨hP, fun t ht => ?_, fun s hs => ?_, fun he s hs => ?_, ⟨1 / 4, by norm_num, C, fun p hp => ⟨fun hd => ?_, fun hd => ?_⟩⟩, fun s t hs ht => ?_⟩
  · refine tendsto_nhds_unique (hl (0, t) ⟨mem_Ici.2 le_rfl, ht⟩) ?_
    simp only [(h _).core.2.2.2.1 t ht]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hl (s, 0) ⟨hs, le_rfl, hpi.le⟩) ?_
    simp only [(h _).core.2.2.2.2.1 s hs]; exact tendsto_const_nhds
  · refine tendsto_nhds_unique (hl (s, Real.pi) ⟨hs, hpi.le, le_rfl⟩) ?_
    simp only [(h _).core.2.2.2.2.2 he s hs]; exact tendsto_const_nhds
  · exact corner_of_row hC0 (fun p hp _ => hrow p.1 hp.1 p.2 hp.2) hp hd
  · exact corner_of_row hC0 (fun p hp _ => hrow p.1 hp.1 p.2 hp.2) hp hd
  · have hsub : rt 0 s t ⊆ Ioc 0 s ×ˢ Ioo 0 Real.pi := prod_mono subset_rfl (Ioo_subset_Ioo_right ht.2)
    have hsub' : rt 0 s t ⊆ strip := rt_sub le_rfl ht.2
    have iD : IntegrableOn (fun p => kS m (dn / 2) s * C * dd (7 / 8) p) (rt 0 s t) := ((dd_int (by norm_num) hs).mono_set hsub).const_mul _
    have cV : ContinuousOn (potential m (dn / 2) 0 0) (rt 0 s t) := fun p hp =>
      (Op.potential_continuousAt _ _ _ _ (hsub' hp)).continuousWithinAt
    have hae : (Ioc 0 s ×ˢ Ioc 0 t : Set (ℝ × ℝ)) =ᵐ[volume] rt 0 s t := Measure.set_prod_ae_eq ae_eq_rfl Ioo_ae_eq_Ioc.symm
    have i1 : IntegrableOn (fun p => potential m (dn / 2) 0 0 p * P p) (rt 0 s t) := by
      refine iD.mono' ((cV.mul (hP.mono (hsub'.trans _root_.HalfStrip.Corner.strip_subset_closedStrip))).aestronglyMeasurable (rt_meas _ _ _)) ?_
      filter_upwards [ae_restrict_mem (rt_meas 0 s t)] with p hp
      have hps := hsub' hp
      exact pot_dom m (dn / 2) hC0 hps hp.1.2 (hrow p.1 (le_of_lt hps.1) p.2 ⟨hps.2.1.le, hps.2.2.le⟩)
    refine ⟨i1.congr_set_ae hae, ?_⟩
    rw [setIntegral_congr_set hae]
    -- the equation of the test functions
    have l1 : Tendsto (fun k => ∫ p in rt 0 s t, potential m (dn / 2) 0 0 p * F k p) atTop (𝓝 (∫ p in rt 0 s t, potential m (dn / 2) 0 0 p * P p)) := by
      refine tendsto_integral_filter_of_dominated_convergence _ (.of_forall fun k => ?_) ?_ iD ?_
      · exact (cV.mul (h k).core.1.continuous.continuousOn).aestronglyMeasurable (rt_meas _ _ _)
      · filter_upwards [hL.eventually_ge_atTop s] with k hk
        filter_upwards [ae_restrict_mem (rt_meas 0 s t)] with p hp
        have hps := hsub' hp
        exact pot_dom m (dn / 2) hC0 hps hp.1.2 (hC _ _ (h k) p.1 ⟨le_of_lt hps.1, by linarith [hp.1.2]⟩ p.2 ⟨hps.2.1.le, hps.2.2.le⟩)
      · filter_upwards [ae_restrict_mem (rt_meas 0 s t)] with p hp
        exact (hl p (_root_.HalfStrip.Corner.strip_subset_closedStrip (hsub' hp))).const_mul _
    have l2 : Tendsto (fun k => ∫ p in rt 0 s t, stripL m (dn / 2) 0 0 (F k) p) atTop (𝓝 0) := by
      set A := 2 * X ^ 2 + 2 * ((|(lam : ℝ)| + Real.exp 4) * Real.exp (s + 1)) ^ 2 with hA
      have l3 : Tendsto (fun k => √(Real.pi * (A / len (c k))) * √(s - 0)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun k => A / len (c k)) atTop (𝓝 0) := hL.const_div_atTop A
        have h2 := ((Real.continuous_sqrt.tendsto _).comp (h1.const_mul Real.pi)).mul_const (√(s - 0))
        simpa using h2
      refine squeeze_zero_norm' ?_ l3
      filter_upwards [hL.eventually_ge_atTop s] with k hk
      exact abs_img (h k) (S := s + 1) ((h k).near_img (by linarith)) le_rfl hs (by linarith) ht
    have e : ∀ k, F k (s, t) = 1 / 2 * ((∫ p in rt 0 s t, stripL m (dn / 2) 0 0 (F k) p) - ∫ p in rt 0 s t, potential m (dn / 2) 0 0 p * F k p) :=
      fun k => by
        have := (rect (h k) le_rfl hs ht).2.2
        rw [(h k).core.2.2.2.1 t ht, sub_zero] at this
        linarith
    have l4 := (l2.sub l1).const_mul (1 / 2)
    simp_rw [← e] at l4
    rw [tendsto_nhds_unique (hl (s, t) ⟨hs, ht⟩) l4]
    ring

end FreeEnd.Lower.Limit
