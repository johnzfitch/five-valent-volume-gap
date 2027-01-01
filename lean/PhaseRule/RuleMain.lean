/-
The phase rule: the levels, their numbering, and the effective length.
-/
import PhaseRule.RuleSep
import PhaseRule.RuleExact
import FreeEnd.Main

namespace PhaseRule.Rule

open Filter Topology Set FreeEnd HalfStrip

variable {m dn : ℕ} {lam : ℤ}

/-- The records in the eventual order, each with its level. -/
theorem exists_levels (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) : ∃ e : ℕ → {q // IsRecord dn q}, Function.Bijective e ∧
    (Monotone fun i => beta m dn lam (e i)) ∧ (∀ i j, i < j → Sep (fun L k => approx m dn lam L (e k)) i j) ∧
    ∀ i, (∃ (N : ℕ) (C : ℝ), ∀ᶠ c in 𝓝[>] (0 : ℝ),
      |sigma m (dn / 2) lam (Even dn) c i - approx m dn lam (len c) (e i)| ≤ C * len c ^ N * Real.exp (-len c)) ∧
      ∀ᶠ c in 𝓝[>] (0 : ℝ), sigma m (dn / 2) lam (Even dn) c i < sigma m (dn / 2) lam (Even dn) c (i + 1) := by
  obtain ⟨e, he, hm, hsep⟩ := exists_records (m := m) (dn := dn) (lam := lam) hpar
  refine ⟨e, he, hm, hsep, count (Z := fun L k => approx m dn lam L (e k)) len_atTop ?_ (tendsto_beta he hm) (fun k => tendsto_approx _)
    (fun k => ?_) hsep fun k => ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with c hc using (sigma_isSingularList hpar hc).1
  · rw [← endLevel_eq he hm k]
    exact low_levels hpar hmn k
  · obtain ⟨N, C, h⟩ := exact_level hpar hmn (e k).2
    refine ⟨N, C, ?_⟩
    filter_upwards [h, self_mem_nhdsWithin] with c hs hc
    obtain ⟨s, hs0, hs1, hs2⟩ := hs
    obtain ⟨j, hj⟩ := mem_of_isSingular (sigma_isSingularList hpar hc) hs0 hs1
    exact ⟨j, by rwa [hj]⟩

lemma exists_Ioo {P : ℝ → Prop} (h : ∀ᶠ c in 𝓝[>] (0 : ℝ), P c) : ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀, P c := by
  obtain ⟨u, hu, h1⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h
  exact ⟨u, hu, fun c hc => h1 hc⟩

lemma range_records {e : ℕ → {q // IsRecord dn q}} (he : Function.Bijective e) : range (fun i => (e i : ℕ × ℕ)) = {x | IsRecord dn x} := by
  rw [show (fun i => (e i : ℕ × ℕ)) = Subtype.val ∘ e from rfl, he.2.range_comp, Subtype.range_coe_subtype]

/-- The expansion of the phase at zero: there is no quadratic term. -/
lemma phase_cubic (D : Fin 3 → ℝ) (r : ℝ) : ∃ a K : ℝ, Tendsto (phaseDeriv D r) (𝓝[>] 0) (𝓝 a) ∧ 0 < K ∧
    ∀ᶠ p in 𝓝 0, |phase D r p - a * p| ≤ K * |p| ^ 3 := by
  obtain ⟨g, h1, h2, h3, h4⟩ := PhaseAux.exists_odd_extension D r
  obtain ⟨s, hs⟩ := h1 0
  have h5 := hs.isBigO_sub_partialSum_pow 3
  obtain ⟨K, hK, h6⟩ := h5.exists_pos
  have h7 := h6.bound
  have h8 : ∀ᶠ p : ℝ in 𝓝 0, ‖g (0 + -p) - s.partialSum 3 (-p)‖ ≤ K * ‖‖-p‖ ^ 3‖ := by
    have h9 : Tendsto (fun p : ℝ => -p) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg (G := ℝ)).tendsto 0
    exact h9.eventually h7
  have hsum : ∀ p : ℝ, s.partialSum 3 p = s.coeff 0 + p * s.coeff 1 + p ^ 2 * s.coeff 2 := fun p => by
    simp [FormalMultilinearSeries.partialSum, Finset.sum_range_succ]
  refine ⟨deriv g 0, K, ?_, hK, ?_⟩
  · refine ((h1 0).deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp using (h4 p (ne_of_gt hp)).deriv
  · filter_upwards [h7, h8] with p h9 h10
    rw [hsum, zero_add] at h9 h10
    rw [h2] at h10
    simp only [Real.norm_eq_abs, abs_neg, abs_pow, abs_abs] at h9 h10
    rw [h3, hs.deriv]
    change |g p - s.coeff 1 * p| ≤ _
    rw [abs_le] at h9 h10 ⊢
    constructor <;> nlinarith [h9.1, h9.2, h10.1, h10.2]

/-- The effective length for the approximate level. -/
lemma approx_effective {q : ℕ × ℕ} (hq : IsRecord dn q) : ∃ C : ℝ, ∀ᶠ L in atTop,
    |beta m dn lam q / approx m dn lam L q - (L + slope m dn lam q.1)| ≤ C / L ^ 2 := by
  obtain ⟨a, K, h1, hK, h2⟩ := phase_cubic (triple m dn lam) (q.1 / 2)
  have ha : slope m dn lam q.1 = a := h1.limUnder_eq
  obtain ⟨M, hM, h3⟩ := approx_root (m := m) (dn := dn) (lam := lam) q
  have hT := target_pos (m := m) (dn := dn) (lam := lam) q
  obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨K * (2 * target m dn lam q) ^ 2, ?_⟩
  filter_upwards [h3, eventually_gt_atTop 0, eventually_gt_atTop (M / target m dn lam q), eventually_gt_atTop (2 * target m dn lam q / δ)]
    with L hs hL hL1 hL2
  obtain ⟨p, hp, h5, h6, h7⟩ := hs
  have hR : (q.1 : ℝ) ≠ 0 := by exact_mod_cast hq.1.ne'
  rw [div_lt_iff₀ hT] at hL1
  rw [div_lt_iff₀ hδ] at hL2
  have h8 : M / L ≤ target m dn lam q := by
    rw [div_le_iff₀ hL]
    linarith
  have h9 : p ≤ 2 * target m dn lam q / L := by
    rw [le_div_iff₀ hL]
    linarith [(abs_le.1 (h7.trans h8)).2]
  have h10 : p < δ := lt_of_mul_lt_mul_right (((le_div_iff₀ hL).1 h9).trans_lt (by linarith)) hL.le
  have h11 := h4 (y := p) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hp.1])
  rw [abs_of_pos hp.1] at h11
  have hp0 := hp.1.ne'
  rw [ha, h5, beta_eq, mul_div_mul_left _ _ hR, ← h6,
    show (p * L + phase (triple m dn lam) (q.1 / 2) p) / p - (L + a) = (phase (triple m dn lam) (q.1 / 2) p - a * p) / p by field_simp; ring,
    abs_div, abs_of_pos hp.1, div_le_iff₀ hp.1]
  have h12 : p ^ 2 ≤ (2 * target m dn lam q / L) ^ 2 := pow_le_pow_left₀ hp.1.le h9 2
  rw [div_pow] at h12
  calc _ ≤ K * p ^ 3 := h11
    _ = K * p ^ 2 * p := by ring
    _ ≤ _ := by
      rw [h6, mul_div_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 hK.le) hp.1.le

/-- The effective length for a number close to the approximate level. -/
lemma sigma_effective {q : ℕ × ℕ} (hq : IsRecord dn q) {s : ℝ → ℝ} {N : ℕ} {C : ℝ}
    (hs : ∀ᶠ c in 𝓝[>] (0 : ℝ), |s c - approx m dn lam (len c) q| ≤ C * len c ^ N * Real.exp (-len c)) :
    ∃ C' : ℝ, ∀ᶠ c in 𝓝[>] (0 : ℝ), |beta m dn lam q / s c - (len c + slope m dn lam q.1)| ≤ C' / len c ^ 2 := by
  obtain ⟨K, hK⟩ := approx_effective (m := m) (lam := lam) hq
  have hb := beta_pos (m := m) (lam := lam) hq
  set b := beta m dn lam q with hbdef
  refine ⟨1 + K, ?_⟩
  filter_upwards [hs, len_atTop.eventually hK, len_atTop.eventually_gt_atTop 0,
    len_atTop.eventually ((tendsto_approx (m := m) (dn := dn) (lam := lam) q).eventually_const_lt (show b / 2 < beta m dn lam q by linarith)),
    len_atTop.eventually (eventually_small C N 1 (show 0 < b / 4 by linarith)),
    len_atTop.eventually (eventually_small (8 / b * C) (N + 2) 2 one_pos)] with c h1 h2 hL h3 h4 h5
  set L := len c
  set y := approx m dn lam L q
  have h6 : b / 2 / L < y := (div_lt_iff₀ hL).2 (by linarith)
  have h7 : b / 4 / L < s c := by
    rw [pow_one] at h4
    have h8 := (abs_le.1 h1).1
    have h9 : b / 4 / L + b / 4 / L = b / 2 / L := by ring
    linarith
  have hy : 0 < y := lt_trans (by positivity) h6
  have hs0 : 0 < s c := lt_trans (by positivity) h7
  have h8 : |b / s c - b / y| ≤ 1 / L ^ 2 := by
    rw [show b / s c - b / y = b * (y - s c) / (s c * y) by field_simp, abs_div, abs_mul, abs_of_pos hb, abs_of_pos (mul_pos hs0 hy),
      abs_sub_comm, div_le_iff₀ (mul_pos hs0 hy)]
    have h9 : b / 4 / L * (b / 2 / L) ≤ s c * y := mul_le_mul h7.le h6.le (by positivity) hs0.le
    have h10 : b * |s c - y| ≤ b * (C * L ^ N * Real.exp (-L)) := mul_le_mul_of_nonneg_left h1 hb.le
    rw [lt_div_iff₀ (by positivity)] at h5
    calc _ ≤ b * (C * L ^ N * Real.exp (-L)) := h10
      _ = 8 / b * C * L ^ (N + 2) * Real.exp (-L) * L ^ 2 * (b ^ 2 / 8 / L ^ 4) := by
        rw [pow_add]
        field_simp
      _ ≤ 1 * (b ^ 2 / 8 / L ^ 4) := mul_le_mul_of_nonneg_right h5.le (by positivity)
      _ = 1 / L ^ 2 * (b / 4 / L * (b / 2 / L)) := by
        field_simp
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h9 (by positivity)
  calc _ = |(b / s c - b / y) + (b / y - (L + slope m dn lam q.1))| := by rw [sub_add_sub_cancel]
    _ ≤ 1 / L ^ 2 + K / L ^ 2 := (abs_add_le _ _).trans (add_le_add h8 h2)
    _ = _ := by ring

end PhaseRule.Rule
