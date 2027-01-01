/-
"Two Reflections at Fixed Common Spin", the low levels, part 10: families of sequences that vary slowly on the logarithmic scale. Along an ultrafilter they have a
continuous limit on `[0, 1]`, uniformly between the rows `M^η` and `M^(1-η)`.
-/
import TwoReflections.LowSup

namespace TwoReflections.Low

open Real Filter Topology Set

variable {I : Type*} {U : Ultrafilter I} {S : ℕ} {M : I → ℝ}

/-- Bounded, and slowly varying on the scale `log N / log M`. -/
structure Slow (U : Ultrafilter I) (S : ℕ) (M : I → ℝ) (u : I → ℕ → ℝ) : Prop where
  bd : ∃ C, ∀ᶠ i in U, ∀ k, rk S k ≤ M i / 2 → |u i k| ≤ C
  osc : ∀ ε > 0, ∃ δ > 0, ∀ η > 0, ∀ᶠ i in U, ∀ k k', k ≤ k' → η * log (M i) ≤ log (rk S k) → log (rk S k') ≤ (1 - η) * log (M i) →
    log (rk S k') - log (rk S k) ≤ δ * log (M i) → |u i k' - u i k| ≤ ε

/-- The row at the place `s`. -/
noncomputable def at_ (M : I → ℝ) (i : I) (s : ℝ) : ℕ := ⌊exp (s * log (M i))⌋₊

lemma tendsto_at (hM : Tendsto M U atTop) {s : ℝ} (hs : 0 < s) : Tendsto (fun i => log (rk S (at_ M i s)) / log (M i)) U (𝓝 s) := by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  have h1 : Tendsto (fun i => log (S / 4 + 2) / log (M i)) U (𝓝 0) := tendsto_const_nhds.div_atTop hL
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := s)) (by simpa using h1.const_add s) ?_ ?_
  · filter_upwards [hL.eventually_gt_atTop 0] with i h
    rw [le_div_iff₀ h, le_log_iff_exp_le (rk_pos _ _)]
    have := Nat.lt_floor_add_one (exp (s * log (M i)))
    unfold rk at_; linarith [(Nat.cast_nonneg S : (0 : ℝ) ≤ S)]
  · filter_upwards [hL.eventually_gt_atTop 0] with i h
    rw [div_le_iff₀ h, add_mul, div_mul_cancel₀ _ h.ne', log_le_iff_le_exp (rk_pos _ _), exp_add, exp_log (by positivity)]
    have h1 := Nat.floor_le (exp_pos (s * log (M i))).le
    have h2 : 1 ≤ exp (s * log (M i)) := one_le_exp (by positivity)
    have h3 : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    unfold rk at_
    nlinarith [mul_nonneg h3 (sub_nonneg.2 h2)]

/-- Rows inside are below `M / 2`. -/
lemma inside (hM : Tendsto M U atTop) {η : ℝ} (hη : 0 < η) : ∀ᶠ i in U, ∀ k, log (rk S k) ≤ (1 - η) * log (M i) → rk S k ≤ M i / 2 := by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  filter_upwards [hL.eventually_ge_atTop (log 2 / η), hM.eventually_gt_atTop 0] with i h1 h2 k h3
  rw [div_le_iff₀ hη] at h1
  have h4 : log (rk S k) ≤ log (M i / 2) := by rw [log_div h2.ne' two_ne_zero]; linarith
  exact (log_le_log_iff (rk_pos _ _) (by positivity)).1 h4

/-- A uniformly continuous function on `(0, 1)` extends. -/
lemma extend_uc {f : ℝ → ℝ} (hucO : UniformContinuousOn f (Ioo 0 1)) : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ s ∈ Ioo (0 : ℝ) 1, g s = f s := by
  have hend : ∀ {l : Filter ℝ} [l.NeBot], Cauchy l → l ≤ 𝓟 (Ioo 0 1) → ∃ y, Tendsto f l (𝓝 y) := fun {l} _ h1 h2 =>
    cauchy_map_iff_exists_tendsto.1 (h1.map_of_le hucO h2)
  obtain ⟨y₀, hy₀⟩ := hend (l := 𝓝[>] (0 : ℝ)) (cauchy_nhds.mono nhdsWithin_le_nhds) (le_principal_iff.2 (Ioo_mem_nhdsGT one_pos))
  obtain ⟨y₁, hy₁⟩ := hend (l := 𝓝[<] (1 : ℝ)) (cauchy_nhds.mono nhdsWithin_le_nhds) (le_principal_iff.2 (Ioo_mem_nhdsLT one_pos))
  have hc := continuousOn_Icc_extendFrom_Ioo hucO.continuousOn hy₀ hy₁
  have hg : ∀ s ∈ Ioo (0 : ℝ) 1, extendFrom (Ioo 0 1) f s = f s := fun s hs =>
    extendFrom_eq (by rw [closure_Ioo zero_ne_one]; exact Ioo_subset_Icc_self hs) ((hucO.continuousOn s hs).tendsto)
  refine ⟨IccExtend zero_le_one ((Set.Icc (0 : ℝ) 1).restrict (extendFrom (Ioo 0 1) f)), (continuousOn_iff_continuous_restrict.1 hc).Icc_extend', fun s hs => ?_⟩
  rw [IccExtend_of_mem _ _ (Ioo_subset_Icc_self hs)]; exact hg s hs

/-- The pointwise limits, with a common modulus of continuity. -/
lemma Slow.pointwise {u : I → ℕ → ℝ} (h : Slow U S M u) (hM : Tendsto M U atTop) : ∃ f : ℝ → ℝ,
    (∀ s ∈ Ioo (0 : ℝ) 1, ∀ η > 0, η < s → η < 1 - s → ∀ᶠ i in U, η * log (M i) ≤ log (rk S (at_ M i s)) ∧ log (rk S (at_ M i s)) ≤ (1 - η) * log (M i)) ∧
    (∀ s ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => u i (at_ M i s)) U (𝓝 (f s))) ∧
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, s ≤ t → t - s < δ → |f t - f s| ≤ ε := by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  obtain ⟨C, hC⟩ := h.bd
  -- the pointwise limits
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ η > 0, η < s → η < 1 - s → ∀ᶠ i in U, η * log (M i) ≤ log (rk S (at_ M i s)) ∧ log (rk S (at_ M i s)) ≤ (1 - η) * log (M i) :=
    fun s hs η _ h1 h2 => by
      filter_upwards [(tendsto_at (S := S) hM hs.1).eventually (lt_mem_nhds h1), (tendsto_at (S := S) hM hs.1).eventually (gt_mem_nhds (show s < 1 - η by linarith)),
        hL.eventually_gt_atTop 0] with i h3 h4 h5
      exact ⟨((lt_div_iff₀ h5).1 h3).le, ((div_lt_iff₀ h5).1 h4).le⟩
  have hlim : ∀ s ∈ Ioo (0 : ℝ) 1, ∃ y, Tendsto (fun i => u i (at_ M i s)) U (𝓝 y) := fun s hs => by
    have hη : 0 < min s (1 - s) / 2 := half_pos (lt_min hs.1 (by linarith [hs.2]))
    have h1 : ∀ᶠ i in U, u i (at_ M i s) ∈ Icc (-C) C := by
      filter_upwards [hC, inside (S := S) hM hη, hin s hs _ hη (by linarith [min_le_left s (1 - s)]) (by linarith [min_le_right s (1 - s)])] with i h1 h2 h3
      exact abs_le.1 (h1 _ (h2 _ h3.2))
    obtain ⟨y, -, hy⟩ := isCompact_Icc.ultrafilter_le_nhds (U.map fun i => u i (at_ M i s)) (le_principal_iff.2 h1)
    exact ⟨y, hy⟩
  choose! f hf using hlim
  refine ⟨f, hin, hf, ?_⟩
  -- equicontinuity of the limits
  intro ε hε
  obtain ⟨δ, hδ, h1⟩ := h.osc ε hε
  refine ⟨δ, hδ, fun s hs t ht hst hd => ?_⟩
  refine le_of_tendsto ((hf t ht).sub (hf s hs)).abs ?_
  have hη : 0 < min s (1 - t) / 2 := half_pos (lt_min hs.1 (by linarith [ht.2]))
  have a1 := min_le_left s (1 - t)
  have a2 := min_le_right s (1 - t)
  filter_upwards [h1 _ hη, hin s hs _ hη (by linarith) (by linarith), hin t ht _ hη (by linarith) (by linarith),
    ((tendsto_at (S := S) hM ht.1).sub (tendsto_at (S := S) hM hs.1)).eventually (gt_mem_nhds hd), hL.eventually_gt_atTop 0] with i h2 h3 h4 h5 h6
  rw [← sub_div, div_lt_iff₀ h6] at h5
  refine h2 _ _ ?_ h3.1 h4.2 h5.le
  exact Nat.floor_le_floor (exp_le_exp.2 (mul_le_mul_of_nonneg_right hst h6.le))

/-- **The limit** of a slowly varying family. -/
theorem Slow.exists_limit {u : I → ℕ → ℝ} (h : Slow U S M u) (hM : Tendsto M U atTop) : ∃ g : ℝ → ℝ, Continuous g ∧ ∀ ε > 0, ∀ η > 0, ∀ᶠ i in U, ∀ k,
    η * log (M i) ≤ log (rk S k) → log (rk S k) ≤ (1 - η) * log (M i) → |u i k - g (log (rk S k) / log (M i))| ≤ ε := by
  have hL : Tendsto (fun i => log (M i)) U atTop := tendsto_log_atTop.comp hM
  obtain ⟨f, hin, hf, huc⟩ := h.pointwise hM
  have hucO : UniformContinuousOn f (Ioo 0 1) := by
    rw [Metric.uniformContinuousOn_iff]
    intro ε hε
    obtain ⟨δ, hδ, h1⟩ := huc (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun s hs t ht hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    rcases le_total s t with h2 | h2
    · rw [abs_sub_comm]; exact (h1 s hs t ht h2 (by rw [abs_sub_comm] at hd; exact (le_abs_self _).trans_lt hd)).trans_lt (half_lt_self hε)
    · exact (h1 t ht s hs h2 ((le_abs_self _).trans_lt hd)).trans_lt (half_lt_self hε)
  obtain ⟨g, hgc, hg'⟩ := extend_uc hucO
  refine ⟨g, hgc, fun ε hε η hη => ?_⟩
  -- a finite net
  obtain ⟨δ, hδ, h1⟩ := h.osc (ε / 3) (by positivity)
  obtain ⟨δ', hδ', h2⟩ := huc (ε / 3) (by positivity)
  obtain ⟨n, hn⟩ := exists_nat_gt (2 / min δ δ' + 2)
  have hdd : 0 < min δ δ' := lt_min hδ hδ'
  have hn2 : (2 : ℝ) < n := by have : 0 < 2 / min δ δ' := by positivity
                               linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hnd : 2 / (n : ℝ) < min δ δ' := by
    rw [div_lt_iff₀ hn0]
    have : 2 / min δ δ' < n := by linarith
    rwa [div_lt_iff₀ hdd, mul_comm] at this
  have hj : ∀ j ∈ Finset.Ico 1 n, ((j : ℝ) / n) ∈ Ioo (0 : ℝ) 1 := fun j hj => by
    rw [Finset.mem_Ico] at hj
    exact ⟨div_pos (by exact_mod_cast hj.1) hn0, (div_lt_one hn0).2 (by exact_mod_cast hj.2)⟩
  set η' := min η (1 / (2 * n)) with hη'
  have hη'0 : 0 < η' := lt_min hη (by positivity)
  have net : ∀ᶠ i in U, ∀ j ∈ Finset.Ico 1 n, |u i (at_ M i (j / n)) - f (j / n)| ≤ ε / 3 ∧ (η' * log (M i) ≤ log (rk S (at_ M i (j / n))) ∧
      log (rk S (at_ M i (j / n))) ≤ (1 - η') * log (M i)) ∧ |log (rk S (at_ M i (j / n))) / log (M i) - j / n| ≤ 1 / (2 * n) := by
    rw [Filter.eventually_all_finset]
    intro j hj'
    have h3 := hj j hj'
    rw [Finset.mem_Ico] at hj'
    have e1 : 1 / (2 * (n : ℝ)) < j / n := by
      rw [div_lt_div_iff₀ (by positivity) hn0]; have : (1 : ℝ) ≤ j := by exact_mod_cast hj'.1
      nlinarith
    have e2 : 1 / (2 * (n : ℝ)) < 1 - j / n := by
      rw [one_sub_div hn0.ne', div_lt_div_iff₀ (by positivity) hn0]; have : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj'.2
      nlinarith
    refine ((Metric.tendsto_nhds.1 (hf _ h3) (ε / 3) (by positivity)).mono fun i hi => hi.le).and ((hin _ h3 η' hη'0 ((min_le_right _ _).trans_lt e1) ((min_le_right _ _).trans_lt e2)).and
      ((Metric.tendsto_nhds.1 (tendsto_at (S := S) hM h3.1) (1 / (2 * n)) (by positivity)).mono fun i hi => hi.le))
  filter_upwards [net, h1 η' hη'0, hL.eventually_gt_atTop 0] with i h3 h4 hL0 k h5 h6
  set x := log (rk S k) / log (M i) with hx
  have hxL : x * log (M i) = log (rk S k) := div_mul_cancel₀ _ hL0.ne'
  have hx0 : η ≤ x := (le_div_iff₀ hL0).2 h5
  have hx1 : x ≤ 1 - η := (div_le_iff₀ hL0).2 h6
  have hxI : x ∈ Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the nearest point of the net
  obtain ⟨j, hjn, hjx⟩ : ∃ j ∈ Finset.Ico 1 n, |x - j / n| ≤ 1 / n := by
    have h7 : 0 ≤ x * n := mul_nonneg hxI.1.le hn0.le
    have h8 := Nat.floor_le h7
    have h9 := Nat.lt_floor_add_one (x * n)
    have h10 : x * n < n := by nlinarith [hxI.2]
    have h11 : ⌊x * n⌋₊ < n := by exact_mod_cast h8.trans_lt h10
    have h12 : 2 < n := by exact_mod_cast hn2
    rcases Nat.eq_zero_or_pos ⌊x * n⌋₊ with h0 | h0
    · refine ⟨1, Finset.mem_Ico.2 ⟨le_rfl, by omega⟩, ?_⟩
      rw [h0] at h9; push_cast at h9 ⊢
      rw [show x - 1 / n = (x * n - 1) / n by field_simp, abs_div, abs_of_pos hn0]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hn0.le
    · refine ⟨⌊x * n⌋₊, Finset.mem_Ico.2 ⟨h0, h11⟩, ?_⟩
      rw [show x - ⌊x * n⌋₊ / n = (x * n - ⌊x * n⌋₊) / n by field_simp, abs_div, abs_of_pos hn0]
      exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith, by linarith⟩) hn0.le
  obtain ⟨h7, h8, h9⟩ := h3 j hjn
  rw [hg' x hxI]
  have k0 : ∀ a b : ℝ, |a| ≤ b ↔ -b ≤ a ∧ a ≤ b := fun a b => abs_le
  have ha := (k0 _ _).1 hjx
  have hb := (k0 _ _).1 h9
  have hc1 : 1 / (2 * (n : ℝ)) ≤ 1 / n := one_div_le_one_div_of_le hn0 (by linarith)
  have hc2 : 2 / (n : ℝ) = 1 / n + 1 / n := by ring
  have hd1 := hnd.trans_le (min_le_left _ _)
  have hd2 := hnd.trans_le (min_le_right _ _)
  set x' := log (rk S (at_ M i (j / n))) / log (M i) with hx'
  have hxL' : x' * log (M i) = log (rk S (at_ M i (j / n))) := div_mul_cancel₀ _ hL0.ne'
  have t1 : |u i k - u i (at_ M i (j / n))| ≤ ε / 3 := by
    have g1 : η' * log (M i) ≤ log (rk S k) := (mul_le_mul_of_nonneg_right (min_le_left _ _) hL0.le).trans h5
    have g2 : log (rk S k) ≤ (1 - η') * log (M i) := h6.trans (mul_le_mul_of_nonneg_right (by linarith [min_le_left η (1 / (2 * (n : ℝ)))]) hL0.le)
    rcases le_total k (at_ M i (j / n)) with h10 | h10
    · rw [abs_sub_comm]
      refine h4 _ _ h10 g1 h8.2 ?_
      rw [← hxL, ← hxL', ← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
    · refine h4 _ _ h10 h8.1 g2 ?_
      rw [← hxL, ← hxL', ← sub_mul]; exact mul_le_mul_of_nonneg_right (by linarith) hL0.le
  have hpn : 0 < 1 / (n : ℝ) := by positivity
  have t2 : |f (j / n) - f x| ≤ ε / 3 := by
    rcases le_total x (j / n) with h10 | h10
    · exact h2 _ hxI _ (hj j hjn) h10 (by linarith)
    · rw [abs_sub_comm]; exact h2 _ (hj j hjn) _ hxI h10 (by linarith)
  have b1 := (k0 _ _).1 t1
  have b2 := (k0 _ _).1 t2
  have b3 := (k0 _ _).1 h7
  exact (k0 _ _).2 ⟨by linarith, by linarith⟩

end TwoReflections.Low
