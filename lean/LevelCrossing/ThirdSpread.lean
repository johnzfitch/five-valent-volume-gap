/-
"A Crossing at the Bottom of the Strip" (`crossing.tex`), Lemma 2.1: a pair that vanishes near one line vanishes everywhere.
-/
import LevelCrossing.ThirdStep

namespace LevelCrossing.ThirdSpread

open HalfStrip Set Filter Topology MeasureTheory ThirdPot ThirdBasis ThirdEvo ThirdStep

variable {L σ : ℝ} {F G : H}

/-- The integral of a nonnegative function that is small against its own integral vanishes. -/
theorem small_zero {n : ℝ → ℝ} {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hBA : B ⊆ A) (hn : ∀ s, 0 ≤ n s) (hi : IntegrableOn n A)
    (h0 : ∀ᵐ s, s ∈ A \ B → n s = 0) (hm : volume B ≠ ⊤) {c : ℝ} (hc : c * volume.real B ≤ 1 / 2) (h : ∀ᵐ s, s ∈ B → n s ≤ c * ∫ u in A, n u) :
    ∀ᵐ s, s ∈ A → n s = 0 := by
  set M := ∫ u in A, n u with hM
  have hM0 : 0 ≤ M := integral_nonneg hn
  have e : M = ∫ u in B, n u := by
    rw [hM, ← setIntegral_eq_of_subset_of_ae_diff_eq_zero hA.nullMeasurableSet hBA h0]
  have h1 : ∫ u in B, n u ≤ ∫ u in B, c * M := by
    refine setIntegral_mono_ae_restrict (hi.mono_set hBA) (integrableOn_const hm) ?_
    exact (ae_restrict_iff' hB).2 h
  rw [setIntegral_const, smul_eq_mul, ← e] at h1
  have h2 : M = 0 := by nlinarith
  have h3 := (setIntegral_eq_zero_iff_of_nonneg_ae (.of_forall hn) hi).1 h2
  exact (ae_restrict_iff' hA).1 h3

/-- From one line where the pair vanishes. -/
theorem from_line {z f : ℕ → ℝ} {K a b : ℝ} (hK : 0 ≤ K)
    (hstep : ∀ x y : ℝ, a ≤ x → x < y → y ≤ b → Good L σ F G z f x → Good L σ F G z f y → ∀ n, ∑ j ∈ Finset.range n,
      ((fr j * (co false F j y - co false F j x)) ^ 2 + (fr j * (co true G j y - co true G j x)) ^ 2) ≤ K * (y - x) * ∫ s in Icc x y, mass F G s)
    {s₀ s x y : ℝ} (hx1 : 0 < x) (hx : a ≤ x) (hy : y ≤ b) (h0 : s₀ ∈ Icc x y) (hs : s ∈ Icc x y) (g0 : Good L σ F G z f s₀) (gs : Good L σ F G z f s)
    (hz : mass F G s₀ = 0) : mass F G s ≤ 4 * (K * (b - a)) * ∫ u in Icc x y, mass F G u := by
  have hx0 : ∀ u ∈ Icc (min s₀ s) (max s₀ s), u ∈ Icc x y := fun u hu => ⟨(le_min h0.1 hs.1).trans hu.1, hu.2.trans (max_le h0.2 hs.2)⟩
  have hab : 0 ≤ b - a := by linarith [h0.1, h0.2]
  have hpos : 0 < min s₀ s := lt_min g0.pos gs.pos
  have hW0 : 0 ≤ ∫ u in Icc x y, mass F G u := integral_nonneg fun u => mass_nonneg F G u
  have c0 : ∀ j, co false F j s₀ ^ 2 + co true G j s₀ ^ 2 = 0 := fun j => by
    have h1 := g0.sum
    rw [hz, mul_zero] at h1
    exact congrFun ((hasSum_zero_iff_of_nonneg fun j => by positivity).1 h1) j
  have cF : ∀ j, co false F j s₀ = 0 := fun j => by nlinarith [c0 j, sq_nonneg (co false F j s₀), sq_nonneg (co true G j s₀)]
  have cG : ∀ j, co true G j s₀ = 0 := fun j => by nlinarith [c0 j, sq_nonneg (co false F j s₀), sq_nonneg (co true G j s₀)]
  have key : ∀ n, ∑ j ∈ Finset.range n, (co false F j s ^ 2 + co true G j s ^ 2) ≤ 4 * (K * (b - a)) * ∫ u in Icc x y, mass F G u := fun n => by
    have hle : ∑ j ∈ Finset.range n, (co false F j s ^ 2 + co true G j s ^ 2) ≤
        4 * ∑ j ∈ Finset.range n, ((fr j * co false F j s) ^ 2 + (fr j * co true G j s) ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have h1 : 1 ≤ 4 * fr j ^ 2 := by nlinarith [fr_ge j]
      nlinarith [mul_le_mul_of_nonneg_right h1 (add_nonneg (sq_nonneg (co false F j s)) (sq_nonneg (co true G j s)))]
    have hW : ∀ u v : ℝ, x ≤ u → 0 < u → v ≤ y → u ≤ v → K * (v - u) * ∫ w in Icc u v, mass F G w ≤ K * (b - a) * ∫ w in Icc x y, mass F G w := fun u v hu hu0 hv huv => by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hK) ?_ (integral_nonneg fun u => mass_nonneg F G u) (mul_nonneg hK hab)
      exact setIntegral_mono_set ((mass_int F G).mono_set fun w hw => hx1.trans_le hw.1) (.of_forall fun w => mass_nonneg F G w)
        (Icc_subset_Icc hu hv).eventuallyLE
    rcases lt_trichotomy s₀ s with h | h | h
    · have h1 := hstep s₀ s (hx.trans h0.1) h (hs.2.trans hy) g0 gs n
      simp only [cF, cG, sub_zero] at h1
      have h2 := hW s₀ s h0.1 g0.pos hs.2 h.le
      linarith
    · subst h
      simp only [c0, Finset.sum_const_zero]
      exact mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg hK hab)) hW0
    · have h1 := hstep s s₀ (hx.trans hs.1) h (h0.2.trans hy) gs g0 n
      simp only [cF, cG, zero_sub, mul_neg, neg_sq] at h1
      have h2 := hW s s₀ hs.1 gs.pos h0.2 h.le
      linarith
  have h3 := le_of_tendsto' gs.sum.tendsto_sum_nat key
  have h4 := mass_nonneg F G s
  nlinarith [Real.pi_gt_three]

/-- **From a small interval to a large one.** -/
theorem spread (hL : 11.3525 ≤ L) {z f : ℕ → ℝ} (hg : ∀ᵐ s, s ∈ Ioi (0 : ℝ) → Good L σ F G z f s) {a b x₀ y₀ : ℝ} (ha : 0 < a) (hx : a ≤ x₀) (hxy : x₀ < y₀)
    (hy : y₀ ≤ b) (h0 : ∀ᵐ s, s ∈ Icc x₀ y₀ → mass F G s = 0) : ∀ᵐ s, s ∈ Icc a b → mass F G s = 0 := by
  obtain ⟨K, hK, hstep⟩ := step (b := b) hL F G z f ha
  set C := 4 * (K * (b - a)) with hC
  have hab : 0 < b - a := by linarith
  have hC0 : 0 ≤ C := by positivity
  set h := 1 / (4 * (C + 1)) with hh
  have hh0 : 0 < h := by positivity
  obtain ⟨s₀, g0, z0, hs0⟩ : ∃ s₀, Good L σ F G z f s₀ ∧ mass F G s₀ = 0 ∧ s₀ ∈ Icc x₀ y₀ := by
    haveI : NeBot (ae (volume.restrict (Icc x₀ y₀))) := by
      rw [ae_neBot, Ne, Measure.restrict_eq_zero, Real.volume_Icc, ENNReal.ofReal_eq_zero, not_le]; linarith
    have h1 : ∀ᵐ s ∂volume.restrict (Icc x₀ y₀), Good L σ F G z f s ∧ mass F G s = 0 ∧ s ∈ Icc x₀ y₀ := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hg, h0] with s h1 h2 hs
      exact ⟨h1 (ha.trans_le (hx.trans hs.1)), h2 hs, hs⟩
    exact h1.exists
  have ind : ∀ k : ℕ, ∀ᵐ s, s ∈ Icc (max a (x₀ - k * h)) (min b (y₀ + k * h)) → mass F G s = 0 := fun k => by
    induction k with
    | zero => simpa [max_eq_right hx, min_eq_right hy] using h0
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k * h := by positivity
      set u := max a (x₀ - k * h) with hu
      set v := min b (y₀ + k * h) with hv
      set u' := max a (x₀ - (k + 1 : ℕ) * h) with hu'
      set v' := min b (y₀ + (k + 1 : ℕ) * h) with hv'
      have a1 : u ≤ u' + h := by
        rw [hu, hu']; push_cast
        exact max_le (by linarith [le_max_left a (x₀ - (k + 1) * h)]) (by linarith [le_max_right a (x₀ - (k + 1) * h)])
      have a2 : v' ≤ v + h := by
        rw [hv, hv']; push_cast
        rw [← min_add_add_right]
        exact min_le_min (by linarith) (by linarith)
      have a3 : u' ≤ u := by rw [hu, hu']; push_cast; exact max_le_max le_rfl (by linarith)
      have a4 : v ≤ v' := by rw [hv, hv']; push_cast; exact min_le_min le_rfl (by linarith)
      have a5 : u ≤ x₀ := max_le hx (by linarith)
      have a6 : y₀ ≤ v := le_min hy (by linarith)
      have a7 : a ≤ u' := le_max_left _ _
      have a8 : v' ≤ b := min_le_left _ _
      have hpos : 0 < u' := ha.trans_le a7
      refine small_zero (B := Icc u' u ∪ Icc v v') (c := C) measurableSet_Icc (measurableSet_Icc.union measurableSet_Icc)
        (union_subset (Icc_subset_Icc le_rfl (by linarith)) (Icc_subset_Icc (by linarith) le_rfl)) (mass_nonneg F G)
        ((mass_int F G).mono_set fun s hs => hpos.trans_le hs.1) ?_ ?_ ?_ ?_
      · filter_upwards [ih] with s h1 hs
        refine h1 ⟨?_, ?_⟩
        · by_contra h2
          exact hs.2 (Or.inl ⟨hs.1.1, (not_le.1 h2).le⟩)
        · by_contra h2
          exact hs.2 (Or.inr ⟨(not_le.1 h2).le, hs.1.2⟩)
      · exact ((measure_union_le _ _).trans_lt (by rw [Real.volume_Icc, Real.volume_Icc]; exact ENNReal.add_lt_top.2 ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)).ne
      · have h1 : volume.real (Icc u' u ∪ Icc v v') ≤ h + h := (measureReal_union_le _ _).trans (by
          rw [Real.volume_real_Icc_of_le a3, Real.volume_real_Icc_of_le a4]; linarith)
        refine (mul_le_mul_of_nonneg_left h1 hC0).trans ?_
        rw [hh, ← two_mul, show C * (2 * (1 / (4 * (C + 1)))) = C / (C + 1) * (1 / 2) by field_simp; ring]
        have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
        linarith
      · filter_upwards [hg] with s h1 hs
        have h2 : s ∈ Icc u' v' := hs.elim (fun h => ⟨h.1, by linarith [h.2]⟩) (fun h => ⟨by linarith [h.1], h.2⟩)
        exact from_line hK hstep hpos a7 a8 ⟨by linarith [hs0.1], by linarith [hs0.2]⟩ h2 g0 (h1 (hpos.trans_le h2.1)) z0
  obtain ⟨k, hk⟩ := exists_nat_ge ((b - a) / h)
  rw [div_le_iff₀ hh0] at hk
  have := ind k
  rwa [max_eq_left (by linarith), min_eq_left (by linarith)] at this

/-- **A pair that vanishes near one line is zero.** -/
theorem spread_all (hL : 11.3525 ≤ L) (h : CutPair L σ F G) {x₀ y₀ : ℝ} (hx0 : 0 < x₀) (hxy : x₀ < y₀) (h0 : ∀ᵐ s, s ∈ Icc x₀ y₀ → mass F G s = 0) : False := by
  obtain ⟨z, f, hg⟩ := exists_good hL h
  have h1 : ∀ᵐ s, s ∈ Ioi (0 : ℝ) → mass F G s = 0 := by
    have h2 : ∀ n : ℕ, ∀ᵐ s, s ∈ Icc (x₀ / (n + 1)) (y₀ + n) → mass F G s = 0 := fun n => by
      have hn : (0 : ℝ) ≤ n := n.cast_nonneg
      exact spread hL hg (by positivity) (div_le_self hx0.le (by linarith)) hxy (by linarith) h0
    filter_upwards [ae_all_iff.2 h2] with s h3 hs
    have hs' : 0 < s := hs
    obtain ⟨n, hn⟩ := exists_nat_ge (max (x₀ / s) (s - y₀))
    refine h3 n ⟨?_, by linarith [(le_max_right _ _).trans hn]⟩
    have h4 := (le_max_left _ _).trans hn
    rw [div_le_iff₀ hs'] at h4
    rw [div_le_iff₀ (by positivity)]; nlinarith
  refine h.ne ?_
  have h2 : ∫ p in Ioi 0 ×ˢ Ioo 0 Real.pi, F p ^ 2 = 0 := by
    rw [ThirdRow.prod_int (ThirdStep.sq_int F)]
    refine setIntegral_eq_zero_of_ae_eq_zero ?_
    filter_upwards [h1] with s h3 hs
    have h4 := h3 hs
    have h5 : 0 ≤ ∫ t, F (s, t) ^ 2 ∂nu := integral_nonneg fun _ => sq_nonneg _
    have h6 : 0 ≤ ∫ t, G (s, t) ^ 2 ∂nu := integral_nonneg fun _ => sq_nonneg _
    unfold mass at h4
    show ∫ t, F (s, t) ^ 2 ∂nu = 0
    linarith
  have h3 := (integral_eq_zero_iff_of_nonneg (fun p => sq_nonneg _) (ThirdStep.sq_int F)).1 h2
  refine Lp.ext ?_
  filter_upwards [h3, Lp.coeFn_zero ℝ 2 (volume.restrict strip)] with p h4 h5
  rw [h5]
  exact pow_eq_zero_iff two_ne_zero |>.1 h4

end LevelCrossing.ThirdSpread
