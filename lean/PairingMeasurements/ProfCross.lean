/-
"What the Three Pairings Measure" (`digammas.tex`), Theorem 1.3: the product of the two ends tends to zero at the scale `log M` (`cross_lim`).
-/
import PairingMeasurements.ProfBoth

namespace PairingMeasurements.Prof

open Matrix VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave Filter Topology Finset PairingMeasurements.StateSite

variable {i : ℕ}

lemma re_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (u v : E) : |(inner ℂ u v : ℂ).re| ≤ ‖u‖ * ‖v‖ := (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)

lemma cross_step {b T : ℕ} {Q : Op (spins 2 0 b)} (hQ : Mild Q) {r K d : ℝ} (hr : 0 ≤ r) {u v : EuclideanSpace ℂ (SpinIndex (spins 2 0 b))} (hu : r * ‖u‖ ≤ K) (hv : r * ‖v‖ ≤ K)
    (hu' : r * ‖u - act (cutP b T 1 2) u‖ ≤ d) (hv' : r * ‖v - act (cutP b T 2 3) v‖ ≤ d) :
    |r ^ 2 * (inner ℂ (act Q u) (act Q v) : ℂ).re| ≤ 2 * K * d + 4 * ((1 + T) ^ 2 / (b + 1)) * K ^ 2 := by
  have hK : 0 ≤ K := (mul_nonneg hr (norm_nonneg _)).trans hu
  have hd : 0 ≤ d := (mul_nonneg hr (norm_nonneg _)).trans hu'
  have n1 := cutP_le b T (I := 1) (K := 2) (by decide) u
  obtain ⟨u', hu1⟩ : ∃ u', u' = act (cutP b T 1 2) u := ⟨_, rfl⟩
  obtain ⟨v', hv1⟩ : ∃ v', v' = act (cutP b T 2 3) v := ⟨_, rfl⟩
  have i1 : act Q u' = act (cutP b T 1 2) (act Q u') := by
    rw [← MeanC.act_comp (cutP b T 1 2)]
    have e : cutP b T 1 2 * Q = Q * cutP b T 1 2 := (hQ.low _).symm
    rw [e, MeanC.act_comp, hu1, ← MeanC.act_comp (cutP b T 1 2), cutP_idem]
  have i2 : (inner ℂ (act Q u') (act Q v') : ℂ) = inner ℂ (act (cutP b T 2 3) (act (cutP b T 1 2) (act Q u'))) v := by
    rw [hQ.pair, hv1, ← i1]
    unfold act cutP
    rw [inner_adjoint, real_star]
  have e : (inner ℂ (act Q u) (act Q v) : ℂ) = inner ℂ (act Q (u - u')) (act Q v) + inner ℂ (act Q u') (act Q (v - v')) + inner ℂ (act Q u') (act Q v') := by
    have s1 : act Q (u - u') = act Q u - act Q u' := map_sub _ _ _
    have s2 : act Q (v - v') = act Q v - act Q v' := map_sub _ _ _
    rw [s1, s2, inner_sub_left, inner_sub_right]; ring
  rw [← hu1] at hu' n1
  rw [← hv1] at hv'
  rw [e, i2, Complex.add_re, Complex.add_re]
  have b1 := (re_bound (act Q (u - u')) (act Q v)).trans (mul_le_mul (hQ.norm_le _) (hQ.norm_le _) (norm_nonneg _) (norm_nonneg _))
  have b2 := (re_bound (act Q u') (act Q (v - v'))).trans (mul_le_mul ((hQ.norm_le _).trans n1) (hQ.norm_le _) (norm_nonneg _) (norm_nonneg _))
  have b3 := (re_bound (act (cutP b T 2 3) (act (cutP b T 1 2) (act Q u'))) v).trans (mul_le_mul_of_nonneg_right ((overlap b T (act Q u')).trans
    (mul_le_mul_of_nonneg_left ((hQ.norm_le _).trans n1) (by positivity))) (norm_nonneg _))
  have c1 := mul_le_mul hu' hv (by positivity) hd
  have c2 := mul_le_mul hu hv' (by positivity) hK
  have c3 := mul_le_mul_of_nonneg_left (mul_le_mul hu hv (by positivity) hK) (show (0 : ℝ) ≤ 4 * ((1 + T) ^ 2 / (b + 1)) by positivity)
  have hr2 := sq_nonneg r
  rw [abs_mul, abs_of_nonneg hr2]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add b1 b2)) b3)) hr2).trans ?_
  linarith

/-- **The product of the two ends.** -/
theorem cross_lim {Q : (b : ℕ) → Op (spins 2 0 b)} (hQ : ∀ b, Mild (Q b)) {S : ℝ}
    (h1 : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (endOp (spins 2 0 x.1)) x.2.1‖ ^ 2) (Fl i) (𝓝 S))
    (h2 : Tendsto (fun x : St i => rt x.1 ^ 2 * ‖act (endTwo (spins 2 0 x.1)) x.2.1‖ ^ 2) (Fl i) (𝓝 S)) :
    Tendsto (fun x : St i => rt x.1 ^ 2 * (inner ℂ (act (Q x.1) (act (endOp (spins 2 0 x.1)) x.2.1)) (act (Q x.1) (act (endTwo (spins 2 0 x.1)) x.2.1)) : ℂ).re) (Fl i) (𝓝 0) := by
  obtain ⟨C, hC, ht⟩ := tail_mass i
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = √(|S| + 1) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hK ▸ Real.sqrt_nonneg _
  have hS : S < |S| + 1 := by linarith [le_abs_self S]
  have bd : ∀ r v : ℝ, 0 ≤ r → 0 ≤ v → r ^ 2 * v ^ 2 < |S| + 1 → r * v ≤ K := fun r v hr hv h => by
    rw [hK]; exact Real.le_sqrt_of_sq_le (by rw [mul_pow]; exact h.le)
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  have hδ : Tendsto (fun T : ℕ => 2 * K * (2 * √(C / (1 + (T : ℝ))))) atTop (𝓝 0) := by
    have := (((tail_zero C).sqrt).const_mul 2).const_mul (2 * K)
    rwa [Real.sqrt_zero, mul_zero, mul_zero] at this
  obtain ⟨T, hT⟩ := (hδ.eventually (gt_mem_nhds (half_pos hε))).exists
  have ho : Tendsto (fun b : ℕ => 4 * ((1 + (T : ℝ)) ^ 2 / ((b : ℝ) + 1)) * K ^ 2) atTop (𝓝 0) := by
    have := ((tendsto_const_nhds (x := (1 + (T : ℝ)) ^ 2)).div_atTop (tendsto_atTop_add_const_right _ 1 cast_top)).const_mul 4
    have := this.mul_const (K ^ 2)
    rwa [mul_zero, zero_mul] at this
  filter_upwards [h1.eventually (gt_mem_nhds hS), h2.eventually (gt_mem_nhds hS), ht T, mirS_tendsto.eventually (ht T), ev_base (ho.eventually (gt_mem_nhds (half_pos hε)))] with x a1 a2 a3 a4 a5
  rw [Real.dist_eq, sub_zero]
  refine (cross_step (hQ x.1) (rt_nonneg _) (bd _ _ (rt_nonneg _) (norm_nonneg _) a1) (bd _ _ (rt_nonneg _) (norm_nonneg _) a2) (tail_first a3) (tail_second a4)).trans_lt ?_
  linarith

end PairingMeasurements.Prof
