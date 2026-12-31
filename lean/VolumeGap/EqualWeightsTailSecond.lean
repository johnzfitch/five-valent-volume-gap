/-
The slices `j₁ = 3/2` and `j₁ = 2` with a large outer spin: the gains of the two chains with the weights `rowW`, for any
lower label.
-/
import VolumeGap.EqualWeightsWeights
import VolumeGap.EqualWeightsCoreD

namespace VolumeGap

variable {r d c κ π t δ q : ℝ}

/-- `first_chain_gain` with the best auxiliary label. -/
theorem first_gain (hr : 36 ≤ r) (hd : d * r = 1) (hc : 1 ≤ c) (hA : c + 1 ≤ r ^ 2)
    (hκ : 0 ≤ κ) (k2 : κ ≤ 5 / 4 * c ^ 2) (ht0 : 0 ≤ t)
    (ht : t ≤ 2 * r ^ 2 * (r ^ 2 - c)) (h1 : (c + 1) * κ ≤ c * π) (h2 : κ + c ≤ π) (hδ : t + c ≤ δ)
    (hq : 0 ≤ ((r ^ 2 - c) * (r ^ 2 + c) - δ) * κ) :
    r ^ 2 * (1 / 4 + d * c) + (4 * t * c + 10 * c ^ 2) * d ^ 2 + 9 * r ^ 2 / c ≤
      rowW (r ^ 2) d c * ((r ^ 2 - c) * (r ^ 2 + c) * π) /
        (((r ^ 2 - c) * (r ^ 2 + c) - δ) * κ + rowW (r ^ 2) d c) - rowW (r ^ 2) d (c + 1) := by
  have hc0 : 0 < c := by linarith
  by_cases h : c * (c - 1) ≤ κ
  · exact first_chain_gain (m := 0) hr hd hc hA le_rfl (by linarith) hκ (by linarith) k2 ht0 ht (by linarith) h2 hδ hq
  · push Not at h
    have e : c * (κ / c) = κ := mul_div_cancel₀ _ hc0.ne'
    have h3 : 0 ≤ κ / c := by positivity
    refine first_chain_gain (m := c - 1 - κ / c) hr hd hc hA ?_ (by linarith) hκ (by nlinarith) k2 ht0 ht (by nlinarith) h2 hδ hq
    rw [sub_nonneg, div_le_iff₀ hc0]; linarith

/-- The gain of a column of the second chain. -/
theorem second_gain (hr : 36 ≤ r) (hd : d * r = 1) (hc : 2 ≤ c) (hA : c + 1 ≤ r ^ 2) (hκ : 0 ≤ κ) (k2 : κ ≤ c ^ 2)
    (h1 : (c + 1) * κ ≤ c * π) (h2 : κ + 2 / 3 * c ≤ π) (h3 : κ + (c - 3) ≤ π) (hq0 : 0 ≤ q)
    (hq : q ≤ ((r ^ 2 - c) * (r ^ 2 + c) + 2 * c - 1) * κ) :
    6 / 5 * r ^ 2 ≤ rowW (r ^ 2) d c * ((r ^ 2 - c) * (r ^ 2 + c) * π) / (q + rowW (r ^ 2) d c) -
      rowW (r ^ 2) d (c + 1) := by
  have hc0 : 0 < c := by linarith
  have hd0 : 0 < d := by
    by_contra h; push Not at h; nlinarith
  obtain ⟨m, hm0, k1, hm⟩ : ∃ m, 0 ≤ m ∧ c * (c - m - 3) ≤ κ ∧ (c + 1) * κ + m * c ≤ c * π := by
    by_cases h : c * (c - 3) ≤ κ
    · exact ⟨0, le_rfl, by linarith, by linarith⟩
    · push Not at h
      have e : c * (κ / c) = κ := mul_div_cancel₀ _ hc0.ne'
      refine ⟨c - 3 - κ / c, ?_, by nlinarith, by nlinarith⟩
      rw [sub_nonneg, div_le_iff₀ hc0]; linarith
  obtain ⟨A, hA'⟩ : ∃ A, A = r ^ 2 - c := ⟨_, rfl⟩
  have hA1 : 1 ≤ A := by linarith
  have key := second_ineq hr hd hc hA' hA1 hm0 hκ k1 k2
  have e1 : r ^ 2 * d = r := by linear_combination r * hd
  have e2 : r ^ 2 * d ^ 2 = 1 := by linear_combination (d * r + 1) * hd
  obtain ⟨n, hn⟩ : ∃ n, n = r ^ 2 := ⟨_, rfl⟩
  have hn0 : 0 < n := by rw [hn]; positivity
  have hG : coreG r c = n * (1 / 4 + d * c) * (1 / 4 + d * c + d) := by
    unfold coreG; rw [hn]
    linear_combination (-(c / 2 + 1 / 4)) * e1 - (c ^ 2 + c) * e2
  rw [← hn] at hq key hA' ⊢
  rw [← hA'] at hq ⊢
  have hc' : c = n - A := by linarith
  unfold rowW
  rw [← hA', show n - (c + 1) = A - 1 by rw [hc']; ring, show 1 / 4 + d * (c + 1) = 1 / 4 + d * c + d by ring]
  obtain ⟨f, hf⟩ : ∃ f, f = 1 / 4 + d * c := ⟨_, rfl⟩
  have hf0 : 1 / 4 ≤ f := by rw [hf]; have := mul_pos hd0 hc0; linarith
  unfold coreK at key
  rw [hG] at key
  -- the two bounds on `π`
  have p1 : c / 6 + d * m * c ≤ f * π - (f + d) * κ := by
    have := mul_le_mul_of_nonneg_left hm hd0.le
    rw [hf]; linarith
  have p2 := mul_le_mul_of_nonneg_left p1 (show 0 ≤ A ^ 2 * (n + c) by positivity)
  rw [← hf] at key ⊢
  have hw : 0 < n * A * f := by positivity
  rw [le_sub_iff_add_le, le_div_iff₀ (by linarith)]
  have hx : 0 ≤ 6 / 5 * n + n * (A - 1) * (f + d) := by
    have : 0 ≤ n * (A - 1) * (f + d) := mul_nonneg (mul_nonneg hn0.le (by linarith)) (by linarith)
    linarith
  refine (mul_le_mul_of_nonneg_left (add_le_add_left hq _) hx).trans ?_
  have p3 : 0 ≤ A * n * f * n * (f + d) := by positivity
  have p4 := mul_le_mul_of_nonneg_left (key.trans (add_le_add_left p2 _)) hn0.le
  have hcA : n = A + c := by linarith
  rw [hcA] at p3 p4 ⊢
  nlinarith [p3, p4]

end VolumeGap
