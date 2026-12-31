/-
"The Sharp Five-Valent Gap at Common Spin One Half", Theorem 1.2 for the matrices: the quantisation
condition and the count, for both families at once.
-/
import SharpHalfGap.PhaseCount
import SharpHalfGap.PhaseLevels

namespace SharpHalfGap

open Matrix Finset VolumeGap Filter Topology

/-- **The quantisation condition**, on the unfolded matrix. -/
theorem grid_quantisation {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, 0 ≤ K ∧ ∃ M₀ : ℕ, ∀ d M : ℕ, d = 1 ∨ d = 2 →
    M₀ ≤ M → ∀ (hA : (gridMatrix 2 2 d (M + d - 2) M M M).IsHermitian) (k : ℕ) (q : ℝ),
      (∃ i, hA.eigenvalues i = q) → 0 < q →
      (univ.filter fun i => 0 < hA.eigenvalues i ∧ hA.eigenvalues i < q).card < k →
      k ≤ (univ.filter fun i => 0 < hA.eigenvalues i ∧ hA.eigenvalues i ≤ q).card →
      q / (2 * d * (M + 1)) ≤ W →
      |phiD d M (q / (2 * d * (M + 1))) - ((k : ℝ) - 1 / 2) * Real.pi| ≤ K * epsM M := by
  obtain ⟨K, hK, M₀, h⟩ := phase_lift hW
  refine ⟨K, hK, max M₀ 1, fun d M hd hM hA k q hq hq0 h1 h2 hqW => ?_⟩
  obtain ⟨Ψ, hc, hm, h0, hΨ, hz⟩ := h d M hd ((le_max_left _ _).trans hM)
  obtain ⟨E, -, e2, e3, -, e5, -⟩ := exists_levels hd ((le_max_right _ _).trans hM) hA
  have hs : (0 : ℝ) < 2 * d * (M + 1) := by rcases hd with rfl | rfl <;> positivity
  have hE : ∀ w ∈ Set.Icc 0 W, w ∈ E ↔ 0 < w ∧ Real.cos (Ψ w) = 0 := fun w hw => by
    rw [e2, hz w hw]
  obtain ⟨i, hi⟩ := hq
  have hx : q / (2 * d * (M + 1)) ∈ E := by rw [← hi]; exact e3 i (by rw [hi]; exact hq0)
  have f1 := e5 fun e => e < q
  have f2 := e5 fun e => e ≤ q
  rw [f1] at h1
  rw [f2] at h2
  have g1 : (E.filter fun w => 2 * d * (M + 1) * w < q) = E.filter (· < q / (2 * d * (M + 1))) :=
    filter_congr fun w _ => by rw [lt_div_iff₀ hs, mul_comm w]
  have g2 : (E.filter fun w => 2 * d * (M + 1) * w ≤ q) = E.filter (· ≤ q / (2 * d * (M + 1))) :=
    filter_congr fun w _ => by rw [le_div_iff₀ hs, mul_comm w]
  rw [g1] at h1
  rw [g2] at h2
  rw [← crossing_index hc hm h0 hE (fun w hw => ((e2 w).1 hw).1) hx hqW h1 h2, abs_sub_comm]
  exact hΨ _ ⟨by positivity, hqW⟩

/-- **The count**, on the unfolded matrix. -/
theorem grid_count {d : ℕ} (hd : d = 1 ∨ d = 2) {W : ℝ} (hW : 0 ≤ W) : ∃ K : ℝ, ∃ M₀ : ℕ, ∀ M : ℕ,
    M₀ ≤ M → ∀ hA : (gridMatrix 2 2 d (M + d - 2) M M M).IsHermitian,
      |((univ.filter fun i => 0 < hA.eigenvalues i ∧
        hA.eigenvalues i / (2 * d * (M + 1)) ≤ W).card : ℝ) - W * ellD d M / Real.pi| ≤ K := by
  obtain ⟨K, hK, M₀, h⟩ := phase_lift hW
  have hpi := Real.pi_pos
  refine ⟨1 / 2 + (K * 2 + |dltD d (W / d)|) / Real.pi, max M₀ 4, fun M hM hA => ?_⟩
  have hM4 : 4 ≤ M := (le_max_right _ _).trans hM
  obtain ⟨Ψ, hc, hm, h0, hΨ, hz⟩ := h d M hd ((le_max_left _ _).trans hM)
  obtain ⟨E, -, e2, -, -, e5, -⟩ := exists_levels hd (by omega) hA
  have hs : (0 : ℝ) < 2 * d * (M + 1) := by rcases hd with rfl | rfl <;> positivity
  have hE : ∀ w ∈ Set.Icc 0 W, w ∈ E ↔ 0 < w ∧ Real.cos (Ψ w) = 0 := fun w hw => by
    rw [e2, hz w hw]
  have hWI : W ∈ Set.Icc 0 W := ⟨hW, le_rfl⟩
  rw [e5 fun e => e / (2 * d * (M + 1)) ≤ W]
  have g2 : (E.filter fun w => 2 * d * (M + 1) * w / (2 * d * (M + 1)) ≤ W) = E.filter (· ≤ W) :=
    filter_congr fun w _ => by rw [mul_div_cancel_left₀ _ hs.ne']
  rw [g2, crossing_count hc hm h0 hE (fun w hw => ((e2 w).1 hw).1) hW le_rfl]
  have hΨ0 : 0 ≤ Ψ W := h0 ▸ hm.monotoneOn ⟨le_rfl, hW⟩ hWI hW
  have a1 := Nat.floor_le (show 0 ≤ Ψ W / Real.pi + 1 / 2 by positivity)
  have a2 := Nat.lt_floor_add_one (Ψ W / Real.pi + 1 / 2)
  have a3 : |Ψ W - W * ellD d M| ≤ K * 2 + |dltD d (W / d)| := by
    have b1 := hΨ W hWI
    have b2 := (sqrt_sizes hM4).2.2.2.1
    have b3 : K * epsM M ≤ K * 2 := by gcongr
    have b4 := abs_add_le (Ψ W - phiD d M W) (dltD d (W / d))
    rw [show Ψ W - phiD d M W + dltD d (W / d) = Ψ W - W * ellD d M by rw [phiD]; ring] at b4
    linarith
  have a4 : |Ψ W / Real.pi - W * ellD d M / Real.pi| ≤ (K * 2 + |dltD d (W / d)|) / Real.pi := by
    rw [← sub_div, abs_div, abs_of_pos hpi]; gcongr
  obtain ⟨c1, c2⟩ := abs_le.1 a4
  rw [abs_le]
  constructor <;> linarith

end SharpHalfGap
