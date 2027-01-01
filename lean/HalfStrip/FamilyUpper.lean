/-
Every trial function bounds the limit of the first level from above. This is Corollary 23.1 of "The Square-Root Law"
(`uniform_gap/square_root_law/square_root_law.tex`). `SquareRootGrowth.family_trial` bounds the finite levels up to `ε`, and
`trial_bound` is the case `c = √2`.
-/
import HalfStrip.Main

namespace HalfStrip

open MeasureTheory Set VolumeGap Filter Topology SquareRootGrowth

/-- A trial function bounds `σ₁(c, 1)` from above, for every `c > 0`. -/
theorem trial_bound_all {c : ℝ} (hc : 0 < c) {F : ℝ × ℝ → ℝ} (hF : IsTrial F) :
    0 < stripNorm F ∧ familySigma 1 c 0 ≤ stripNorm (stripOp c F) / stripNorm F := by
  obtain ⟨h1, ⟨s₀, h2⟩, h3, h4, s, t, hs, ht, htp, hne⟩ := hF
  obtain ⟨q, hq, e1, e2⟩ := inDomain_of_contDiff h1 ⟨s₀, fun p hp h => h2 p.1 p.2 h hp.2.1 hp.2.2⟩ (fun t ht => h3 t ht.1 ht.2) h4 1 c
  have hop : stripL 0 (1 / 2) 1 c F = stripOp c F := by
    funext p
    unfold stripL stripOp potential
    ring
  have hnorm : ∀ (u : H) (f : ℝ × ℝ → ℝ), u =ᵐ[volume.restrict strip] f → ‖u‖ = stripNorm f := fun u f huf => by
    have e : ‖u‖ ^ 2 = ∫ p in strip, f p ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [huf] with p hp
      rw [hp]; simp [pow_two]
    rw [stripNorm, ← Real.sqrt_sq (norm_nonneg u), e]
    rfl
  have hq0 : q.1 ≠ 0 := fun h0 => by
    have h5 : F =ᵐ[volume.restrict strip] fun _ => 0 := e1.symm.trans (by rw [h0]; exact Lp.coeFn_zero ℝ 2 _)
    have h6 : EqOn F (fun _ => 0) strip := Measure.eqOn_open_of_ae_eq h5 Op.isOpen_strip h1.continuous.continuousOn continuousOn_const
    exact hne (h6 ⟨hs, ht, htp⟩)
  have h7 := minMaxValue_zero_le (half_density hc hq)
  have h8 := familySigma_eq (lam := 1) odd_one hc 0
  have hpar := family_par (lam := 1) odd_one
  have h9 := (minMaxValue_eq (stripGraph_isClosed _ _ _ _ _) (fun g hg => stripGraph_closable _ _ _ _ _ hg)
    (stripGraph_compactDomain (m := 0) hpar hc) (sigma_isSingularList (m := 0) hpar hc)).2.1 0
  rw [stripGraph_ker hpar hc, zero_add, ← h8] at h9
  have hg : stripGraph (0 : ℕ) ((1 : ℕ) / 2) ((1 : ℤ) : ℝ) c (Even 1) = stripGraph 0 (1 / 2) 1 c False := by
    rw [family_cast, not_even_one', Nat.cast_zero, Int.cast_one]
  rw [hg] at h9
  rw [h9, hnorm q.1 F e1, hnorm q.2 _ e2, hop] at h7
  have h10 : 0 < stripNorm F := by rw [← hnorm q.1 F e1]; exact norm_pos_iff.2 hq0
  rw [Int.cast_one] at h7
  exact ⟨h10, by rw [le_div_iff₀ h10]; exact h7⟩

/-- **Corollary 23.1** of "The Square-Root Law": for the spins `(j - 1/2, j, j, j)` and `c_a → c` the limit of `q₁ / (J √j)` exists, and it is at most
`(2√2 / c) ‖ℒ F‖ / ‖F‖` for every trial function `F`. -/
theorem family_test {c : ℝ} (hc : 0 < c) : ∃ l : ℝ,
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep 1 S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) - l| ≤ ε) ∧
    ∀ F, IsTrial F → l ≤ 2 * √2 / c * (stripNorm (stripOp c F) / stripNorm F) := by
  refine ⟨2 * √2 / c * familySigma 1 c 0, fun ε hε => ?_, fun F hF => ?_⟩
  · obtain ⟨δ, hδ, a₀, h⟩ := family_levels_limit (lam := 1) odd_one hc 0 hε
    rw [Int.cast_one] at h
    exact ⟨δ, hδ, a₀, fun S o₂ o₃ o₄ o₅ h1 h2 h3 => (h S o₂ o₃ o₄ o₅ h1 h2 h3).2⟩
  · exact mul_le_mul_of_nonneg_left (trial_bound_all hc hF).2 (by positivity)

end HalfStrip
