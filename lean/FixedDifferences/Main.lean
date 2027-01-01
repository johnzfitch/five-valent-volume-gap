/-
"Four Outer Spins at Fixed Differences" (`uniform_gap/growth/patterns/patterns.tex`): Theorems 1.1 and 6.1. The definitions are in
`HalfStrip/Defs.lean` and `HalfStrip/Cells.lean`, the proofs of the limits in `HalfStrip/Uniform.lean`.
-/
import HalfStrip.Uniform
import SquareRootGrowth.DiamCount

namespace FixedDifferences

open HalfStrip VolumeGap Set Filter Topology

/-- The quotient of the numbers `a` of two pairings tends to one. -/
theorem pairSum_ratio {m dn : ℕ} {lam : ℤ} {c : ℝ} {S t : ℕ → ℕ} {o' : Fin 4 → ℕ} (h' : Grids m dn lam c S fun k r => o' r + t k)
    (o : Fin 4 → ℕ) :
    Tendsto (fun k => pairSum (o 0 + t k) (o 1 + t k) / pairSum (o' 0 + t k) (o' 1 + t k)) atTop (𝓝 1) := by
  have h1 := (tendsto_const_nhds (x := ((o 0 : ℝ) + o 1) / 2 - ((o' 0 : ℝ) + o' 1) / 2)).div_atTop h'.large
  have h2 := h1.const_add 1
  rw [add_zero] at h2
  refine h2.congr fun k => ?_
  have h3 : (pairSum (o' 0 + t k) (o' 1 + t k) : ℝ) ≠ 0 := by unfold pairSum; positivity
  rw [eq_div_iff h3, add_mul, div_mul_cancel₀ _ h3]
  unfold pairSum
  push_cast
  ring

/-- A pattern does not change if all four spins are raised by the same number. -/
theorem shifted_family {m dn : ℕ} {lam : ℤ} {o : Fin 4 → ℕ} (h : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)) (f t : ℕ) (ht : 1 ≤ t) :
    IsFamily m dn lam (2 * f + 1 + (1 - dn % 2)) (o 0 + t) (o 1 + t) (o 2 + t) (o 3 + t) := by
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : ((o 0 : ℤ) - o 1) % 2 = 0 := by rcases abs_choice ((o 0 : ℤ) - o 1) with h | h <;> omega
  have h5 : ((o 2 : ℤ) - o 3 - dn) % 2 = 0 := by rcases abs_choice ((o 2 : ℤ) - o 3) with h | h <;> omega
  refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega, ?_, ?_, ?_⟩
  · rw [← h1]; push_cast; ring_nf
  · rw [← h2]; push_cast; ring_nf
  · rw [← h3]; push_cast; ring

/-- `c_a → c` if `a = s₀ + k²` and `J = ⌊c k⌋` up to a constant. -/
theorem shifted_ratio {c : ℝ} (hc : 0 < c) (s₀ b : ℝ) (hs : 0 ≤ s₀) :
    Tendsto (fun k : ℕ => ((⌊c * k⌋₊ : ℝ) + b) / √(s₀ + (k : ℝ) ^ 2)) atTop (𝓝 c) := by
  have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h1 := ((tendsto_nat_floor_mul_div_atTop hc.le).comp hk).add ((tendsto_const_nhds (x := b)).div_atTop hk)
  have h2 := ((tendsto_const_nhds (x := s₀)).div_atTop ((tendsto_pow_atTop two_ne_zero).comp hk)).add_const 1
  have h3 := h1.div (h2.sqrt) (by simp)
  simp only [add_zero, zero_add, Real.sqrt_one, div_one] at h3
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk0
  have hk1 : (0 : ℝ) < k := Nat.cast_pos.2 hk0
  have h4 : s₀ + (k : ℝ) ^ 2 = (s₀ / (k : ℝ) ^ 2 + 1) * (k : ℝ) ^ 2 := by field_simp
  simp only [Function.comp_apply, Pi.div_apply]
  rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq hk1.le, ← add_div, div_div, mul_comm (k : ℝ)]

/-- The same four spins in two orders, raised by the same numbers, are a sequence of grids for both patterns. -/
theorem exists_shifts {m dn m' dn' : ℕ} {lam lam' : ℤ} {c : ℝ} (o : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)) (h' : HasPattern m' dn' lam' (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    (hc : 0 < c) : ∃ S t : ℕ → ℕ, (Grids m dn lam c S fun k r => o r + t k) ∧ Grids m' dn' lam' c S fun k r => o (π r) + t k := by
  have hdn : dn % 2 = dn' % 2 := by
    have h1 := (shifted_family h 0 1 le_rfl).2.1
    have h2 := (shifted_family (o := o ∘ π) h' 0 1 le_rfl).2.1
    have h3 := Equiv.sum_comp π o
    simp only [Fin.sum_univ_four, Function.comp_apply] at h2 h3
    omega
  have hgrid : ∀ {m dn : ℕ} {lam : ℤ} {o : Fin 4 → ℕ}, HasPattern m dn lam (o 0) (o 1) (o 2) (o 3) →
      Grids m dn lam c (fun k => 2 * ⌊c * (k + 1 : ℕ)⌋₊ + 1 + (1 - dn % 2)) fun k r => o r + (k + 1) ^ 2 := fun {m dn lam o} h => by
    have hps : ∀ k : ℕ, (pairSum (o 0 + (k + 1) ^ 2) (o 1 + (k + 1) ^ 2) : ℝ) = pairSum (o 0) (o 1) + ((k + 1 : ℕ) : ℝ) ^ 2 := fun k => by
      unfold pairSum; push_cast; ring
    refine ⟨fun k => shifted_family h _ _ (Nat.one_le_pow _ _ k.succ_pos), ?_, ?_⟩
    · simp only [hps]
      exact tendsto_atTop_add_const_left _ _ ((tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
    · refine ((shifted_ratio hc (pairSum (o 0) (o 1)) ((2 + ((1 - dn % 2 : ℕ) : ℝ)) / 2) (by unfold pairSum; positivity)).comp
        (tendsto_add_atTop_nat 1)).congr fun k => ?_
      simp only [Function.comp_apply, HalfStrip.ratio, hps]
      congr 1
      push_cast
      ring
  refine ⟨_, _, hgrid h, ?_⟩
  simp only [hdn]
  exact hgrid (o := o ∘ π) h'

/-! ### FROZEN statements

The pattern is `m = |j₂ - j₃|`, `n = dn / 2 = |j₄ - j₅|`, `λ = 2(a - b)`. The common spin is integral exactly when `dn` is even, and `λ` has the
parity of `dn`. -/

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.1**, the operator: `ℒ` is closable, its graph domain embeds compactly, and its positive singular values form a list. -/
theorem strip_operator (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) :
    (∀ g, ((0 : H), g) ∈ stripGraph m (dn / 2) lam c (Even dn) → g = 0) ∧
      CompactDomain (stripGraph m (dn / 2) lam c (Even dn)) ∧
      IsSingularList (stripGraph m (dn / 2) lam c (Even dn)) (sigma m (dn / 2) lam (Even dn) c) := by
  exact ⟨fun _ hg => stripGraph_closable _ _ _ _ _ hg, stripGraph_compactDomain hpar hc, sigma_isSingularList hpar hc⟩

/-- **Theorem 1.1**, the limits, uniformly for `c_a` in a compact positive interval: `q_i / (2a) - σ_i(c_a)` and
`q_i / (J √B) - (2√2 / c_a) σ_i(c_a)` tend to zero. -/
theorem levels_uniform (m dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      ratio S o₂ o₃ ∈ Icc c₀ c₁ →
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) -
            sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε ∧
          |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
            2 * √2 / ratio S o₂ o₃ * sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε := by
  by_cases hpar : (lam - dn) % 2 = 0
  · exact levels_uniform_both hpar h0 i hε
  · exact ⟨0, fun S o₂ o₃ o₄ o₅ hf => absurd hf.parity hpar⟩

/-- **Theorem 1.1**, the limits are continuous in `c`. -/
theorem sigma_continuous (hpar : (lam - dn) % 2 = 0) (i : ℕ) :
    ContinuousOn (fun c => sigma m (dn / 2) lam (Even dn) c i) (Ioi 0) := by
  exact sigma_continuousOn hpar i

/-- **Theorem 1.1**, the limits for `c_a → c`. -/
theorem levels_limit (m dn : ℕ) (lam : ℤ) {c : ℝ} (hc : 0 < c) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      |ratio S o₂ o₃ - c| ≤ δ →
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) c i| ≤ ε ∧
          |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
            2 * √2 / c * sigma m (dn / 2) lam (Even dn) c i| ≤ ε := by
  by_cases hpar : (lam - dn) % 2 = 0
  · exact levels_near_both hpar hc i hε
  · exact ⟨1, one_pos, 0, fun S o₂ o₃ o₄ o₅ hf => absurd hf.parity hpar⟩

/-- **Theorem 1.1**, all permitted pairings give the same positive list: `o` and `o ∘ π` are the same four spins in two orders with the
patterns `(m, n, λ)` and `(m', n', λ')`. -/
theorem pairing_independent {m' dn' : ℕ} {lam' : ℤ} (hpar : (lam - dn) % 2 = 0) (o : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)) (h' : HasPattern m' dn' lam' (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    {c : ℝ} (hc : 0 < c) (i : ℕ) : sigma m (dn / 2) lam (Even dn) c i = sigma m' (dn' / 2) lam' (Even dn') c i := by
  have h1 : ∃ S t : ℕ → ℕ, (Grids m dn lam c S fun k r => o r + t k) ∧ Grids m' dn' lam' c S fun k r => o (π r) + t k :=
    exists_shifts o π h h' hc
  obtain ⟨S, t, h1, h2⟩ := h1
  have h3 : ∀ k, level (spinMatrix (S k) fun r => o (π r) + t k) i = level (spinMatrix (S k) fun r => o r + t k) i := fun k => by
    unfold level
    simp only [spinMatrix, SquareRootGrowth.Diam.levelCount_perm (S k) (fun r => o r + t k) π]
  have hpar' : (lam' - dn') % 2 = 0 := (h2.family 0).parity
  have h4 := (h1.limits hpar hc).2 i
  have h5 := (h2.limits hpar' hc).2 i
  simp only [h3] at h5
  have h6 := h4.mul (pairSum_ratio h2 o)
  rw [mul_one] at h6
  refine tendsto_nhds_unique h6 (h5.congr fun k => ?_)
  have h7 : (pairSum (o 0 + t k) (o 1 + t k) : ℝ) ≠ 0 := by unfold pairSum; positivity
  have h8 : (pairSum (o (π 0) + t k) (o (π 1) + t k) : ℝ) ≠ 0 := by unfold pairSum; positivity
  field_simp

/-- **Theorem 6.1** (norm convergence with the kernel): `P_a (1 + A_a* A_a)⁻¹ P_a* → (1 + ℒ* ℒ)⁻¹` in operator norm as `a → ∞`, `c_a → c`, and
the dimension of the kernel is eventually that of the limit. -/
theorem norm_convergence (m dn : ℕ) (lam : ℤ) (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) :
    ∃ R : H →L[ℝ] H, IsResolvent (stripGraph m (dn / 2) lam c (Even dn)) R ∧ IsCompactOperator R ∧
      ∀ ε > 0, ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        |ratio S o₂ o₃ - c| ≤ δ →
          ∃ Ra : H →L[ℝ] H, IsResolvent (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R‖ ≤ ε ∧
            Module.finrank ℝ (graphKer (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅))) =
              Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) := by
  obtain ⟨R, hR, -, -, hR'⟩ := exists_isResolvent (stripGraph_isClosed m (dn / 2) lam c (Even dn))
  refine ⟨R, hR, hR' (stripGraph_compactDomain hpar hc), fun ε hε => ?_⟩
  refine uniform_of_grids (P := fun S o => ∃ Ra : H →L[ℝ] H, IsResolvent (finiteSub S o) Ra ∧ ‖Ra - R‖ ≤ ε ∧
    Module.finrank ℝ (graphKer (finiteSub S o)) = Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn)))) fun S o h => ?_
  choose Rn hRn _ using fun k => exists_isResolvent (finiteSub (S k) (o k)).closed_of_finiteDimensional
  have h1 := ((graphConverges hpar hc h).tendsto_resolvent hRn hR).eventually (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨k, h2, h3⟩ := (h1.and (h.limits hpar hc).1).exists
  exact ⟨k, Rn k, hRn k, by rwa [dist_eq_norm] at h2, h3⟩

end FixedDifferences
