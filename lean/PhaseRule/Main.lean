/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`): Theorem 1.1, the phase rule.
-/
import PhaseRule.MainDefs
import PhaseRule.Equation
import PhaseRule.Phase
import FreeEnd.Main
import PhaseRule.RuleMain

namespace PhaseRule

open HalfStrip FreeEnd Set Filter Topology

/-! ### FROZEN statements -/

variable {m dn : ℕ} {lam : ℤ}

/-- For long strips each record has one approximate level, and different records have different ones. -/
theorem approx_unique (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (x : ℝ) : ∃ L₀ : ℝ, ∀ L ≥ L₀,
    (∀ q, IsRecord dn q → beta m dn lam q ≤ x → ∃! y, IsApprox m dn lam L q y) ∧
      ∀ q q' y, IsRecord dn q → IsRecord dn q' → beta m dn lam q ≤ x → beta m dn lam q' ≤ x → IsApprox m dn lam L q y →
        IsApprox m dn lam L q' y → q = q' := by
  have _ := hmn
  exact Rule.approx_unique_aux hpar x

/-- **Theorem 1.1** (the phase rule): `σ_i(c) = y_i + O(L^N e^{-L})`, `L = log (1 / c²)`. -/
theorem phase_rule (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
      |sigma m (dn / 2) lam (Even dn) c i - approxLevel m dn lam (len c) i| ≤ C * len c ^ N * Real.exp (-len c) := by
  obtain ⟨e, he, hm, hsep, h⟩ := Rule.exists_levels hpar hmn
  obtain ⟨⟨N, C, h1⟩, -⟩ := h i
  obtain ⟨c₀, hc₀, h2⟩ := Rule.exists_Ioo (h1.and (Rule.len_atTop.eventually (Rule.approxLevel_eq he hm hsep i)))
  refine ⟨N, C, c₀, hc₀, fun c hc => ?_⟩
  rw [(h2 c hc).2]
  exact (h2 c hc).1

/-- **Theorem 1.1**, the simplicity: for long strips the levels up to a fixed index are simple. -/
theorem levels_simple (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∃ c₀ > (0 : ℝ), ∀ c ∈ Ioo 0 c₀, sigma m (dn / 2) lam (Even dn) c i < sigma m (dn / 2) lam (Even dn) c (i + 1) := by
  obtain ⟨e, -, -, -, h⟩ := Rule.exists_levels hpar hmn
  exact Rule.exists_Ioo (h i).2

/-- **Theorem 1.1** with labels: the records have a numbering in the order of `β` such that for each `i` the level `σ_i` belongs to the record number
`i` for all small `c`. -/
theorem labelled (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) : ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧
    range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧ ∀ i, ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
      ∃ y, IsApprox m dn lam (len c) (q i) y ∧ |sigma m (dn / 2) lam (Even dn) c i - y| ≤ C * len c ^ N * Real.exp (-len c) := by
  obtain ⟨e, he, hm, -, h⟩ := Rule.exists_levels hpar hmn
  refine ⟨fun i => e i, Subtype.val_injective.comp he.1, Rule.range_records he, fun i => (Rule.endLevel_eq he hm i).symm, fun i => ?_⟩
  obtain ⟨⟨N, C, h1⟩, -⟩ := h i
  obtain ⟨c₀, hc₀, h2⟩ := Rule.exists_Ioo (h1.and (Rule.len_atTop.eventually (Rule.approx_spec (e i : ℕ × ℕ))))
  exact ⟨N, C, c₀, hc₀, fun c hc => ⟨_, (h2 c hc).2.1, (h2 c hc).1⟩⟩

/-- **Display (4)**: `β / σ_i = L + φ_r'(0) + O(L⁻²)` for the record of the level `σ_i`. -/
theorem effective_length (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) : ∃ q : ℕ → ℕ × ℕ, Function.Injective q ∧
    range q = {x | IsRecord dn x} ∧ (∀ i, beta m dn lam (q i) = endLevel m dn lam i) ∧ ∀ i, ∃ C c₀ : ℝ, 0 < c₀ ∧ ∀ c ∈ Ioo 0 c₀,
      |beta m dn lam (q i) / sigma m (dn / 2) lam (Even dn) c i - (len c + slope m dn lam (q i).1)| ≤ C / len c ^ 2 := by
  obtain ⟨e, he, hm, -, h⟩ := Rule.exists_levels hpar hmn
  refine ⟨fun i => e i, Subtype.val_injective.comp he.1, Rule.range_records he, fun i => (Rule.endLevel_eq he hm i).symm, fun i => ?_⟩
  obtain ⟨⟨N, C, h1⟩, -⟩ := h i
  obtain ⟨C', h2⟩ := Rule.sigma_effective (e i).2 h1
  obtain ⟨c₀, hc₀, h3⟩ := Rule.exists_Ioo h2
  exact ⟨C', c₀, hc₀, h3⟩

end PhaseRule
