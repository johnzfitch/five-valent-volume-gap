/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Sections 2 to 4: the ordinary equation, the test for a
singular value, and the ratio of the growing coefficients. The plan is in `PhaseRule/PHASE.md`.
-/
import PhaseRule.EquationDefs
import PhaseRule.LinearTest
import PhaseRule.Connection

namespace PhaseRule

open Complex Filter Topology HalfStrip

/-! ### FROZEN statements -/

/-- **Proposition 2.2 and Lemma 3.1**: two solutions with the multipliers `μ = e^{πiκ}` and `μ⁻¹`, `κ = r + ip`, with the same singular
coefficient at the corner `w = 0` and with growing coefficients whose ratio is real, give the singular value `4 Im E`. -/
theorem linear_test {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2) {p : ℝ}
    (hp : 0 < p) {E : ℂ} (hE : 0 < E.im) {f g : ℂ → ℂ} (hf : IsSol m (dn / 2) lam (c ^ 2) E f) (hg : IsSol m (dn / 2) lam (c ^ 2) E g)
    (hf1 : HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f) (hg1 : HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g)
    (hf2 : SingularAt m f 1) (hg2 : SingularAt m g 1) {B B' : ℂ} (hf3 : GrowsLike lam (c ^ 2) f B) (hg3 : GrowsLike lam (c ^ 2) g B')
    (hB : (B * (starRingEnd ℂ) B').im = 0) :
    IsSingular (stripGraph m (dn / 2) lam c (Even dn)) (4 * E.im) :=
  LinearTest.linear_test hpar hc hR0 hR hp hE hf hg hf1 hg1 hf2 hg2 hf3 hg3 hB

/-- **Lemma 4.1**: for `κ = r + ip`, `x₀ ≤ pL ≤ x₁`, there are such solutions with `E = κ² / 4 + O(ρ L^N)`, continuous in `p`, and the ratio of the
growing coefficients is `e^{κL} Q(κ) (1 + O(ρ L^N))`. The factor `1 + η` is given as `1 + η(p)`. -/
theorem connection {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR0 : 0 < R) (hR : R % 2 = dn % 2)
    {x₀ x₁ : ℝ} (hx : 0 < x₀) :
    ∃ (N : ℕ) (C c₀ : ℝ), 0 < c₀ ∧ ∀ c ∈ Set.Ioo 0 c₀, ∃ E η : ℝ → ℂ, ContinuousOn E (Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ContinuousOn η (Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c)) ∧
      ∀ p ∈ Set.Icc (x₀ / FreeEnd.len c) (x₁ / FreeEnd.len c),
        ‖E p - ((R : ℂ) / 2 + p * I) ^ 2 / 4‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧ ‖η p‖ ≤ C * c ^ 2 * FreeEnd.len c ^ N ∧
        ∃ f g : ℂ → ℂ, IsSol m (dn / 2) lam (c ^ 2) (E p) f ∧ IsSol m (dn / 2) lam (c ^ 2) (E p) g ∧
          HasMultiplier (exp (Real.pi * I * (R / 2 + p * I))) f ∧ HasMultiplier (exp (-(Real.pi * I * (R / 2 + p * I)))) g ∧
          SingularAt m f 1 ∧ SingularAt m g 1 ∧ ∃ B B' : ℂ, B' ≠ 0 ∧ GrowsLike lam (c ^ 2) f B ∧ GrowsLike lam (c ^ 2) g B' ∧
            B / B' = exp (((R : ℂ) / 2 + p * I) * FreeEnd.len c) * bigQ (triple m dn lam) ((R : ℂ) / 2 + p * I) * (1 + η p) :=
  Connection.connection hpar hmn hR0 hR hx

end PhaseRule
