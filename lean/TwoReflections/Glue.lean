/-
"Two Reflections at Fixed Common Spin": the statements that join the two ends, for the proof plan of `REFLECTIONS.md`.
`fixed_spin_rule` of `Main.lean` follows from `fixed_low_levels`, `fixed_quasi_mode` and `fixed_germs` by the counting
argument of `PhaseRule/Rule*.lean`.
-/
import TwoReflections.Right
import TwoReflections.Defs
import TwoReflections.GlueGerms
import FreeEnd.Nullity
import TwoReflections.NullFixed
import TwoReflections.ModeMain
import TwoReflections.LowMain

namespace TwoReflections.Glue

open Complex HalfStrip PhaseRule Set

/-- The eigenvalue condition of the two reflections is the phase rule: the product of the coefficients in terms of the phases. -/
theorem glue_identity {S m dn R : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (hR0 : 0 < R)
    (hRS : R ≤ S) (hR : R % 2 = S % 2) {p : ℝ} (hp : 0 < p) :
    Left.reflLeft S m dn R p * Right.reflRight S lam R p =
      (-1) ^ delta m dn lam R * exp (2 * I * (phase (triple m dn lam) (R / 2) p - 2 * gammaPhase (S / 2) p : ℝ)) :=
  GlueId.glue_identity hn hpar hmn hR0 hR hp

/-- The exact number of zero singular values at a fixed common spin: the common frequencies up to `S`. -/
theorem nullity_fixed {S m dn : ℕ} {lam : ℤ} (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) :
    ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      FreeEnd.Nullity.srcNull S o₂ o₃ o₄ o₅ = {R | R ≤ S ∧ FreeEnd.leftFree m dn R ∧ FreeEnd.rightFree lam R}.ncard :=
  Null.nullity_fixed hn hpar hmn

/-- The leading term of every level (no other small levels): `log M · q_i / (2M) → 2π · leadingLevel i`. -/
theorem fixed_low_levels {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn) (i : ℕ) :
    ∀ ε > (0 : ℝ), ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ → B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ →
      |Real.log ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) *
          (level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1))) -
        2 * Real.pi * leadingLevel S m dn lam i| ≤ ε :=
  Low.fixed_low_levels hS hn hpar hmn i

/-- The quasi-mode of a record: some level is close to its prediction. -/
theorem fixed_quasi_mode {S m dn : ℕ} {lam : ℤ} (hS : 0 < S) (hn : dn % 2 = S % 2) (hpar : (lam - dn) % 2 = 0) (hmn : Even dn → 2 * m ≤ dn)
    {q : ℕ × ℕ} (hq : IsFixedRecord S q) : ∃ η > (0 : ℝ), ∃ C : ℝ, ∃ B₀ : ℕ, ∀ o₂ o₃ o₄ o₅ : ℕ, HasPattern m dn lam o₂ o₃ o₄ o₅ →
      B₀ ≤ secondSmallest o₂ o₃ o₄ o₅ → ∃ i y, IsPrediction S m dn lam ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) q y ∧
        |level (VolumeGap.gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1)) - y| ≤
          C * ((secondSmallest o₂ o₃ o₄ o₅ : ℝ) + 1) ^ (-η) := by
  obtain ⟨C, B₀, h⟩ := Mode.quasi_mode hS hn hpar hmn hq
  exact ⟨1 / 4, by norm_num, C, B₀, h⟩

/-- The predictions of two frequencies are different functions of the length: with it the records separate by a power of `1 / log M`. -/
theorem fixed_germs {S m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) {R R' : ℕ} (hR0 : 0 < R) (hR0' : 0 < R') (hR : R % 2 = dn % 2)
    (hR' : R' % 2 = dn % 2) (hne : R ≠ R') {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ Ioo 0 ε, R * (phase (triple m dn lam) (R / 2) (y / R) - 2 * gammaPhase (S / 2) (y / R)) ≠
      R' * (phase (triple m dn lam) (R' / 2) (y / R') - 2 * gammaPhase (S / 2) (y / R')) :=
  GlueGerms.fixed_germs hR0 hR0' hne hε

end TwoReflections.Glue
