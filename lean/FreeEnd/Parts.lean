/-
"Which End Is Free?" (`uniform_gap/growth/patterns/ends.tex`): the statements about the two ends that the proof of Theorem 1.1
uses. The plan of the proof is in `FreeEnd/ENDS.md`.
-/
import FreeEnd.LeftEndEstimate
import FreeEnd.LeftEndUnique
import FreeEnd.RightMass
import FreeEnd.RightWaveDual

namespace FreeEnd

open HalfStrip MeasureTheory Set

/-! ### FROZEN statements: the left end -/

/-- The estimate at the left end, uniform on the test functions: a slice of `F_t` is controlled by `H F = 2 F_{st} + V₀ F` and by the mass of
`F` on `1 < s < 2`. -/
theorem left_estimate (m dn : ℕ) : ∃ C : ℝ, ∀ F, IsCore (Even dn) F → ∀ s, 0 ≤ s →
    ∫ t in (0 : ℝ)..Real.pi, deriv (fun x => F (s, x)) t ^ 2 ≤
      C * ((1 + s) * (∫ p in Ioo 0 (max s 2) ×ˢ Ioo 0 Real.pi, stripL m (dn / 2) 0 0 F p ^ 2) +
        ∫ p in Ioo 1 2 ×ˢ Ioo 0 Real.pi, F p ^ 2) :=
  LeftEnd.left_estimate m dn

/-- **Lemma 2.1**, existence: for each frequency of `𝒜` there is a solution at the left end that tends to `sin rt`. -/
theorem left_exists {m dn : ℕ} (hmn : Even dn → 2 * m ≤ dn) {R : ℕ} (hR : leftFree m dn R) :
    ∃ P, IsLeft m (dn / 2) (Even dn) P ∧ ContDiffOn ℝ 2 P (Ioi 0 ×ˢ Icc 0 Real.pi) ∧
      ∃ C : ℝ, ∀ s, 1 ≤ s → ∀ t ∈ Ioo 0 Real.pi, |P (s, t) - Real.sin (R / 2 * t)| ≤ C * Real.exp (-s) ∧
        |deriv (fun x => P (s, x)) t - R / 2 * Real.cos (R / 2 * t)| ≤ C * Real.exp (-s) :=
  LeftEnd.left_exists hmn hR

/-- **Lemma 2.1**, uniqueness: every solution at the left end tends to a combination of the frequencies of `𝒜`. -/
theorem left_unique {m dn : ℕ} (hmn : Even dn → 2 * m ≤ dn) {P : ℝ × ℝ → ℝ} (hP : IsLeft m (dn / 2) (Even dn) P) :
    ∃ (a : ℕ → ℝ) (C : ℝ), ∀ s, 1 ≤ s → ∀ t ∈ Icc 0 Real.pi,
      |P (s, t) - ∑ j ∈ Finset.range m, a j * Real.sin (((dn : ℝ) / 2 - m + 1 + 2 * j) * t)| ≤ C * Real.exp (-s) :=
  LeftEnd.left_unique hmn hP

/-! ### FROZEN statements: the right end -/

/-- **Lemma 3.1**, the continuation: for each frequency of `ℬ` there is a decaying solution at the right end that starts with `sin rt`. -/
theorem right_exists {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hpar : ((R : ℤ) - lam) % 2 = 0) (hR : rightFree lam R) :
    ∃ A, IsRight lam A ∧ (∀ U, 0 ≤ U → A (U, 0) = 0) ∧ (Even lam → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧
      (∀ t ∈ Icc 0 Real.pi, A (0, t) = Real.sin (R / 2 * t)) ∧
      ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U) :=
  RightWave.right_exists hR0 hpar hR

/-- The dual of Lemma 3.1: for each frequency outside `ℬ` there is a decaying solution that starts with `cos rt`, with the zero trace at `t = π`
if that wall is free for the test functions. It excludes the frequency from the right traces. -/
theorem right_dual {lam : ℤ} {R : ℕ} (hR0 : 0 < R) (hpar : ((R : ℤ) - lam) % 2 = 0) (hR : ¬rightFree lam R) :
    ∃ A, IsRight lam A ∧ (Odd lam → ∀ U, 0 ≤ U → A (U, Real.pi) = 0) ∧
      (∀ t ∈ Icc 0 Real.pi, A (0, t) = Real.cos (R / 2 * t)) ∧
      ∃ C : ℝ, ∀ U, 0 ≤ U → ∀ t ∈ Icc 0 Real.pi, |A (U, t)| ≤ C / √(1 + U) :=
  RightWave.right_dual hR0 hpar hR

/-- The mass at the right end, uniform in `c`: the part `U ≥ 6` is controlled by `ℒ F` and by the band `5 ≤ U ≤ 6`, `U = c² cosh s`. -/
theorem right_mass {m dn : ℕ} {lam : ℤ} (hpar : (lam - dn) % 2 = 0) : ∃ c₀ > (0 : ℝ), ∃ C : ℝ, ∀ c ∈ Ioo 0 c₀, ∀ F, IsCore (Even dn) F →
    ∫ p in strip ∩ {p | 6 ≤ c ^ 2 * Real.cosh p.1}, F p ^ 2 ≤
      C * ((∫ p in strip, stripL m (dn / 2) lam c F p ^ 2) +
        ∫ p in strip ∩ {p | c ^ 2 * Real.cosh p.1 ∈ Icc 5 6}, (F p ^ 2 + deriv (fun x => F (p.1, x)) p.2 ^ 2)) :=
  RightMass.right_mass hpar

end FreeEnd
