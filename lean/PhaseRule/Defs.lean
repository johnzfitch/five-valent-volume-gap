/-
"One Equation for the Five-Spin Strip" (`uniform_gap/growth/patterns/phase/phase.tex`), Section 1: the function `Q` and the phases `φ_r`.
The pattern is `m = |j₂ - j₃|`, `n = dn / 2 = |j₄ - j₅|`, `λ = 2(a - b) = 2k`. All frequencies `r` are doubled: `R = 2r`.
-/
import FreeEnd.Defs

namespace PhaseRule

open Complex

/-! ### FROZEN definitions -/

/-- The three differences `m + n`, `m - n`, `k = λ / 2`. -/
noncomputable def triple (m dn : ℕ) (lam : ℤ) : Fin 3 → ℝ := ![(m : ℝ) + dn / 2, (m : ℝ) - dn / 2, (lam : ℝ) / 2]

/-- `𝒢(z) = Γ(1 + z)² / ∏_d Γ((1 + d + z) / 2)`, display (3). -/
noncomputable def calG (D : Fin 3 → ℝ) (z : ℂ) : ℂ := Gamma (1 + z) ^ 2 / ∏ i, Gamma ((1 + D i + z) / 2)

/-- `Q(z) = 𝒢(z) / 𝒢(-z)`. -/
noncomputable def bigQ (D : Fin 3 → ℝ) (z : ℂ) : ℂ := calG D z / calG D (-z)

/-- The derivative of the phase: `φ_r'(p) = Re (Q'/Q)(r + ip)`. -/
noncomputable def phaseDeriv (D : Fin 3 → ℝ) (r p : ℝ) : ℝ := (logDeriv (bigQ D) (r + p * I)).re

/-- The phase `φ_r(p) = arg Q(r + ip) - arg Q(r + i0⁺)` with a continuous argument and `φ_r(0) = 0`. -/
noncomputable def phase (D : Fin 3 → ℝ) (r p : ℝ) : ℝ := ∫ x in (0 : ℝ)..p, phaseDeriv D r x

open Classical in
/-- `δ_r`: one if the frequency `r = R / 2` is free at exactly one end, zero otherwise. By `order_parity` this is the parity of the order of `Q`
at `r`. -/
noncomputable def delta (m dn : ℕ) (lam : ℤ) (R : ℕ) : ℕ := if Xor (FreeEnd.leftFree m dn R) (FreeEnd.rightFree lam R) then 1 else 0

end PhaseRule
