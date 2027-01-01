/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved/conserved.tex`), Sections 1 to 4: the
definitions. The operators act on the full tensor product of the spin representations, as in `VolumeGap.Operator`.
Spins are doubled: `a I = 2 j_I`. The edges are numbered from `0`, so the paper's spins `1, …, 5` are the edges
`0, …, 4`, the common spin is the edge `0`, and `𝐚, 𝐛, 𝐜, 𝐞` are the edges `1, 2, 3, 4`.
-/
import VolumeGap.OperatorGrid
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.CStarAlgebra.Matrix

namespace ConservedQuantity

open Matrix Finset VolumeGap

/-! ### FROZEN definitions: functions of the spin of a pair -/

/-- The operators on the states of a vertex. -/
abbrev Op {n : ℕ} (a : Fin n → ℕ) : Type := Matrix (SpinIndex a) (SpinIndex a) ℂ

/-- `f(A)` for a Hermitian matrix `A` and a complex function `f` of a real variable: the same eigenvectors, with
the eigenvalue `f(μ)` in place of `μ`. -/
noncomputable def matFun {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (f : ℝ → ℂ) :
    Matrix ι ι ℂ :=
  (hA.eigenvectorUnitary : Matrix ι ι ℂ) * diagonal (fun i => f (hA.eigenvalues i)) *
    (hA.eigenvectorUnitary : Matrix ι ι ℂ)ᴴ

/-- `(J_I + J_K)²`. -/
noncomputable def pairCas {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) : Op a :=
  ∑ k, (spinOn a I k + spinOn a K k) * (spinOn a I k + spinOn a K k)

lemma pairCas_isHermitian {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) : (pairCas a I K).IsHermitian := by
  unfold pairCas
  refine isSelfAdjoint_sum _ fun k _ => ?_
  have h : (spinOn a I k + spinOn a K k)ᴴ = spinOn a I k + spinOn a K k :=
    ((spinOn_isHermitian a I k).add (spinOn_isHermitian a K k))
  change ((spinOn a I k + spinOn a K k) * (spinOn a I k + spinOn a K k))ᴴ = _
  rw [conjTranspose_mul, h]

/-- The spin `l ≥ 0` with `l (l + 1) = c`. -/
noncomputable def spinOf (c : ℝ) : ℝ := (√(1 + 4 * c) - 1) / 2

/-- `f(l_{IK})`, where `l_{IK} ≥ 0` is the spin operator of the pair, `l (l + 1) = (J_I + J_K)²`. -/
noncomputable def pairFun {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) (f : ℝ → ℂ) : Op a :=
  matFun (pairCas_isHermitian a I K) fun c => f (spinOf c)

/-- The digamma function `ψ = Γ'/Γ` on the real line. -/
noncomputable def psi (x : ℝ) : ℝ := logDeriv Real.Gamma x

/-! ### FROZEN definitions: the ring of four spins -/

/-- The Pauli matrices. -/
def pauli : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

/-- `L_I(u) = u + i σ·J_I`, a matrix of size two with operator entries. -/
noncomputable def lax {n : ℕ} (a : Fin n → ℕ) (I : Fin n) (u : ℂ) : Matrix (Fin 2) (Fin 2) (Op a) := fun p q =>
  (if p = q then u • (1 : Op a) else 0) + Complex.I • ∑ k, pauli k p q • spinOn a I k

/-- The transfer polynomial (4), `t(u) = ½ tr L₂(u) L₃(u) L₄(u) L₅(u)`. -/
noncomputable def transfer (a : Fin 5 → ℕ) (u : ℂ) : Op a :=
  (1 / 2 : ℂ) • Matrix.trace (lax a 1 u * lax a 2 u * lax a 3 u * lax a 4 u)

/-- The equal-weight operator (1), `T = J₁·(J₂ × J₃ + J₄ × J₅)`. -/
noncomputable def opT (a : Fin 5 → ℕ) : Op a := tripleProduct a 0 1 2 + tripleProduct a 0 3 4

/-- The operator (3), `Q = (𝐚·𝐛)(𝐜·𝐞) - (𝐚·𝐜)(𝐛·𝐞) + (𝐚·𝐞)(𝐛·𝐜)`. -/
noncomputable def opQ (a : Fin 5 → ℕ) : Op a :=
  spinDot a 1 2 * spinDot a 3 4 - spinDot a 1 3 * spinDot a 2 4 + spinDot a 1 4 * spinDot a 2 3

/-- `C_j = j (j + 1)` for the doubled spin `s = 2j`. -/
noncomputable def casR (s : ℕ) : ℝ := (s : ℝ) / 2 * ((s : ℝ) / 2 + 1)

/-- The digamma sum (7), `ψ(1 + l₂₃) + ψ(1 + l₃₄) + ψ(1 + l₄₅) + ψ(1 + l₅₂)`. -/
noncomputable def digammaSum (a : Fin 5 → ℕ) : Op a :=
  pairFun a 1 2 (fun l => psi (1 + l)) + pairFun a 2 3 (fun l => psi (1 + l)) +
    pairFun a 3 4 (fun l => psi (1 + l)) + pairFun a 4 1 (fun l => psi (1 + l))

/-- The operator (10) that exchanges two sites,
`U(s) = (-1)^(l - |j_I - j_K|) Γ(1 + l - i s) / Γ(1 + l + i s)`. -/
noncomputable def exchangeOp {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) (s : ℝ) : Op a :=
  pairFun a I K fun l =>
    Complex.exp (Real.pi * Complex.I * ((l - |(a I : ℝ) / 2 - (a K : ℝ) / 2| : ℝ) : ℂ)) *
      (Complex.Gamma (1 + l - Complex.I * s) / Complex.Gamma (1 + l + Complex.I * s))

/-! ### FROZEN definitions: the matrix elements of `Q` -/

/-- The link (15) of `Q` between the sites `p = (2l, 2c)` and `p - (2, 2)`:
`⅛ x_l y_c √(F(v) F(v - 1))` with `v = l + c`, `F(v) = v (v + 1) - C_J`. -/
noncomputable def linkSame (S a₂ a₃ a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  1 / 8 * √(pairLinkSq a₂ a₃ (p.1 / 2)) * √(pairLinkSq a₄ a₅ (p.2 / 2)) *
    √((((p.1 + p.2) / 2 : ℝ) * ((p.1 + p.2) / 2 + 1) - casR S) *
      (((p.1 + p.2) / 2 - 1 : ℝ) * ((p.1 + p.2) / 2) - casR S))

/-- The link (16) of `Q` between the sites `p = (2l, 2c)` and `p + (-2, 2)`:
`⅛ x_l y_{c+1} √(G(d) G(d - 1))` with `d = l - c`, `G(d) = C_J - d (d - 1)`. -/
noncomputable def linkOpp (S a₂ a₃ a₄ a₅ : ℕ) (p : ℤ × ℤ) : ℝ :=
  1 / 8 * √(pairLinkSq a₂ a₃ (p.1 / 2)) * √(pairLinkSq a₄ a₅ (p.2 / 2 + 1)) *
    √((casR S - ((p.1 - p.2) / 2 : ℝ) * ((p.1 - p.2) / 2 - 1)) *
      (casR S - ((p.1 - p.2) / 2 - 1 : ℝ) * ((p.1 - p.2) / 2 - 2)))

/-- The matrix of `Q` of Proposition 4.1 on the sites `(2l, 2c)`. -/
noncomputable def linksQ (S a₂ a₃ a₄ a₅ : ℕ) :
    Matrix (gridSite S a₂ a₃ a₄ a₅) (gridSite S a₂ a₃ a₄ a₅) ℝ := fun p q =>
  if p = q then
    1 / 4 * ((p.1.1 / 2 : ℝ) * (p.1.1 / 2 + 1) - (casR a₂ + casR a₃)) *
      ((p.1.2 / 2 : ℝ) * (p.1.2 / 2 + 1) - (casR a₄ + casR a₅))
  else if (q : ℤ × ℤ) = (p.1.1 - 2, p.1.2 - 2) then linkSame S a₂ a₃ a₄ a₅ p
  else if (p : ℤ × ℤ) = (q.1.1 - 2, q.1.2 - 2) then linkSame S a₂ a₃ a₄ a₅ q
  else if (q : ℤ × ℤ) = (p.1.1 - 2, p.1.2 + 2) then linkOpp S a₂ a₃ a₄ a₅ p
  else if (p : ℤ × ℤ) = (q.1.1 - 2, q.1.2 + 2) then linkOpp S a₂ a₃ a₄ a₅ q
  else 0

end ConservedQuantity
