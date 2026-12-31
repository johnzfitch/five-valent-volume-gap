/-
"The Volume Gap at Five-Valent Vertices", Sections 2 and 4: the volume operator of a vertex, built
from the spin matrices.

This file has only definitions. The space of a vertex with `n` edges of the doubled spins
`a 0, …, a (n - 1)` is the space of functions on `∀ I, Fin (a I + 1)`, the tensor product of the spin
representations in the weight basis. `spinOn a I k` is the component `k` of the angular momentum
`J_I` of the edge `I`. The edges are numbered from `0`: the paper's edge `I` is `I - 1` here.
-/
import VolumeGap.Grid

namespace VolumeGap

open Matrix Finset

/-! ### FROZEN definitions -/

/-- The raising matrix of spin `a / 2` in the weight basis. The index `i` is the state of weight
`a / 2 - i`, and `J₊` maps it to the state `i - 1` with the factor `√(i (a + 1 - i))`. -/
noncomputable def spinPlus (a : ℕ) : Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ := fun p q =>
  if (p : ℕ) + 1 = q then ((√((q : ℝ) * ((a : ℝ) + 1 - q)) : ℝ) : ℂ) else 0

/-- The spin matrices `J¹, J², J³` of spin `a / 2`:
`J¹ = (J₊ + J₊*) / 2`, `J² = (J₊ - J₊*) / (2i)`, `J³ = diag (a/2 - i)`. -/
noncomputable def spinMat (a : ℕ) : Fin 3 → Matrix (Fin (a + 1)) (Fin (a + 1)) ℂ
  | 0 => (1 / 2 : ℂ) • (spinPlus a + (spinPlus a)ᴴ)
  | 1 => (1 / (2 * Complex.I) : ℂ) • (spinPlus a - (spinPlus a)ᴴ)
  | 2 => diagonal fun i => (a : ℂ) / 2 - (i : ℕ)

/-- The states of the vertex in the weight basis: one weight for each edge. -/
abbrev SpinIndex {n : ℕ} (a : Fin n → ℕ) : Type := ∀ I, Fin (a I + 1)

/-- The component `k` of the angular momentum of the edge `I`, acting on the tensor product. -/
noncomputable def spinOn {n : ℕ} (a : Fin n → ℕ) (I : Fin n) (k : Fin 3) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := fun p q =>
  if ∀ L, L ≠ I → p L = q L then spinMat (a I) k (p I) (q I) else 0

/-- The scalar product `J_I · J_K`. -/
noncomputable def spinDot {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ := ∑ k, spinOn a I k * spinOn a K k

/-- The triple product `J_I · (J_K × J_L)`. -/
noncomputable def tripleProduct {n : ℕ} (a : Fin n → ℕ) (I K L : Fin n) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  ∑ k : Fin 3, spinOn a I k * (spinOn a K (k + 1) * spinOn a L (k + 2) -
    spinOn a K (k + 2) * spinOn a L (k + 1))

/-- The invariant space `Inv(j₁ ⊗ … ⊗ j_n)`: the vectors annihilated by the total angular
momentum. -/
noncomputable def invariantSpace {n : ℕ} (a : Fin n → ℕ) :
    Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  ⨅ k : Fin 3, LinearMap.ker (toEuclideanLin (∑ I, spinOn a I k))

/-- Brunnemann and Rideout's matrix `Q = ∑_{I<K<L} ε(IKL) q̂_{IKL}`, `q̂_{IKL} = -4i J_I·(J_K × J_L)`,
for a sign `ε I K L` for each three edges. -/
noncomputable def volumeQ {n : ℕ} (a : Fin n → ℕ) (ε : Fin n → Fin n → Fin n → ℝ) :
    Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  ∑ I, ∑ K, ∑ L, if I < K ∧ K < L then
    ((ε I K L : ℝ) : ℂ) • ((-4 * Complex.I) • tripleProduct a I K L) else 0

/-- The normal form `A_{α,β} = -4i [α J₁·(J₂×J₃) + β J₁·(J₄×J₅)]` of (1). -/
noncomputable def normalForm (α β : ℝ) (a : Fin 5 → ℕ) : Matrix (SpinIndex a) (SpinIndex a) ℂ :=
  (-4 * Complex.I) • ((α : ℂ) • tripleProduct a 0 1 2 + (β : ℂ) • tripleProduct a 0 3 4)

/-- `μ` is an eigenvalue of the matrix `A` on the invariant space. -/
def IsInvEigenvalue {n : ℕ} (a : Fin n → ℕ) (A : Matrix (SpinIndex a) (SpinIndex a) ℂ) (μ : ℂ) :
    Prop :=
  ∃ ψ ∈ invariantSpace a, ψ ≠ 0 ∧ toEuclideanLin A ψ = μ • ψ

end VolumeGap
