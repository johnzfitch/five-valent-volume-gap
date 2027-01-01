/-
"What the Three Pairings Measure": the definitions of `PairingMeasurements.Main`, in their own file, so that the proofs can use them.

The common spin is `S / 2`, and the outer spins are `(b + d₀) / 2, …, (b + d₃) / 2` with fixed `d` and `b → ∞`, as in `ThreePairings.Main`. The spins `j₁, …, j₅` have the
indices `0, …, 4`. A sector `H = h` is given by `H = 2h`.
-/
import ThreePairings.Defs

namespace PairingMeasurements

open Matrix VolumeGap ConservedQuantity ThreePairings PhaseRule Set Filter Topology MeasureTheory

/-! ### FROZEN definitions: the operators -/

/-- `L = log M`. -/
noncomputable def bigL (d : Fin 4 → ℕ) (b : ℕ) : ℝ := Real.log (bigM d b)

/-- `f(log (1 + l))` for the spin `l` of a pair. -/
noncomputable def logFun {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) (f : ℝ → ℂ) : Op a := pairFun a I K fun l => f (Real.log (1 + l))

/-- `S = (-1)^{l - |j_I - j_K|}`. -/
noncomputable def signOp {n : ℕ} (a : Fin n → ℕ) (I K : Fin n) : Op a := pairFun a I K fun l => (Real.cos (Real.pi * (l - |(a I : ℝ) - a K| / 2)) : ℂ)

/-- `f(X_i)` for the three pairings; the index `0, 1, 2` stands for `i = 3, 2, 4`. The first one belongs to the order `2, 3, 4`. -/
noncomputable def funX (a : Fin 5 → ℕ) (i : Fin 3) (f : ℝ → ℂ) : Op a :=
  ![logFun a 1 2 f, logFun a 1 2 f, signOp a 2 3 * logFun a 1 3 f * signOp a 2 3] i

/-- `f(Y_i)`, where `Y_i` is the other logarithm minus `L`. -/
noncomputable def funY (a : Fin 5 → ℕ) (L : ℝ) (i : Fin 3) (f : ℝ → ℂ) : Op a :=
  ![logFun a 2 3 fun x => f (x - L), signOp a 1 2 * logFun a 1 3 (fun x => f (x - L)) * signOp a 1 2, logFun a 2 3 fun x => f (x - L)] i

/-- `D_i = X_i + Y_i`; `D₀ = log (1 + l₂₃) + log (1 + l₃₄) - L` is the operator `D`. -/
noncomputable def opD (a : Fin 5 → ℕ) (L : ℝ) (i : Fin 3) : Op a := funX a i (fun x => x) + funY a L i (fun x => x)

/-- `W_i(s) = e^{i s X_i} e^{i s Y_i}`. -/
noncomputable def opW (a : Fin 5 → ℕ) (L : ℝ) (i : Fin 3) (s : ℝ) : Op a :=
  funX a i (fun x => Complex.exp (Complex.I * s * x)) * funY a L i (fun x => Complex.exp (Complex.I * s * x))

open Classical in
/-- `P_h`, the projection onto `H = l₁₅ - j₅ = h`, `H = 2h`. -/
noncomputable def sector (a : Fin 5 → ℕ) (H : ℤ) : Op a := pairFun a 0 4 fun l => if 2 * l = a 4 + H then 1 else 0

/-- The values `2h = -S, -S + 2, …, S`. -/
def sectors (S : ℕ) : Finset ℤ := (Finset.range (S + 1)).image fun u : ℕ => 2 * (u : ℤ) - S

/-- `κ_i`, for the outer spins `(b + d) / 2`. -/
noncomputable def kap (d : Fin 4 → ℕ) (i : Fin 3) : ℝ :=
  ![((d 0 : ℝ) + d 2 - d 1 - d 3) / 2, ((d 1 : ℝ) + d 2 - d 0 - d 3) / 2, ((d 0 : ℝ) + d 1 - d 2 - d 3) / 2] i

/-- `q_h = (1 + |κ - h|) / 2`. -/
noncomputable def qh (d : Fin 4 → ℕ) (i : Fin 3) (H : ℤ) : ℝ := (1 + |kap d i - H / 2|) / 2

/-- `τ_h = ψ(q_h)`. -/
noncomputable def tau (d : Fin 4 → ℕ) (i : Fin 3) (H : ℤ) : ℝ := psi (qh d i H)

/-- `a_h(s) = Γ(q_h + i s / 2) / Γ(q_h - i s / 2)`. -/
noncomputable def ah (d : Fin 4 → ℕ) (i : Fin 3) (H : ℤ) (s : ℝ) : ℂ :=
  Complex.Gamma (qh d i H + Complex.I * s / 2) / Complex.Gamma (qh d i H - Complex.I * s / 2)

/-! ### FROZEN definitions: the state and its record -/

/-- `ψ` is a unit eigenvector at the positive level with the index `i`, or at its negative. -/
def IsState (S : ℕ) (d : Fin 4 → ℕ) (b i : ℕ) (ψ : EuclideanSpace ℂ (SpinIndex (spins S d b))) : Prop :=
  IsUnitEigen (spins S d b) (q S d b i) ψ ∨ IsUnitEigen (spins S d b) (-q S d b i) ψ

/-- The action of a matrix on states. -/
noncomputable abbrev act {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (ψ : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι := toEuclideanLin A ψ

/-- The number `s` in increasing order among the eigenvalues of a symmetric operator on a subspace `W`, by the min-max principle; the index starts at `0`. -/
noncomputable def lowest {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) (W : Submodule ℂ E) (s : ℕ) : ℝ :=
  sInf {x | ∃ V ≤ W, Module.finrank ℂ V = s + 1 ∧ ∀ v ∈ V, (inner ℂ v (A v)).re ≤ x * ‖v‖ ^ 2}

/-- The number of eigenvalues `≤ x` of a symmetric operator on a subspace `W`. -/
noncomputable def countBelow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →ₗ[ℂ] E) (W : Submodule ℂ E) (x : ℝ) : ℕ :=
  sSup {k | ∃ V ≤ W, Module.finrank ℂ V = k ∧ ∀ v ∈ V, (inner ℂ v (A v)).re ≤ x * ‖v‖ ^ 2}

/-- The sector `H = h` of the invariant space. -/
noncomputable def sectorSpace (a : Fin 5 → ℕ) (H : ℤ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex a)) :=
  invariantSpace a ⊓ LinearMap.ker (toEuclideanLin (1 - sector a H))

end PairingMeasurements
