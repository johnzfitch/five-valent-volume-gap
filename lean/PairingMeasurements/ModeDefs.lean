/-
"What the Three Pairings Measure" (`digammas.tex`), Section "One integer for three measurements": the projections onto the single levels of the operators `D_i`, and ordered products that contain them.
-/
import PairingMeasurements.JointDefs

namespace PairingMeasurements

open Matrix Finset VolumeGap ConservedQuantity ThreePairings

/-- The eigenvectors of `D_i` in the sector `H = h` at the level with the index `s`. -/
noncomputable def levelSpace (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 3) (H : ℤ) (s : ℕ) : Submodule ℂ (EuclideanSpace ℂ (SpinIndex (spins S d b))) :=
  sectorSpace (spins S d b) H ⊓
    Module.End.eigenspace (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ)

/-- A factor of an ordered product: a function of `D̂_i` or of `H`, or the projection onto the levels of `D_i` with the index `s` in all sectors. -/
inductive Item
  | meas (x : Meas)
  | mode (k : Fin 3) (s : ℕ)

def Item.Allowed : Item → Prop
  | .meas x => x.Allowed
  | .mode _ _ => True

/-- The operator of a factor. -/
noncomputable def Item.op (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) : Item → Module.End ℂ (EuclideanSpace ℂ (SpinIndex (spins S d b)))
  | .meas x => toEuclideanLin (x.op S d b)
  | .mode k s => ∑ H ∈ sectors S, ((levelSpace S d b k H s).starProjection : EuclideanSpace ℂ (SpinIndex (spins S d b)) →ₗ[ℂ] EuclideanSpace ℂ (SpinIndex (spins S d b)))

/-- The value of a factor at `H = h` and the mode with the index `t`. -/
def Item.val (H : ℤ) (t : ℕ) : Item → ℂ
  | .meas x => x.val H ((t + 1 : ℝ) ^ 2)
  | .mode _ s => if t = s then 1 else 0

end PairingMeasurements
