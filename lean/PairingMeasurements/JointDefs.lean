/-
"What the Three Pairings Measure" (`digammas.tex`), Section "One integer for three measurements": the rescaled operators and the ordered products of their functions.
-/
import PairingMeasurements.OrderedMain
import PairingMeasurements.BoxProb

namespace PairingMeasurements

open Matrix Finset VolumeGap ConservedQuantity ThreePairings Filter Topology

/-- `c_h = ¼ ∑ (q_h + j)⁻³` for the pairing `i`. -/
noncomputable def boxC (d : Fin 4 → ℕ) (k : Fin 3) (H : ℤ) : ℝ := 1 / 4 * ∑' j : ℕ, 1 / (qh d k H + j) ^ 3

/-- `D̂_i`, sector by sector: `L² (D_i - τ_h) / (π² c_h)` on `H = h`. -/
noncomputable def opHat (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 3) : Op (spins S d b) :=
  ∑ H ∈ sectors S, ((bigL d b ^ 2 / (Real.pi ^ 2 * boxC d k H) : ℝ) : ℂ) • ((opD (spins S d b) (bigL d b) k - (tau d k H : ℂ) • (1 : Op (spins S d b))) * sector (spins S d b) H)

/-- The operators `D̂_i` are symmetric. -/
theorem opHat_herm (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) (k : Fin 3) : (opHat S d b k).IsHermitian := by
  have h1 : ∀ H, (sector (spins S d b) H)ᴴ = sector (spins S d b) H := fun H => Ordered.pair_herm 0 4 fun x => by split_ifs <;> simp
  have h2 := Ordered.opD_herm (spins S d b) (bigL d b) k
  unfold opHat IsHermitian
  rw [conjTranspose_sum]
  refine sum_congr rfl fun H _ => ?_
  have h3 : (opD (spins S d b) (bigL d b) k - (tau d k H : ℂ) • (1 : Op (spins S d b)))ᴴ = opD (spins S d b) (bigL d b) k - (tau d k H : ℂ) • 1 := by
    rw [conjTranspose_sub, conjTranspose_smul, conjTranspose_one, h2.eq, Complex.star_def, Complex.conj_ofReal]
  have h4 : Commute (opD (spins S d b) (bigL d b) k - (tau d k H : ℂ) • (1 : Op (spins S d b))) (sector (spins S d b) H) :=
    (Ordered.opD_comm _ k H).sub_left ((Commute.one_left _).smul_left _)
  rw [conjTranspose_smul, conjTranspose_mul, h1, h3, Complex.star_def, Complex.conj_ofReal, h4.eq]

/-- A factor of an ordered product: a function of `D̂_i`, or a function of `H`. -/
inductive Meas
  | D (k : Fin 3) (f : ℝ → ℂ)
  | H (g : ℤ → ℂ)

/-- The functions of the `D̂_i` are continuous and bounded. -/
def Meas.Allowed : Meas → Prop
  | .D _ f => Continuous f ∧ ∃ K : ℝ, ∀ x, ‖f x‖ ≤ K
  | .H _ => True

/-- The operator of a factor. -/
noncomputable def Meas.op (S : ℕ) (d : Fin 4 → ℕ) (b : ℕ) : Meas → Op (spins S d b)
  | .D k f => matFun (opHat_herm S d b k) f
  | .H g => ∑ H ∈ sectors S, g H • sector (spins S d b) H

/-- The value of a factor at `H = h` and `D̂₁ = D̂₂ = D̂₃ = x`. -/
def Meas.val (H : ℤ) (x : ℝ) : Meas → ℂ
  | .D _ f => f x
  | .H g => g H

end PairingMeasurements
