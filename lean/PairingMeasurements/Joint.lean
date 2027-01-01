/-
"What the Three Pairings Measure" (`digammas.tex`), Section "One integer for three measurements": the levels of the three operators `D_i` in a sector, and the joint law of `H` and the three
rescaled operators `D̂_i` on a state.
-/
import PairingMeasurements.JointDefs
import PairingMeasurements.ProbForm
import PairingMeasurements.JointLaw
import PairingMeasurements.StateSame
import PairingMeasurements.Main

namespace PairingMeasurements

open Matrix Finset VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

/-! ### FROZEN statements -/

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **The first levels**, for each of the three operators and in every sector: the level with the index `s` is `τ_h + (π² c_h (s + 1)² + o(1)) / L²`. -/
theorem first_levels (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H)) atTop
      (𝓝 (Real.pi ^ 2 * boxC d k H * (s + 1) ^ 2)) :=
  JointP.first_levels hS hd hH k s

/-- **The same projections**: in every sector the eigenvectors of two of the operators `D_i` at the level with the same index agree in the limit, up to a phase. For `k = k'` it says that the level
is simple for large spins. -/
theorem same_levels (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k k' : Fin 3) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ φ ∈ sectorSpace (spins S d b) H, ∀ φ' ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → ‖φ'‖ = 1 →
      act (opD (spins S d b) (bigL d b) k) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
      act (opD (spins S d b) (bigL d b) k') φ' = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k')) (sectorSpace (spins S d b) H) s : ℂ) • φ' →
        1 - ε < ‖inner ℂ φ φ'‖ ^ 2 :=
  StateSite.same_levels hS hd hH k k' s hε

/-- **The probabilities**: on a state `(H, D̂₁, D̂₂, D̂₃)` tends to `(h, s², s², s²)`, where `h = ±r` with probability `1/2` each, and independently `s = 1, 2, …` has the probabilities `boxProb θ`,
`θ = π (j + 1 - δ_r / 2)`. The convergence is that of the expectations of all ordered products. -/
theorem joint_law (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {w : List Meas} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖inner ℂ ψ (act (w.map (Meas.op S d b)).prod ψ) - 1 / 2 * ∑ H ∈ ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ),
        ∑' s : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s : ℂ) * (w.map (Meas.val H ((s + 1 : ℝ) ^ 2))).prod‖ < ε :=
  JointP.joint_law @box_probability @same_levels hp hr hw hε

/-- The limiting probabilities in closed form; the exceptional value is at `π (s + 1) = ±θ`. -/
theorem boxProb_eq (θ : ℝ) (s : ℕ) : boxProb θ s = if (Real.pi * (s + 1)) ^ 2 = θ ^ 2 then 1 / 2 else
    4 * (Real.pi * (s + 1)) ^ 2 * (1 - (-1) ^ (s + 1) * Real.cos θ) / ((Real.pi * (s + 1)) ^ 2 - θ ^ 2) ^ 2 :=
  ProbForm.boxProb_eq θ s

end PairingMeasurements
