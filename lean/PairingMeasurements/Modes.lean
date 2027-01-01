/-
"What the Three Pairings Measure" (`digammas.tex`), Section "One integer for three measurements": the statements on single levels and on functions of the three operators.
-/
import PairingMeasurements.ModeDefs
import PairingMeasurements.ModeMain

namespace PairingMeasurements

open Matrix Finset VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

/-! ### FROZEN statements -/

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Proposition 8.1**: the projections onto the level with the index `s` in a sector agree in the limit, in operator norm. -/
theorem same_projections (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k k' : Fin 3) (s : ℕ) :
    Tendsto (fun b => ‖(levelSpace S d b k H s).starProjection - (levelSpace S d b k' H s).starProjection‖) atTop (𝓝 0) :=
  ModeP.same_projections hS hd hH k k' s

/-- **Proposition 8.1**, functions: for a continuous function that vanishes at infinity, the functions of the three rescaled operators agree in the limit, in operator norm on the invariant space. -/
theorem same_functions (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) (k k' : Fin 3) {f : ℝ → ℂ} (hf : Continuous f) (h0 : Tendsto f atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ ∈ invariantSpace (spins S d b), ‖act (matFun (opHat_herm S d b k) f) ψ - act (matFun (opHat_herm S d b k') f) ψ‖ ≤ ε * ‖ψ‖ :=
  ModeP.same_functions hS hd k k' hf h0 hε

/-- **Theorem 8.2** with the projections onto fixed mode numbers among the factors. -/
theorem joint_modes (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {w : List Item} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖inner ℂ ψ ((w.map (Item.op S d b)).prod ψ) - 1 / 2 * ∑ H ∈ ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ),
        ∑' t : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) t : ℂ) * (w.map (Item.val H t)).prod‖ < ε :=
  ModeP.joint_modes hp hr hw hε

end PairingMeasurements
