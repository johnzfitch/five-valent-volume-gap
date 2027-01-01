/-
"What the Three Pairings Measure" (`uniform_gap/growth/patterns/digammas/digammas.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
Theorem 3.1 and Corollary 3.5 are not stated here: the Lean proofs use exact identities for the eigenvectors in one sector instead.
Theorem 9.1 has no Lean proof; the case that Theorem 1.3 needs is proved. Of Theorem 6.1 the trace with a function `f(X / L)` is missing.
-/
import PairingMeasurements.Joint
import PairingMeasurements.Main
import PairingMeasurements.Modes
import PairingMeasurements.OrderedMain
import PairingMeasurements.StateBox

namespace Papers.Digammas

section

open PairingMeasurements
open Matrix VolumeGap ConservedQuantity ThreePairings PhaseRule Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.1** (Order one): for the operators `D_i` and `W_i(s)` of all three pairings; the index `0` is `D`. -/
theorem theorem_1_1_order_one (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) (s₀ : ℝ) :
    ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      |‖act (sector (spins S d b) r.1) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧ |‖act (sector (spins S d b) (-(r.1 : ℤ))) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧
      ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ r.1 ∧ H ≠ -(r.1 : ℤ)), ‖act (sector (spins S d b) H) ψ‖ ^ 2 ≤ C / bigL d b ∧
      ∀ k : Fin 3, ‖act (opD (spins S d b) (bigL d b) k - ∑ H ∈ sectors S, (tau d k H : ℂ) • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b) ∧
        ∀ s ∈ Icc (-s₀) s₀,
          ‖act (opW (spins S d b) (bigL d b) k s - ∑ H ∈ sectors S, ah d k H s • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b) :=
  PairingMeasurements.order_one hp hr s₀

/-- **Theorem 1.1**: Every index has a record, and only one. -/
theorem theorem_1_1_exists_record (hp : IsPatternOf S d m dn lam) (i : ℕ) :
    ∃! r, IsRecordOf S d m dn lam i r :=
  PairingMeasurements.exists_record hp i

/-- **Theorem 1.2** (Order `L⁻²`: a particle in a box): the levels: in the sector `H = ±r` the level of `D` with the index `s` is
`τ_h + (π² c_h (s + 1)² + o(1)) / L²`, `c_h = ¼ ∑ (q_h + i)⁻³`. -/
theorem theorem_1_2_box_levels (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {H : ℤ} (hH : H = r.1 ∨ H = -r.1) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s - tau d 0 H)) atTop
      (𝓝 (Real.pi ^ 2 * (1 / 4 * ∑' k : ℕ, 1 / (qh d 0 H + k) ^ 3) * (s + 1) ^ 2)) :=
  PairingMeasurements.box_levels hp hr hH s

/-- **Theorem 1.2**: the probabilities, with `θ = π (j + 1 - δ_r / 2)`. -/
theorem theorem_1_2_box_probability (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {H : ℤ} (hH : H = r.1 ∨ H = -r.1) (s : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ φ ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 →
      act (opD (spins S d b) (bigL d b) 0) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
        |‖inner ℂ φ (act (sector (spins S d b) H) ψ)‖ ^ 2 / ‖act (sector (spins S d b) H) ψ‖ ^ 2 - boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s| < ε :=
  PairingMeasurements.box_probability hp hr hH s hε

/-- **Theorem 1.2**: The limiting probabilities add up to one. -/
theorem theorem_1_2_box_total (θ : ℝ) :
    HasSum (boxProb θ) 1 :=
  PairingMeasurements.box_total θ

end

section

open PairingMeasurements
open Matrix Finset VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.2**: The limiting probabilities in closed form; the exceptional value is at `π (s + 1) = ±θ`. -/
theorem theorem_1_2_boxProb_eq (θ : ℝ) (s : ℕ) :
    boxProb θ s = if (Real.pi * (s + 1)) ^ 2 = θ ^ 2 then 1 / 2 else
    4 * (Real.pi * (s + 1)) ^ 2 * (1 - (-1) ^ (s + 1) * Real.cos θ) / ((Real.pi * (s + 1)) ^ 2 - θ ^ 2) ^ 2 :=
  PairingMeasurements.boxProb_eq θ s

end

section

open PairingMeasurements
open Matrix VolumeGap ConservedQuantity ThreePairings PhaseRule Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.3** (Order `L⁻¹`: the mean for equal spins): The numerical values of `C` and `V`. -/
theorem theorem_1_3_const_values :
    constC ∈ Ioo 1.36807 1.36808 ∧ constV ∈ Ioo 0.49861 0.49862 :=
  PairingMeasurements.const_values

/-- **Theorem 1.3**: for `J = 1` and four equal outer spins: the mean and the variance of `D`, given `H = ±1`. -/
theorem theorem_1_3_conditional_mean (i : ℕ) {H : ℤ} (hH : H = 2 ∨ H = -2) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    let v := act (sector (spins 2 0 b) H) ψ
    let μ := (inner ℂ v (act (opD (spins 2 0 b) (bigL 0 b) 0) v)).re / ‖v‖ ^ 2
    |bigL 0 b * (μ + Real.eulerMascheroniConstant) - constC| < ε ∧
      |bigL 0 b * (‖act (opD (spins 2 0 b) (bigL 0 b) 0) v‖ ^ 2 / ‖v‖ ^ 2 - μ ^ 2) - constV| < ε :=
  PairingMeasurements.conditional_mean i hH hε

/-- **Theorem 1.3**: without the condition. -/
theorem theorem_1_3_unconditional_mean (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    let μ := (inner ℂ ψ (act (opD (spins 2 0 b) (bigL 0 b) 0) ψ)).re
    |bigL 0 b * (μ + Real.eulerMascheroniConstant) - (constC + Real.eulerMascheroniConstant - 1 / 2)| < ε ∧
      |bigL 0 b * (‖act (opD (spins 2 0 b) (bigL 0 b) 0) ψ‖ ^ 2 - μ ^ 2) -
        (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)| < ε :=
  PairingMeasurements.unconditional_mean i hε

end

section

open PairingMeasurements
open Matrix Finset VolumeGap ConservedQuantity ThreePairings Filter Topology

/-- **Theorem 5.1** (All three pairings): On a state every ordered product of operators `W_i(s)`, of bounded continuous functions of the `D_i` and of
functions of `H` acts, up to `o(1)`, as the product of the scalars of its factors in each sector `H = h`; its expectation tends to the average of
these products at `h = r` and `h = -r`. -/
theorem theorem_5_1 {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r)
    {w : List Factor} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖act (w.map (Factor.op S d b)).prod ψ - ∑ H ∈ sectors S, (w.map (Factor.val d H)).prod • act (sector (spins S d b) H) ψ‖ < ε ∧
        ‖inner ℂ ψ (act (w.map (Factor.op S d b)).prod ψ) - ((w.map (Factor.val d r.1)).prod + (w.map (Factor.val d (-(r.1 : ℤ)))).prod) / 2‖ < ε :=
  PairingMeasurements.ordered_products hp hr hw hε

end

section

open PairingMeasurements
open Matrix VolumeGap ConservedQuantity ThreePairings PhaseRule Set Filter Topology MeasureTheory

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Theorem 6.1** (The number of levels below a fixed energy): the number of levels of `D` below a fixed energy `E` in the sector `H = h` is
`L p(E) / π + o(L)`, where `p(E)` is the positive solution of `Re ψ(q_h + ip/2) = E`, and zero for `E ≤ ψ(q_h)`. The operator is bounded below,
uniformly in the spins. The trace with a function `f(X / L)` is not proved in Lean. -/
theorem theorem_6_1 (hp : IsPatternOf S d m dn lam) {H : ℤ} (hH : H ∈ sectors S) :
    (∃ C : ℝ, ∀ b, ∀ v ∈ sectorSpace (spins S d b) H, -C * ‖v‖ ^ 2 ≤ (inner ℂ v (act (opD (spins S d b) (bigL d b) 0) v)).re) ∧
      ∀ E p : ℝ, (E ≤ tau d 0 H ∧ p = 0 ∨ 0 < p ∧ (logDeriv Complex.Gamma (qh d 0 H + Complex.I * p / 2)).re = E) →
        Tendsto (fun b => (countBelow (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) E : ℝ) / bigL d b) atTop (𝓝 (p / Real.pi)) :=
  PairingMeasurements.levels_below hp hH

end

section

open PairingMeasurements
open Matrix Finset VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Theorem 7.1** (The first levels): for each of the three operators and in every sector: the level with the index `s` is
`τ_h + (π² c_h (s + 1)² + o(1)) / L²`. -/
theorem theorem_7_1_first_levels (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k : Fin 3) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s - tau d k H)) atTop
      (𝓝 (Real.pi ^ 2 * boxC d k H * (s + 1) ^ 2)) :=
  PairingMeasurements.first_levels hS hd hH k s

end

section

open PairingMeasurements PairingMeasurements.StateSite
open Matrix Finset VolumeGap ConservedQuantity ThreePairings ThreePairings.Wave SectorRow Radial SectorDat Filter Topology PairingMeasurements.State HalfStrip Form PairingMeasurements.Spec
open PairingMeasurements.Wave (ew Par mm mm_zero cq)

variable {S : ℕ} {d : Fin 4 → ℕ}

/-- **Theorem 7.1**: In every sector a unit eigenvector of `D` at the level with the index `s` tends to the normalized sine, up to a phase. -/
theorem theorem_7_1_first_vectors (hev : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, Nonempty (Model S d b H) ∧ ∀ m : Model S d b H, 0 < ‖sinePhys m s‖ ∧
    ∀ φ ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → act (opD (spins S d b) (bigL d b) 0) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
      1 - ε ≤ ang (sinePhys m s) φ :=
  PairingMeasurements.StateSite.first_vectors hev hH s hε

end

section

open PairingMeasurements
open Matrix Finset VolumeGap ConservedQuantity ThreePairings PhaseRule Filter Topology

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- **Theorem 7.1**: in every sector the eigenvectors of two of the operators `D_i` at the level with the same index agree in the limit, up to a
phase. For `k = k'` it says that the level is simple for large spins. -/
theorem theorem_7_1_same_levels (hS : 0 < S) (hd : Even (S + d 0 + d 1 + d 2 + d 3)) {H : ℤ} (hH : H ∈ sectors S) (k k' : Fin 3) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ φ ∈ sectorSpace (spins S d b) H, ∀ φ' ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 → ‖φ'‖ = 1 →
      act (opD (spins S d b) (bigL d b) k) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
      act (opD (spins S d b) (bigL d b) k') φ' = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) k')) (sectorSpace (spins S d b) H) s : ℂ) • φ' →
        1 - ε < ‖inner ℂ φ φ'‖ ^ 2 :=
  PairingMeasurements.same_levels hS hd hH k k' s hε

/-- **Theorem 8.2** (The probabilities): on a state `(H, D̂₁, D̂₂, D̂₃)` tends to `(h, s², s², s²)`, where `h = ±r` with probability `1/2` each, and
independently `s = 1, 2, …` has the probabilities `boxProb θ`, `θ = π (j + 1 - δ_r / 2)`. The convergence is that of the expectations of all ordered
products. -/
theorem theorem_8_2_joint_law (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {w : List Meas} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖inner ℂ ψ (act (w.map (Meas.op S d b)).prod ψ) - 1 / 2 * ∑ H ∈ ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ),
        ∑' s : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s : ℂ) * (w.map (Meas.val H ((s + 1 : ℝ) ^ 2))).prod‖ < ε :=
  PairingMeasurements.joint_law hp hr hw hε

/-- **Theorem 8.2**: with the projections onto fixed mode numbers among the factors. -/
theorem theorem_8_2_joint_modes (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {w : List Item} (hw : ∀ x ∈ w, x.Allowed) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      ‖inner ℂ ψ ((w.map (Item.op S d b)).prod ψ) - 1 / 2 * ∑ H ∈ ({(r.1 : ℤ), -(r.1 : ℤ)} : Finset ℤ),
        ∑' t : ℕ, (boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) t : ℂ) * (w.map (Item.val H t)).prod‖ < ε :=
  PairingMeasurements.joint_modes hp hr hw hε

end

end Papers.Digammas
