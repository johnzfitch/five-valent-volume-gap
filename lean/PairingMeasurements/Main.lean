/-
"What the Three Pairings Measure" (`uniform_gap/growth/patterns`, `digammas.tex`): Theorems 1.1, 1.2 and 1.3, the theorem on all three pairings, and the number of levels
below a fixed energy.

The common spin is `S / 2`, and the outer spins are `(b + d₀) / 2, …, (b + d₃) / 2` with fixed `d` and `b → ∞`, as in `ThreePairings.Main`. The spins `j₁, …, j₅` have the
indices `0, …, 4`. A sector `H = h` is given by `H = 2h`.
-/
import ThreePairings.Main
import PairingMeasurements.Defs
import PairingMeasurements.BoxTotal
import PairingMeasurements.BoxProb
import PairingMeasurements.Const
import PairingMeasurements.CountSquare
import PairingMeasurements.SpecLevels
import PairingMeasurements.SpecBox
import PairingMeasurements.Record
import PairingMeasurements.ProfMain
import PairingMeasurements.StateOne
import PairingMeasurements.StateBox

namespace PairingMeasurements

open Matrix VolumeGap ConservedQuantity ThreePairings PhaseRule Set Filter Topology MeasureTheory

/-! ### FROZEN statements -/

variable {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ}

/-- Every index has a record, and only one. -/
theorem exists_record (hp : IsPatternOf S d m dn lam) (i : ℕ) : ∃! r, IsRecordOf S d m dn lam i r :=
  Record.exists_record hp i

/-- **Theorem 1.1** and the theorem on all three pairings, for `D_i` and `W_i(s)`; the index `0` is `D`. -/
theorem order_one (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) (s₀ : ℝ) :
    ∃ C : ℝ, ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ →
      |‖act (sector (spins S d b) r.1) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧ |‖act (sector (spins S d b) (-(r.1 : ℤ))) ψ‖ ^ 2 - 1 / 2| ≤ C / bigL d b ∧
      ∑ H ∈ (sectors S).filter (fun H : ℤ => H ≠ r.1 ∧ H ≠ -(r.1 : ℤ)), ‖act (sector (spins S d b) H) ψ‖ ^ 2 ≤ C / bigL d b ∧
      ∀ k : Fin 3, ‖act (opD (spins S d b) (bigL d b) k - ∑ H ∈ sectors S, (tau d k H : ℂ) • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b) ∧
        ∀ s ∈ Icc (-s₀) s₀,
          ‖act (opW (spins S d b) (bigL d b) k s - ∑ H ∈ sectors S, ah d k H s • sector (spins S d b) H) ψ‖ ≤ C / √(bigL d b) := by
  exact StateSite.order_one_state hp hr s₀

/-- **Theorem 1.2**, the levels: in the sector `H = ±r` the level of `D` with the index `s` is `τ_h + (π² c_h (s + 1)² + o(1)) / L²`,
`c_h = ¼ ∑ (q_h + i)⁻³`. -/
theorem box_levels (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {H : ℤ} (hH : H = r.1 ∨ H = -r.1) (s : ℕ) :
    Tendsto (fun b => bigL d b ^ 2 * (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s - tau d 0 H)) atTop
      (𝓝 (Real.pi ^ 2 * (1 / 4 * ∑' k : ℕ, 1 / (qh d 0 H + k) ^ 3) * (s + 1) ^ 2)) := by
  exact Spec.box hp.2.1 (Spec.record_sector hr.1 hH) s

/-- **Theorem 1.2**, the probabilities, with `θ = π (j + 1 - δ_r / 2)`. -/
theorem box_probability (hp : IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S d m dn lam i r) {H : ℤ} (hH : H = r.1 ∨ H = -r.1) (s : ℕ)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState S d b i ψ → ∀ φ ∈ sectorSpace (spins S d b) H, ‖φ‖ = 1 →
      act (opD (spins S d b) (bigL d b) 0) φ = (lowest (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) s : ℂ) • φ →
        |‖inner ℂ φ (act (sector (spins S d b) H) ψ)‖ ^ 2 / ‖act (sector (spins S d b) H) ψ‖ ^ 2 - boxProb (Real.pi * (r.2 + 1 - delta m dn lam r.1 / 2)) s| < ε := by
  exact StateSite.box_probability_state hp hr hH s hε

/-- The limiting probabilities add up to one. -/
theorem box_total (θ : ℝ) : HasSum (boxProb θ) 1 := BoxTotal.total θ

/-- `b_l = log (l + 1) - ½ (ψ(l) + ψ(l + 2))`, with `l = k + 1`. -/
noncomputable def meanTerm (k : ℕ) : ℝ := Real.log (k + 2) - 1 / 2 * (psi (k + 1) + psi (k + 3))

/-- The constants `C` and `V` of Theorem 1.3. -/
noncomputable def constC : ℝ := ∑' k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * meanTerm k

@[inherit_doc constC]
noncomputable def constV : ℝ := ∑' k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * meanTerm k ^ 2

/-- The numerical values of `C` and `V`. -/
theorem const_values : constC ∈ Ioo 1.36807 1.36808 ∧ constV ∈ Ioo 0.49861 0.49862 := by
  have h : ∀ k : ℕ, meanTerm k = ConstNum.term (k + 2) := fun k => by
    have hk : (0 : ℝ) ≤ k := k.cast_nonneg
    have h1 := ConstNum.psi_succ (x := (k : ℝ) + 1) (by linarith)
    have h2 := ConstNum.psi_succ (x := (k : ℝ) + 2) (by linarith)
    have e1 : (k : ℝ) + 1 + 1 = k + 2 := by ring
    have e2 : (k : ℝ) + 2 + 1 = k + 3 := by ring
    have e3 : (k : ℝ) + 2 - 1 = k + 1 := by ring
    rw [e1] at h1
    rw [e2] at h2
    unfold meanTerm psi ConstNum.term ConstNum.lg
    rw [h2, h1, e3]
    field_simp; ring
  have w : ∀ k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) = ConstNum.wt (k + 2) := fun k => by
    unfold ConstNum.wt; congr 1 <;> ring
  have hC := ConstNum.sum_C.2
  have hV := ConstNum.sum_V
  unfold constC constV
  simp_rw [h, w]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [hC.1, hC.2, hV.1, hV.2]

/-- **Theorem 1.3**, for `J = 1` and four equal outer spins: the mean and the variance of `D`, given `H = ±1`. -/
theorem conditional_mean (i : ℕ) {H : ℤ} (hH : H = 2 ∨ H = -2) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    let v := act (sector (spins 2 0 b) H) ψ
    let μ := (inner ℂ v (act (opD (spins 2 0 b) (bigL 0 b) 0) v)).re / ‖v‖ ^ 2
    |bigL 0 b * (μ + Real.eulerMascheroniConstant) - constC| < ε ∧
      |bigL 0 b * (‖act (opD (spins 2 0 b) (bigL 0 b) 0) v‖ ^ 2 / ‖v‖ ^ 2 - μ ^ 2) - constV| < ε :=
  Prof.conditional_mean i hH hε

/-- **Theorem 1.3**, without the condition. -/
theorem unconditional_mean (i : ℕ) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ →
    let μ := (inner ℂ ψ (act (opD (spins 2 0 b) (bigL 0 b) 0) ψ)).re
    |bigL 0 b * (μ + Real.eulerMascheroniConstant) - (constC + Real.eulerMascheroniConstant - 1 / 2)| < ε ∧
      |bigL 0 b * (‖act (opD (spins 2 0 b) (bigL 0 b) 0) ψ‖ ^ 2 - μ ^ 2) -
        (constV + 1 / 2 - Real.eulerMascheroniConstant + Real.eulerMascheroniConstant ^ 2)| < ε :=
  Prof.unconditional_mean i hε

/-- The number of levels of `D` below a fixed energy `E` in the sector `H = h`: it is `L p(E) / π + o(L)`, where `p(E)` is the positive solution of
`Re ψ(q_h + ip/2) = E`, and zero for `E ≤ ψ(q_h)`. The operator is bounded below, uniformly in the spins. -/
theorem levels_below (hp : IsPatternOf S d m dn lam) {H : ℤ} (hH : H ∈ sectors S) :
    (∃ C : ℝ, ∀ b, ∀ v ∈ sectorSpace (spins S d b) H, -C * ‖v‖ ^ 2 ≤ (inner ℂ v (act (opD (spins S d b) (bigL d b) 0) v)).re) ∧
      ∀ E p : ℝ, (E ≤ tau d 0 H ∧ p = 0 ∨ 0 < p ∧ (logDeriv Complex.Gamma (qh d 0 H + Complex.I * p / 2)).re = E) →
        Tendsto (fun b => (countBelow (toEuclideanLin (opD (spins S d b) (bigL d b) 0)) (sectorSpace (spins S d b) H) E : ℝ) / bigL d b) atTop (𝓝 (p / Real.pi)) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨C, hC⟩ := Square.lower_spins S d
    refine ⟨C, fun b v _ => (hC b v).trans (le_of_eq ?_)⟩
    have h : opD (spins S d b) (bigL d b) 0 = pairFun (spins S d b) 1 2 (fun l => ((Real.log (1 + l) : ℝ) : ℂ)) +
        pairFun (spins S d b) 2 3 (fun l => ((Real.log (1 + l) - bigL d b : ℝ) : ℂ)) := by
      simp only [opD, funX, funY, logFun, cons_val_zero]
    rw [h]
    exact Square.lower_eq _ _ v
  · exact Spec.levels hp.2.1 hH

end PairingMeasurements
