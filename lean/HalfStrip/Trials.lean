/-
"The Spectrum on the Half-Strip" (`strip.tex`), Section 9: the convergent upper bounds, for continuous piecewise polynomials on a fixed finite
partition of `0 ≤ x ≤ 1`, `x = e^(-s)`. The partition with one interval gives the global polynomials of `HalfStrip/Main.lean`.
-/
import HalfStrip.TrialsConv

namespace HalfStrip

open MeasureTheory Set

/-! ### FROZEN definitions -/

/-- The breakpoints `0 = x₀ < x₁ < … < x_N = 1`. -/
structure IsPartition (N : ℕ) (x : ℕ → ℝ) : Prop where
  zero : x 0 = 0
  one : x N = 1
  lt : ∀ i < N, x i < x (i + 1)

/-- `P` agrees with a polynomial of degree at most `D` on each closed interval of the partition. So `P` is continuous on `[0, 1]`. -/
def IsPiecewise (N : ℕ) (x : ℕ → ℝ) (D : ℕ) (P : ℝ → ℝ) : Prop :=
  ∀ i < N, ∃ p : Polynomial ℝ, p.natDegree ≤ D ∧ ∀ y ∈ Icc (x i) (x (i + 1)), P y = p.eval y

/-- The function (12), `F = x³ H² ∑_{n ≤ D} P_n(x) sin((n + 1/2) t)` with `x = e^(-s)`, `H = 1 + x² - 2x cos t`. -/
noncomputable def trialFun (D : ℕ) (P : ℕ → ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-p.1) ^ 3 * (1 + Real.exp (-p.1) ^ 2 - 2 * Real.exp (-p.1) * Real.cos p.2) ^ 2 *
    ∑ n ∈ Finset.range (D + 1), P n (Real.exp (-p.1)) * Real.sin ((n + 1 / 2) * p.2)

/-- The trial functions (12) with continuous piecewise polynomials `P_n` of degree at most `D` and `P_n(1) = 0`. -/
def IsPieceTrial (N : ℕ) (x : ℕ → ℝ) (D : ℕ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∃ P : ℕ → ℝ → ℝ, (∀ n, IsPiecewise N x D (P n) ∧ P n 1 = 0) ∧ ∀ p, F p = trialFun D P p

/-- Min-max over these trial functions. At the breakpoints the derivative in `ℒ F` need not exist; that is a null set. -/
noncomputable def pieceSigma (lam c : ℝ) (N : ℕ) (x : ℕ → ℝ) (D k : ℕ) : ℝ :=
  sInf {y | 0 ≤ y ∧ ∃ W : Submodule ℝ (H × H), (∀ q ∈ W, q ∈ testGraph 0 (1 / 2) lam c (IsPieceTrial N x D)) ∧ Module.finrank ℝ W = k + 1 ∧
    ∀ q ∈ W, ‖q.2‖ ≤ y * ‖q.1‖}

/-! ### FROZEN statements -/

/-- **Proposition 9.1**, continuous piecewise polynomials on a fixed partition: the min-max values decrease in `D` to `σ_k(c, λ)`, uniformly on
compact `c`-intervals. The space has the dimension `(D + 1) N D`. -/
theorem pieceSigma_converges {lam : ℤ} (hl : Odd lam) {N : ℕ} {x : ℕ → ℝ} (hx : IsPartition N x) (k : ℕ) :
    (∀ c > 0, ∀ D D' : ℕ, k + 1 ≤ (D + 1) * (N * D) → D ≤ D' →
      minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k ≤ pieceSigma lam c N x D' k ∧
        pieceSigma lam c N x D' k ≤ pieceSigma lam c N x D k) ∧
    ∀ c₀ c₁ : ℝ, 0 < c₀ → ∀ ε > 0, ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ c ∈ Icc c₀ c₁,
      pieceSigma lam c N x D k ≤ minMaxValue (Submodule.span ℝ (testGraph 0 (1 / 2) lam c IsWideCore)) k + ε := by
  exact Trial.converges ⟨hx.zero, hx.one, hx.lt⟩ hl k

/-- **Proposition 9.1**, the Gram matrices: for rational `c²`, rational breakpoints and rational coefficients, the inner products of the trial
functions and of their images are rational multiples of `π / 2`. -/
theorem pieceTrial_rational {lam : ℤ} {c : ℝ} (hc : ∃ q : ℚ, c ^ 2 = q) {N : ℕ} {x : ℕ → ℝ} (hx : IsPartition N x)
    (hxq : ∀ i ≤ N, ∃ q : ℚ, x i = q) {D : ℕ} {P Q : ℕ → ℝ → ℝ}
    (hP : ∀ n, (∀ i < N, ∃ p : Polynomial ℚ, p.natDegree ≤ D ∧ ∀ y ∈ Icc (x i) (x (i + 1)), P n y = (p.map (algebraMap ℚ ℝ)).eval y) ∧ P n 1 = 0)
    (hQ : ∀ n, (∀ i < N, ∃ p : Polynomial ℚ, p.natDegree ≤ D ∧ ∀ y ∈ Icc (x i) (x (i + 1)), Q n y = (p.map (algebraMap ℚ ℝ)).eval y) ∧ Q n 1 = 0) :
    (∃ q : ℚ, ∫ p in strip, trialFun D P p * trialFun D Q p = q * (Real.pi / 2)) ∧
      ∃ q : ℚ, ∫ p in strip, stripL 0 (1 / 2) lam c (trialFun D P) p * stripL 0 (1 / 2) lam c (trialFun D Q) p = q * (Real.pi / 2) := by
  exact Trial.tr_rational hc ⟨hx.zero, hx.one, hx.lt⟩ hxq (fun n i hi => ((hP n).1 i hi).imp fun _ h => h.2)
    (fun n i hi => ((hQ n).1 i hi).imp fun _ h => h.2) D

end HalfStrip
