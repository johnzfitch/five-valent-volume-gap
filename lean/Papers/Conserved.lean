/-
"The Other Conserved Quantity" (`uniform_gap/growth/patterns/conserved/conserved.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import ConservedQuantity.Digamma
import ConservedQuantity.DigammaState
import ConservedQuantity.Main
import ConservedQuantity.Mean
import ConservedQuantity.Reading

namespace Papers.Conserved

section

open ConservedQuantity
open Matrix Finset VolumeGap

/-- **Theorem 1.1** (Two coefficients of one polynomial): the commutation: `[t(u), t(v)] = 0`, on the whole tensor product. -/
theorem theorem_1_1_transfer_commute (a : Fin 5 → ℕ) (u v : ℂ) :
    Commute (transfer a u) (transfer a v) :=
  ConservedQuantity.transfer_commute a u v

/-- **Theorem 1.1**: formula (1.4): `t(u) = u⁴ - ½ (C_J - ∑ C_{j_i}) u² - u T + Q` on the invariant space. -/
theorem theorem_1_1_transfer_eq (a : Fin 5 → ℕ) (u : ℂ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (transfer a u) ψ =
      (u ^ 4 - 1 / 2 * ((casR (a 0) - (casR (a 1) + casR (a 2) + casR (a 3) + casR (a 4)) : ℝ) : ℂ) * u ^ 2) • ψ -
        u • toEuclideanLin (opT a) ψ + toEuclideanLin (opQ a) ψ :=
  ConservedQuantity.transfer_eq a u hψ

/-- **Theorem 1.1**: `[Q, T] = 0` on the invariant space. -/
theorem theorem_1_1_opQ_opT_comm (a : Fin 5 → ℕ) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (opQ a) (toEuclideanLin (opT a) ψ) = toEuclideanLin (opT a) (toEuclideanLin (opQ a) ψ) :=
  ConservedQuantity.opQ_opT_comm a hψ

/-- **Theorem 1.2** (Four equal outer spins): for four equal outer spins the digamma sum commutes with `t(u)`. -/
theorem theorem_1_2_digammaSum_commute (a : Fin 5 → ℕ) (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) (u : ℂ) :
    Commute (digammaSum a) (transfer a u) :=
  ConservedQuantity.digammaSum_commute a h2 h3 h4 u

/-- **Theorem 1.2**: and so with `T` and `Q`, on the invariant space, which the digamma sum preserves. -/
theorem theorem_1_2_digammaSum_comm_opT_opQ (a : Fin 5 → ℕ) (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    toEuclideanLin (digammaSum a) ψ ∈ invariantSpace a ∧
      toEuclideanLin (digammaSum a) (toEuclideanLin (opT a) ψ) =
        toEuclideanLin (opT a) (toEuclideanLin (digammaSum a) ψ) ∧
      toEuclideanLin (digammaSum a) (toEuclideanLin (opQ a) ψ) =
        toEuclideanLin (opQ a) (toEuclideanLin (digammaSum a) ψ) :=
  ConservedQuantity.digammaSum_comm_opT_opQ a h2 h3 h4 hψ

/-- **Theorem 1.2**: The spin operator of a pair: `l (l + 1) = (J_I + J_K)²` and `l ≥ 0`, so `pairFun` is what the text means by a function of `l`.
The eigenvalues of `l` are the numbers `|j_I - j_K|, …, j_I + j_K` in steps of one. -/
theorem theorem_1_2_pairSpin_spec {n : ℕ} (a : Fin n → ℕ) {I K : Fin n} (hIK : I ≠ K) :
    pairFun a I K (fun l => l * (l + 1)) = pairCas a I K ∧
      ∀ i, ∃ x : ℕ, |(a I : ℤ) - a K| ≤ x ∧ x ≤ a I + a K ∧ (x + a I + a K) % 2 = 0 ∧
        spinOf ((pairCas_isHermitian a I K).eigenvalues i) = (x : ℝ) / 2 :=
  ConservedQuantity.pairSpin_spec a hIK

end

section

open ConservedQuantity
open Matrix VolumeGap Set Filter Topology

/-- **Theorem 1.3** (Reading the weight and the frequency): a unit eigenvector at a fixed positive level of `8T` with the record `(r, j)`, or at its
negative, is an eigenvector of `Q` as well, and `𝒬 + i𝒯` has the value `(r ± ip)² + O(M^{-1/4} (log M)⁴)`. -/
theorem theorem_1_3 {S : ℕ} {d : Fin 4 → ℕ} {m dn : ℕ} {lam : ℤ} (hp : ThreePairings.IsPatternOf S d m dn lam) {i : ℕ} {r : ℕ × ℕ}
    (hr : ThreePairings.IsRecordOf S d m dn lam i r) :
    ∃ C : ℝ, ∀ᶠ b in atTop, ∃ p, IsFrequency S m dn lam (ThreePairings.bigM d b) r p ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, ThreePairings.IsUnitEigen (ThreePairings.spins S d b) (s * ThreePairings.q S d b i) ψ →
        ∃ x y : ℝ, toEuclideanLin (calQ (ThreePairings.spins S d b)) ψ = (x : ℂ) • ψ ∧ toEuclideanLin (calT (ThreePairings.spins S d b)) ψ = (y : ℂ) • ψ ∧
          ‖(x + Complex.I * y) - ((r.1 / 2 : ℝ) + Complex.I * (s * p : ℝ)) ^ 2‖ ≤
            C * ThreePairings.bigM d b ^ (-(1 / 4) : ℝ) * Real.log (ThreePairings.bigM d b) ^ 4 :=
  ConservedQuantity.reading hp hr

/-- **Theorem 1.4** (The value of the digamma sum): for four equal outer spins `b / 2` the same vectors are eigenvectors of the digamma sum (1.5), with
the value `2 log M + 2 Re ψ((1 + r + ip) / 2) + O(M^{-η})`, `M = b + 1`. -/
theorem theorem_1_4_digamma_value {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : ThreePairings.IsRecordOf S 0 0 0 0 i r) :
    ∃ η > (0 : ℝ), ∃ C : ℝ, ∀ᶠ b : ℕ in atTop, ∃ p, IsFrequency S 0 0 0 (b + 1) r p ∧
      ∀ s ∈ ({1, -1} : Set ℝ), ∀ ψ, ThreePairings.IsUnitEigen (ThreePairings.spins S 0 b) (s * ThreePairings.q S 0 b i) ψ →
        ∃ e : ℝ, toEuclideanLin (digammaSum (ThreePairings.spins S 0 b)) ψ = (e : ℂ) • ψ ∧
          |e - (2 * Real.log (b + 1) + 2 * (logDeriv Complex.Gamma ((1 + (r.1 / 2 : ℝ) + Complex.I * p) / 2)).re)| ≤ C * ((b : ℝ) + 1) ^ (-η) :=
  ConservedQuantity.digamma_value hS hS2 hr

end

section

open ConservedQuantity
open Matrix Finset VolumeGap

variable {a : Fin 5 → ℕ}

/-- **Theorem 1.4**: Let the four outer spins be equal and let `ψ` be a simple eigenvector of `T` on the invariant space. Then `ψ` is an eigenvector
of the digamma sum with a real value `e`, and there are a unitary `V` that keeps the invariant space and a number `c` of modulus one with `V ψ = c ψ`
and `e ⟨f, ψ⟩ = ⟨K f, ψ⟩ + c ⟨K V f, ψ⟩` for all `f`, where `K = ψ(1 + l₂₃) + ψ(1 + l₃₄)`. -/
theorem theorem_1_4_half_sum (h2 : a 2 = a 1) (h3 : a 3 = a 1) (h4 : a 4 = a 1) {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) (h0 : ψ ≠ 0) {t : ℂ}
    (ht : toEuclideanLin (opT a) ψ = t • ψ) (hs : ∀ φ ∈ invariantSpace a, toEuclideanLin (opT a) φ = t • φ → ∃ c : ℂ, φ = c • ψ) :
    ∃ (e : ℝ) (V : Op a) (c : ℂ), toEuclideanLin (digammaSum a) ψ = (e : ℂ) • ψ ∧ Vᴴ * V = 1 ∧ ‖c‖ = 1 ∧ toEuclideanLin V ψ = c • ψ ∧
      (∀ φ ∈ invariantSpace a, toEuclideanLin V φ ∈ invariantSpace a) ∧
      ∀ f, (e : ℂ) * inner ℂ f ψ = inner ℂ (toEuclideanLin (halfSum a) f) ψ + c * inner ℂ (toEuclideanLin (halfSum a) (toEuclideanLin V f)) ψ :=
  ConservedQuantity.half_sum h2 h3 h4 hψ h0 ht hs

end

section

open ConservedQuantity
open Matrix VolumeGap Set Filter Topology PairingMeasurements ThreePairings

/-- **Corollary 6.1** (First correction to the mean): for four equal outer spins the limits `U(l)²` of `pairShare` exist, and
`L (⟨D⟩ - ψ((1 + r) / 2))` tends to `∑ U(l)² (log (1 + l) - ψ(1 + l))`. -/
theorem corollary_6_1_mean_correction {S : ℕ} (hS : 0 < S) (hS2 : Even S) {i : ℕ} {r : ℕ × ℕ} (hr : IsRecordOf S 0 0 0 0 i r) :
    ∃ U : ℕ → ℝ, (∀ l, ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ → |pairShare S b l ψ - U l| < ε) ∧
      Summable (fun l : ℕ => U l * (Real.log (1 + l) - psi (1 + l))) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ b in atTop, ∀ ψ, IsState S 0 b i ψ →
        |bigL 0 b * ((inner ℂ ψ (act (opD (spins S 0 b) (bigL 0 b) 0) ψ)).re - psi ((1 + (r.1 / 2 : ℝ)) / 2)) -
          ∑' l : ℕ, U l * (Real.log (1 + l) - psi (1 + l))| < ε :=
  ConservedQuantity.mean_correction hS hS2 hr

/-- **Corollary 6.1**: for `J = 1` the limits are `U(0)² = 1` and `U(l)² = (2l + 1) / (l (l + 1))`. -/
theorem corollary_6_1_share_one (i l : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in atTop, ∀ ψ, IsState 2 0 b i ψ → |pairShare 2 b l ψ - if l = 0 then 1 else (2 * (l : ℝ) + 1) / (l * (l + 1))| < ε :=
  ConservedQuantity.share_one i l hε

/-- **Corollary 6.1**: the constant for `J = 1`, `1.44529…`. The index is `l = k + 1`. -/
theorem corollary_6_1_mean_constant :
    Real.eulerMascheroniConstant + ∑' k : ℕ, (2 * k + 3 : ℝ) / ((k + 1) * (k + 2)) * (Real.log (k + 2) - psi (k + 2)) ∈
    Ioo 1.44529 1.4453 :=
  ConservedQuantity.mean_constant

end

end Papers.Conserved
