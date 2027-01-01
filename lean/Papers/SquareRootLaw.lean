/-
"The Square-Root Law" (`uniform_gap/square_root_law/square_root_law.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import FixedDifferences.Inverse
import FixedDifferences.Main
import HalfStrip.FamilyUpper
import HalfStrip.Main
import HalfStrip.Minimum
import SquareRootGrowth.DiamWindow
import SquareRootGrowth.Main

namespace Papers.SquareRootLaw

section

open SquareRootGrowth
open Matrix Finset VolumeGap MeasureTheory

/-- **Theorem 1.1** (Growth for spins of bounded diameter): for the outer spins in any order: `o` lists them in increasing order, and `σ` is any order
of the legs. The three parts are the lower bound, the upper bound of the `n`th positive level, and the count. -/
theorem theorem_1_1_diameter_any_order (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) :
    (∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ, ∀ (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), b₀ ≤ o 1 →
      InWindow D c₀ c₁ S (o 0) (o 1) (o 2) (o 3) →
        gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)) ≠ 0 ∧
          GapAtLeast (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)))
            (κ * ((S : ℝ) / 2) * √((o 1 : ℝ) / 2))) ∧
    (∀ n : ℕ, ∃ C : ℝ, ∃ b₀ : ℕ, ∀ (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), b₀ ≤ o 1 →
      InWindow D c₀ c₁ S (o 0) (o 1) (o 2) (o 3) →
        n ≤ levelCount (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3))) (C * ((S : ℝ) / 2) * √((o 1 : ℝ) / 2))) ∧
    ∀ M : ℝ, ∃ n b₀ : ℕ, ∀ (S : ℕ) (o : Fin 4 → ℕ) (σ : Equiv.Perm (Fin 4)), b₀ ≤ o 1 →
      InWindow D c₀ c₁ S (o 0) (o 1) (o 2) (o 3) →
        levelCount (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3))) (M * ((o 1 : ℝ) / 2)) ≤ n :=
  SquareRootGrowth.diameter_any_order D h0 h1

end

section

open SquareRootGrowth SquareRootGrowth.Diam
open Finset UniformGap VolumeGap Matrix

/-- **Theorem 1.1**: `8T` has positive levels in the window. -/
theorem theorem_1_1_diameter_ne_zero (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) :
    ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d → gridMatrix 2 2 S a b c d ≠ 0 :=
  SquareRootGrowth.diameter_ne_zero D h0 h1

end

section

open SquareRootGrowth
open Matrix Finset VolumeGap MeasureTheory

/-- **Theorem 1.1**: the upper bound: for every `n` there are at least `n` levels below a multiple of `J √B`. -/
theorem theorem_1_1_diameter_levels (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) (n : ℕ) :
    ∃ C : ℝ, ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      n ≤ levelCount (gridMatrix 2 2 S a b c d) (C * ((S : ℝ) / 2) * √((b : ℝ) / 2)) :=
  SquareRootGrowth.diameter_levels D h0 h1 n

/-- **Theorem 1.1**: the lower bound for the first positive level, and that there is one. -/
theorem theorem_1_1_diameter_gap (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (h1 : c₀ < c₁) :
    ∃ κ : ℝ, 0 < κ ∧ ∃ b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      gridMatrix 2 2 S a b c d ≠ 0 ∧
        GapAtLeast (gridMatrix 2 2 S a b c d) (κ * ((S : ℝ) / 2) * √((b : ℝ) / 2)) :=
  SquareRootGrowth.diameter_gap D h0 h1

/-- **Theorem 1.1**: the number of levels below `M B` is bounded. -/
theorem theorem_1_1_diameter_count (D : ℕ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (_h1 : c₀ < c₁) (M : ℝ) :
    ∃ n b₀ : ℕ,
    ∀ S a b c d : ℕ, b₀ ≤ b → InWindow D c₀ c₁ S a b c d →
      levelCount (gridMatrix 2 2 S a b c d) (M * ((b : ℝ) / 2)) ≤ n :=
  SquareRootGrowth.diameter_count D h0 _h1 M

end

section

open FixedDifferences
open HalfStrip VolumeGap Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 1.2** (The limits of all low levels): the operator: `ℒ` is closable, its graph domain embeds compactly, and its positive singular values
form a list. -/
theorem theorem_1_2_strip_operator (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) :
    (∀ g, ((0 : H), g) ∈ stripGraph m (dn / 2) lam c (Even dn) → g = 0) ∧
      CompactDomain (stripGraph m (dn / 2) lam c (Even dn)) ∧
      IsSingularList (stripGraph m (dn / 2) lam c (Even dn)) (sigma m (dn / 2) lam (Even dn) c) :=
  FixedDifferences.strip_operator hpar hc

/-- **Theorem 1.2**: the limits for `c_a → c`. -/
theorem theorem_1_2_levels_limit (m dn : ℕ) (lam : ℤ) {c : ℝ} (hc : 0 < c) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      |ratio S o₂ o₃ - c| ≤ δ →
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) - sigma m (dn / 2) lam (Even dn) c i| ≤ ε ∧
          |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
            2 * √2 / c * sigma m (dn / 2) lam (Even dn) c i| ≤ ε :=
  FixedDifferences.levels_limit m dn lam hc i hε

/-- **Theorem 1.2**: the limits, uniformly for `c_a` in a compact positive interval: `q_i / (2a) - σ_i(c_a)` and `q_i / (J √B) - (2√2 / c_a) σ_i(c_a)`
tend to zero. -/
theorem theorem_1_2_levels_uniform (m dn : ℕ) (lam : ℤ) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
      ratio S o₂ o₃ ∈ Icc c₀ c₁ →
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / (2 * pairSum o₂ o₃) -
            sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε ∧
          |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) i / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
            2 * √2 / ratio S o₂ o₃ * sigma m (dn / 2) lam (Even dn) (ratio S o₂ o₃) i| ≤ ε :=
  FixedDifferences.levels_uniform m dn lam h0 i hε

/-- **Theorem 1.2**: the limits are continuous in `c`. -/
theorem theorem_1_2_sigma_continuous (hpar : (lam - dn) % 2 = 0) (i : ℕ) :
    ContinuousOn (fun c => sigma m (dn / 2) lam (Even dn) c i) (Ioi 0) :=
  FixedDifferences.sigma_continuous hpar i

/-- **Theorem 1.2**: all permitted pairings give the same positive list: `o` and `o ∘ π` are the same four spins in two orders with the patterns
`(m, n, λ)` and `(m', n', λ')`. -/
theorem theorem_1_2_pairing_independent {m' dn' : ℕ} {lam' : ℤ} (hpar : (lam - dn) % 2 = 0) (o : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (h : HasPattern m dn lam (o 0) (o 1) (o 2) (o 3)) (h' : HasPattern m' dn' lam' (o (π 0)) (o (π 1)) (o (π 2)) (o (π 3)))
    {c : ℝ} (hc : 0 < c) (i : ℕ) :
    sigma m (dn / 2) lam (Even dn) c i = sigma m' (dn' / 2) lam' (Even dn') c i :=
  FixedDifferences.pairing_independent hpar o π h h' hc i

end

section

open HalfStrip
open MeasureTheory Set VolumeGap Filter Topology

/-- **Corollary 1.3**: the operator: closable, bounded below in norm, with a compact graph domain, and the numbers `σ_k` are its positive singular
values. The two spaces of test functions have the same closure. -/
theorem corollary_1_3_family_operator {lam : ℤ} (hl : Odd lam) {c : ℝ} (hc : 0 < c) :
    (∀ g, ((0 : H), g) ∈ familyGraph lam c → g = 0) ∧ (∃ κ > 0, ∀ p ∈ familyGraph lam c, κ * ‖p.1‖ ≤ ‖p.2‖) ∧
      CompactDomain (familyGraph lam c) ∧ IsSingularList (familyGraph lam c) (familySigma lam c) ∧
      familyGraph lam c = stripGraph 0 (1 / 2) lam c False :=
  HalfStrip.family_operator hl hc

/-- **Corollary 1.3**: the limits of Theorem 1.2 for `c_a → c`. -/
theorem corollary_1_3_family_levels_limit {lam : ℤ} (hl : Odd lam) {c : ℝ} (hc : 0 < c) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / (2 * pairSum o₂ o₃) - familySigma lam c k| ≤ ε ∧
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
          2 * √2 / c * familySigma lam c k| ≤ ε :=
  HalfStrip.family_levels_limit hl hc k hε

/-- **Corollary 1.3**: the limits of Theorem 1.2, uniformly for `c_a` in a compact positive interval. -/
theorem corollary_1_3_family_levels_uniform {lam : ℤ} (hl : Odd lam) {c₀ c₁ : ℝ} (h0 : 0 < c₀) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → ratio S o₂ o₃ ∈ Icc c₀ c₁ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / (2 * pairSum o₂ o₃) - familySigma lam (ratio S o₂ o₃) k| ≤ ε ∧
        |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) k / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) -
          2 * √2 / ratio S o₂ o₃ * familySigma lam (ratio S o₂ o₃) k| ≤ ε :=
  HalfStrip.family_levels_uniform hl h0 k hε

/-- **Corollary 1.3**: `σ_k(c, λ)` is continuous in `c`. -/
theorem corollary_1_3_familySigma_continuous {lam : ℤ} (hl : Odd lam) (k : ℕ) :
    ContinuousOn (fun c => familySigma lam c k) (Ioi 0) :=
  HalfStrip.familySigma_continuous hl k

/-- **Corollary 1.3**: `2 σ₁(√2, 1) < 3.09`. With `corollary_1_3_family_levels_limit` it is the limit of `q₁ / (J √j)` for `J ~ 2√j`. -/
theorem corollary_1_3_family_number :
    2 * familySigma 1 (√2) 0 < 309 / 100 :=
  HalfStrip.family_number

end

section

open FixedDifferences
open HalfStrip VolumeGap Set Filter Topology

variable {m dn : ℕ} {lam : ℤ}

/-- **Theorem 22.1** (Norm convergence with the kernel): `P_a (1 + A_a* A_a)⁻¹ P_a* → (1 + ℒ* ℒ)⁻¹` in operator norm as `a → ∞`, `c_a → c`, and the
dimension of the kernel is eventually that of the limit. -/
theorem theorem_22_1 (m dn : ℕ) (lam : ℤ) (hpar : (lam - dn) % 2 = 0) {c : ℝ} (hc : 0 < c) :
    ∃ R : H →L[ℝ] H, IsResolvent (stripGraph m (dn / 2) lam c (Even dn)) R ∧ IsCompactOperator R ∧
      ∀ ε > 0, ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        |ratio S o₂ o₃ - c| ≤ δ →
          ∃ Ra : H →L[ℝ] H, IsResolvent (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R‖ ≤ ε ∧
            Module.finrank ℝ (graphKer (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅))) =
              Module.finrank ℝ (graphKer (stripGraph m (dn / 2) lam c (Even dn))) :=
  FixedDifferences.norm_convergence m dn lam hpar hc

end

section

open FixedDifferences
open HalfStrip VolumeGap Set Filter Topology MeasureTheory

variable {m dn : ℕ} {lam : ℤ} {c : ℝ}

/-- **Corollary 22.2**: `𝒦(c) = (ℒ* ℒ)⁻¹` exists and is compact, positive, injective and norm continuous in `c`. In operator norm
`𝒦_a = P_a (A_a* A_a)⁻¹ P_a*` tends to `𝒦(c)` if `a → ∞` and `c_a → c`, and `𝒦_a - 𝒦(c_a)` tends to zero uniformly for `c_a` in a compact subinterval
of `(0, ∞)`. -/
theorem corollary_22_2 (h : NoKernel m dn lam) (hpar : (lam - dn) % 2 = 0) :
    ∃ R : ℝ → H →L[ℝ] H, (∀ c, 0 < c → IsGramInverse (stripGraph m (dn / 2) lam c (Even dn)) (R c) ∧ IsCompactOperator (R c) ∧
        (∀ h, 0 ≤ inner ℝ (R c h) h) ∧ Function.Injective (R c)) ∧ ContinuousOn R (Ioi 0) ∧
      (∀ c, 0 < c → ∀ ε > 0, ∃ δ > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        |ratio S o₂ o₃ - c| ≤ δ →
          ∃ Ra : H →L[ℝ] H, IsGramInverse (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R c‖ ≤ ε) ∧
      ∀ c₀ c₁ : ℝ, 0 < c₀ → ∀ ε > 0, ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsFamily m dn lam S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ →
        ratio S o₂ o₃ ∈ Icc c₀ c₁ →
          ∃ Ra : H →L[ℝ] H, IsGramInverse (Submodule.span ℝ (finiteGraph S o₂ o₃ o₄ o₅)) Ra ∧ ‖Ra - R (ratio S o₂ o₃)‖ ≤ ε :=
  FixedDifferences.inverse_convergence h hpar

end

section

open HalfStrip
open Set VolumeGap Filter Topology

/-- **Corollary 22.3**: the minima of `q₁ / (J√B)` over `λ ∈ Λ` and `u ≤ K/√a ≤ v` are attained for large `j` and converge to the minimum of
`(2√2 / c) σ₁(c, λ)`, and every accumulation point of minimising parameters is a minimiser of the limit. -/
theorem corollary_22_3 {Λ : Finset ℤ} (hΛ : Λ.Nonempty) (hodd : ∀ lam ∈ Λ, Odd lam) {u v : ℝ} (hu : 0 < u) (huv : u < v) :
    ∃ μ : ℝ, IsLeast {y | ∃ lam ∈ Λ, ∃ c ∈ Icc u v, y = limitValue lam c} μ ∧
      (∀ᶠ o in atTop, IsLeast (valueSet Λ u v o) (sInf (valueSet Λ u v o))) ∧
      Tendsto (fun o => sInf (valueSet Λ u v o)) atTop (𝓝 μ) ∧
      ∀ (o : ℕ → ℕ) (lam : ℕ → ℤ) (S o₄ : ℕ → ℕ), Tendsto o atTop atTop → (∀ k, IsParameter Λ u v (o k) (lam k) (S k) (o₄ k)) →
        (∀ k, finiteValue (S k) (o k) (o k) (o₄ k) (o₄ k + 1) = sInf (valueSet Λ u v (o k))) →
          ∀ (lam' : ℤ) (c' : ℝ), MapClusterPt (lam', c') atTop (fun k => (lam k, ratio (S k) (o k) (o k))) →
            lam' ∈ Λ ∧ c' ∈ Icc u v ∧ limitValue lam' c' = μ :=
  HalfStrip.family_minimum hΛ hodd hu huv

end

section

open HalfStrip
open MeasureTheory Set VolumeGap Filter Topology SquareRootGrowth

/-- **Corollary 23.1**: for the spins `(j - 1/2, j, j, j)` and `c_a → c` the limit of `q₁ / (J √j)` exists, and it is at most `(2√2 / c) ‖ℒ F‖ / ‖F‖`
for every trial function `F`. -/
theorem corollary_23_1 {c : ℝ} (hc : 0 < c) :
    ∃ l : ℝ,
    (∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ a₀ : ℝ, ∀ S o₂ o₃ o₄ o₅ : ℕ, IsHalfStep 1 S o₂ o₃ o₄ o₅ → a₀ ≤ pairSum o₂ o₃ → |ratio S o₂ o₃ - c| ≤ δ →
      |level (gridMatrix 2 2 S o₂ o₃ o₄ o₅) 0 / ((S : ℝ) / 2 * √((secondSmallest o₂ o₃ o₄ o₅ : ℝ) / 2)) - l| ≤ ε) ∧
    ∀ F, IsTrial F → l ≤ 2 * √2 / c * (stripNorm (stripOp c F) / stripNorm F) :=
  HalfStrip.family_test hc

end

end Papers.SquareRootLaw
