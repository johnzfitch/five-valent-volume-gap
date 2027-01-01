/-
"The Volume Gap at Five-Valent Vertices" (`uniform_gap/../lqg_volume_gap.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import ThreeSpin.PencilForm
import VolumeGap.AppE
import VolumeGap.AppF
import VolumeGap.Closing
import VolumeGap.EqualWeights
import VolumeGap.EqualWeightsFive
import VolumeGap.EqualWeightsHalf
import VolumeGap.HeronStark
import VolumeGap.HeronStarkSharp
import VolumeGap.LadderSplit
import VolumeGap.LargestSpin
import VolumeGap.NormalForm
import VolumeGap.Pencil
import VolumeGap.PencilBeta
import VolumeGap.RovelliSmolin
import VolumeGap.SecondFamily
import VolumeGap.SharpSlopeFamily
import VolumeGap.SmallRange
import VolumeGap.SpinOne
import VolumeGap.StarkWindows
import VolumeGap.ValenceSix
import VolumeGap.VertexLaws

namespace Papers.LqgVolumeGap

section

open VolumeGap
open Matrix Finset

/-- **Theorem 1.1** (Normal form): Let the five tangents `v` be in general position. There are a relabelling `π` of the edges and weights `(α, β)`,
one of `(0, 0)`, `(2, 0)`, `(2, 2)`, `(4, 2)`, both independent of the spins, such that for all spins the operator `Q` of the vertex on its invariant
space is unitarily equivalent to `A_{α,β}` on the invariant space of the relabelled spins. The weights are `(4, 2)` exactly when a reduced sign is
`±4`. -/
theorem theorem_1_1 (v : Fin 5 → Fin 3 → ℝ) (hv : GeneralPosition v) :
    ∃ (π : Equiv.Perm (Fin 5)) (α β : ℤ),
      (α, β) ∈ ({(0, 0), (2, 0), (2, 2), (4, 2)} : Finset (ℤ × ℤ)) ∧
      ((α, β) = (4, 2) ↔ ∃ k, |reducedSign (signOfVectors v) k| = 4) ∧
      ∀ a : Fin 5 → ℕ, ∃ W : EuclideanSpace ℂ (SpinIndex a) ≃ₗᵢ[ℂ]
          EuclideanSpace ℂ (SpinIndex (a ∘ π)),
        (invariantSpace a).map W.toLinearEquiv.toLinearMap = invariantSpace (a ∘ π) ∧
        ∀ ψ ∈ invariantSpace a, W (toEuclideanLin (volumeQ a (tangentSign v)) ψ) =
          toEuclideanLin (normalForm α β (a ∘ π)) (W ψ) :=
  VolumeGap.normal_form v hv

end

section

open VolumeGap
open Matrix Finset Module.End Filter Topology

/-- **Theorem 1.2** (The gap closes for unequal weights): the gap closes for `0 < |t| < 1`: `q_min → 0`, and `q_min > 0` along the family. -/
theorem theorem_1_2_closing_tendsto (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) (ht : |β / α| < 1) :
    Tendsto (fun N => qmin (closingMatrix α β N)) atTop (𝓝 0) ∧
      ∀ N, 2 ≤ N → 0 < qmin (closingMatrix α β N) :=
  VolumeGap.closing_tendsto α β hα hβ ht

/-- **Theorem 1.2**: the first family: `A` is invertible and `q_min ≤ |α| N √(2N + 1) |t|^N`, `t = β / α`. The paper has `0 < |t| < 1`; this is not
needed. -/
theorem theorem_1_2_closing_i (α β : ℝ) (hα : α ≠ 0) (hβ : β ≠ 0) {N : ℕ} (hN : 2 ≤ N) :
    Function.Injective (closingMatrix α β N).mulVec ∧
      qmin (closingMatrix α β N) ≤ |α| * N * √(2 * N + 1) * |β / α| ^ N :=
  VolumeGap.closing_i α β hα hβ hN

/-- **Theorem 1.2**: the bounds: for `(α, β) = (4, 2)`, `(3/8) P_N ≤ q_min ≤ P_N`. -/
theorem theorem_1_2_closing_ii {N : ℕ} (hN : 2 ≤ N) :
    3 / 8 * closingP N ≤ qmin (closingMatrix 4 2 N) ∧ qmin (closingMatrix 4 2 N) ≤ closingP N :=
  VolumeGap.closing_ii hN

/-- **Theorem 1.2**: the limit: `q_min / P_N → ((16/3) ln (4/3))^{-1/2}`. -/
theorem theorem_1_2_closing_ii_limit :
    Tendsto (fun N => qmin (closingMatrix 4 2 N) / closingP N) atTop
      (𝓝 (1 / √(16 / 3 * Real.log (4 / 3)))) :=
  VolumeGap.closing_ii_limit

/-- **Theorem 1.2**: for the operator, at the Ashtekar-Lewandowski weights `t = 1/2`: at the spins `(1/2; j - 1/2, j; j, j)`, `N = 2j ≥ 2`, the
smallest nonzero eigenvalue modulus `q` satisfies `(3/8) P_N ≤ q ≤ P_N`, `P_N = 4N √(2N + 1) 2^{-N}`. -/
theorem theorem_1_2_closing_operator {N : ℕ} (hN : 2 ≤ N) :
    (∃ μ : ℂ, IsInvEigenvalue ![1, N - 1, N, N, N] (normalForm 4 2 ![1, N - 1, N, N, N]) μ ∧ μ ≠ 0 ∧
      ‖μ‖ ≤ closingP N) ∧
    ∀ μ : ℂ, IsInvEigenvalue ![1, N - 1, N, N, N] (normalForm 4 2 ![1, N - 1, N, N, N]) μ → μ ≠ 0 →
      3 / 8 * closingP N ≤ ‖μ‖ :=
  VolumeGap.closing_operator hN

/-- **Theorem 1.2**: for the vertex: if the tangents are in general position and a reduced sign is `±4`, then the operator of the vertex has nonzero
eigenvalues that are arbitrarily close to zero, for positive spins. -/
theorem theorem_1_2_vertex_gap_closes {v : Fin 5 → Fin 3 → ℝ} (hv : GeneralPosition v)
    (h4 : ∃ k, |reducedSign (signOfVectors v) k| = 4) {ε : ℝ} (hε : 0 < ε) :
    ∃ a : Fin 5 → ℕ, (∀ i, 1 ≤ a i) ∧ ∃ μ : ℂ, IsInvEigenvalue a (volumeQ a (tangentSign v)) μ ∧
      μ ≠ 0 ∧ ‖μ‖ < ε :=
  VolumeGap.vertex_gap_closes hv h4 hε

/-- **Theorem 1.3** (The gap survives when the products do not compete): for the operator `A_{2,0}` of five positive spins: `q ≥ 2√3`. -/
theorem theorem_1_3_one_product_operator {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) {μ : ℂ}
    (hμ : IsInvEigenvalue a (normalForm 2 0 a) μ) (h0 : μ ≠ 0) :
    2 * √3 ≤ ‖μ‖ :=
  VolumeGap.one_product_operator ha hμ h0

/-- **Theorem 1.3**: the equality case: the three edges of the triple product carry spin `1/2` and the other two spins differ by `1/2`. -/
theorem theorem_1_3_one_product_operator_eq_iff {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (∃ μ : ℂ, IsInvEigenvalue a (normalForm 2 0 a) μ ∧ ‖μ‖ = 2 * √3) ↔
      a 0 = 1 ∧ a 1 = 1 ∧ a 2 = 1 ∧ (a 3 = a 4 + 1 ∨ a 4 = a 3 + 1) :=
  VolumeGap.one_product_operator_eq_iff ha

end

section

open VolumeGap

/-- **Theorem 1.4** (The gap survives when they compete equally, on these classes): cases (a) to (g), for positive spins `S = 2j₁` and `a`. The
constant of (a) is the sharp one of "The Sharp Five-Valent Gap at Common Spin One Half". In (e) the pairing is a permutation `σ` of the legs, and
`heronMu` is the constant `μ` of Lemma 6.4 for its region; the lower bound of `2√μ` is stated as a bound of the gap, because `μ` is a minimum over an
empty set if the region has one colour. The last sentence of (e) is `theorem_1_4_closedCase_iff`. -/
theorem theorem_1_4_equal_weight_gap {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S)
    (ha : ∀ i, 1 ≤ a i) :
    let q := GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
    (S = 1 → q 4.5579607) ∧ (S = 2 → q 4.558) ∧ (S = 3 → q 3.7) ∧ (S = 4 → q 4.5579607) ∧
    (∀ (σ : Equiv.Perm (Fin 4)) (κ : Bool),
      ColourClosed S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3)) κ →
      ((min (a (σ 0)) (a (σ 1)) + min (a (σ 2)) (a (σ 3))) % 2 = 1 ∨ min (a (σ 0)) (a (σ 1)) = 1 ∨
        min (a (σ 2)) (a (σ 3)) = 1) →
      q (4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi)) ∧
        ∀ φ ω : ℤ → ℝ, HeronFactors S φ ω → q (2 * √(heronMu φ ω S (a (σ 0)) (a (σ 1)) (a (σ 2)) (a (σ 3))))) ∧
    ((∃ i, a i = 1) → 2 ≤ S → q (4 * √2)) ∧
    (∀ i, (∀ k, k ≠ i → a k ≤ 6) → q 4.5579607 ∧ q (8 * slopeNu * ((S : ℝ) / 2) - 1370)) :=
  VolumeGap.equal_weight_gap hS ha

end

section

open VolumeGap
open Matrix Finset Module.End

variable {S a₂ a₃ a₄ a₅ : ℕ} {φ ω : ℤ → ℝ}

/-- **Theorem 1.4**: the bound: if the hypothesis holds for some pairing `π` of the legs `2` to `5`, then the nonzero eigenvalues of `8T` (legs in the
given order) have modulus at least `2 √μ`, `μ` the constant of the region of that pairing. -/
theorem theorem_1_4_tone_closed (h : HeronFactors S φ ω) (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (hc : ClosedCase S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
        (2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) ∧
      (BothColours S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)) →
        4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi) ≤
          2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)))) :=
  VolumeGap.tone_closed h a π hc

/-- **Theorem 1.4**: the last sentence: for integral `j₁` some pairing satisfies the hypothesis, except exactly when the legs `2` to `5` are all
integers or all half-integers at least `3/2`. The sum of the spins is integral; otherwise the invariant space is zero. -/
theorem theorem_1_4_closedCase_iff (hE : Even S) {a : Fin 4 → ℕ} (hs : Even (a 0 + a 1 + a 2 + a 3)) :
    (∃ π : Equiv.Perm (Fin 4), ClosedCase S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) ↔
      ¬((∀ i, Even (a i)) ∨ ∀ i, Odd (a i) ∧ 3 ≤ a i) :=
  VolumeGap.closedCase_iff hE hs

end

section

open VolumeGap
open Matrix Finset Module.End Filter Topology

/-- **Theorem 3.1** (Sharp four-valent law): for `J₁·(J₂ × J₃)` on the invariant space of four positive spins: `λ² ≥ j_max (j_max + 1)/4` for every
nonzero eigenvalue. -/
theorem theorem_3_1_four_valent_operator {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) {μ : ℝ}
    (hμ : IsInvEigenvalue a (tripleProduct a 0 1 2) μ) (h0 : μ ≠ 0) (i : Fin 4) :
    1 / 4 * ((a i : ℝ) / 2 * ((a i : ℝ) / 2 + 1)) ≤ μ ^ 2 :=
  VolumeGap.four_valent_operator ha hμ h0 i

/-- **Theorem 3.1**: the equality case: the bound is attained exactly for the sorted spins `(1/2, 1/2, j, j)`. -/
theorem theorem_3_1_four_valent_operator_eq_iff {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    (∃ (μ : ℝ) (i : Fin 4), IsInvEigenvalue a (tripleProduct a 0 1 2) μ ∧ μ ≠ 0 ∧
      μ ^ 2 = 1 / 4 * ((a i : ℝ) / 2 * ((a i : ℝ) / 2 + 1))) ↔
    ∃ (σ : Equiv.Perm (Fin 4)) (j : ℕ), a ∘ σ = ![1, 1, j, j] :=
  VolumeGap.four_valent_operator_eq_iff ha

/-- **Theorem 5.3** (Gap closing): the same as Theorem 1.2. -/
alias theorem_5_3_closing_tendsto := theorem_1_2_closing_tendsto

/-- **Theorem 5.3**: the same as Theorem 1.2. -/
alias theorem_5_3_closing_i := theorem_1_2_closing_i

/-- **Theorem 5.3**: the same as Theorem 1.2. -/
alias theorem_5_3_closing_ii := theorem_1_2_closing_ii

/-- **Theorem 5.3**: the same as Theorem 1.2. -/
alias theorem_5_3_closing_ii_limit := theorem_1_2_closing_ii_limit

/-- **Theorem 5.3**: the same as Theorem 1.2. -/
alias theorem_5_3_closing_operator := theorem_1_2_closing_operator

/-- **Theorem 5.3**: the same as Theorem 1.2. -/
alias theorem_5_3_vertex_gap_closes := theorem_1_2_vertex_gap_closes

/-- **Theorem 5.4** (One triple product): the same as Theorem 1.3. -/
alias theorem_5_4_one_product_operator := theorem_1_3_one_product_operator

/-- **Theorem 5.4**: the same as Theorem 1.3. -/
alias theorem_5_4_one_product_operator_eq_iff := theorem_1_3_one_product_operator_eq_iff

/-- **Theorem 6.1** (The gap at equal weights): the same as Theorem 1.4. -/
alias theorem_6_1_equal_weight_gap := theorem_1_4_equal_weight_gap

/-- **Theorem 6.1**: the same as Theorem 1.4. -/
alias theorem_6_1_tone_closed := theorem_1_4_tone_closed

/-- **Theorem 6.1**: the same as Theorem 1.4. -/
alias theorem_6_1_closedCase_iff := theorem_1_4_closedCase_iff

end

section

open VolumeGap

/-- **Theorem 6.1**: case (h) for `j₁ = 5/2`: `q ≥ 4.5579607`. -/
theorem theorem_6_1_five_halves_small {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 70 ∧ b ≤ 70 ∧ c ≤ 70 ∧ d ≤ 70) :
    GapAtLeast (gridMatrix 2 2 5 a b c d) 4.5579607 :=
  VolumeGap.five_halves_small ha hb hc hd h

/-- **Theorem 6.1**: case (h): all spins at most `19`, or `j₁ = 5/2` and all spins at most `35`. (For a spin zero on an outer leg the bound can fail:
the gap at `(1; 1, 1, 0, 1)` is `2√3`.) -/
theorem theorem_6_1_equal_weight_gap_small {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S) (ha : ∀ i, 1 ≤ a i)
    (hr : (S ≤ 38 ∧ ∀ i, a i ≤ 38) ∨ (S = 5 ∧ ∀ i, a i ≤ 70)) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) 4.5579607 :=
  VolumeGap.equal_weight_gap_small hS ha hr

/-- **Theorem 6.1**: the finite computation for case (h). The arguments are the doubled spins, the outer ones in any order; a tuple of the wrong
parity or with an empty region has the empty matrix. -/
theorem theorem_6_1_small_range {S a b c d : ℕ} (hS : 6 ≤ S) (hS' : S ≤ 38) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 38 ∧ b ≤ 38 ∧ c ≤ 38 ∧ d ≤ 38) :
    GapAtLeast (gridMatrix 2 2 S a b c d) 4.5579607 :=
  VolumeGap.small_range hS hS' ha hb hc hd h

end

section

open VolumeGap
open Matrix Finset Module.End

variable {S a₂ a₃ a₄ a₅ : ℕ}

/-- **Theorem 6.2** (Heron–Stark congruence): `W = (1/4) S W₀ S` with `S = diag ϑ`; the matrix `W` of `T` is `gridMatrix (1/4) (1/4)`. -/
theorem theorem_6_2 {φ ω : ℤ → ℝ} (h : HeronFactors S φ ω)
    (p q : gridSite S a₂ a₃ a₄ a₅) :
    gridMatrix (1 / 4) (1 / 4) S a₂ a₃ a₄ a₅ p q =
      1 / 4 * (√(heronSq φ ω p) * starkGrid S a₂ a₃ a₄ a₅ p q * √(heronSq φ ω q)) :=
  VolumeGap.heron_stark h p q

end

section

open VolumeGap
open Matrix Finset Module.End

variable {S a₂ a₃ a₄ a₅ : ℕ} {φ ω : ℤ → ℝ}

/-- **Theorem 6.5** (Closed regions): with the paper's constant. If a colour class is closed, and the pair dimensions `N₁ = min(a₂, a₃) + 1`,
`N₂ = min(a₄, a₅) + 1` have an odd sum or one of the pairs contains a spin `1/2`, then the nonzero eigenvalues of `W₀` have modulus at least `1`,
those of `8T` have modulus at least `2 √μ`, and `2 √μ ≥ 4 √(2 s (s + 1) / π)` (if the region has sites of both colours; otherwise `8T = 0`). -/
theorem theorem_6_5 (h : HeronFactors S φ ω) {κ : Bool} (hκ : ColourClosed S a₂ a₃ a₄ a₅ κ)
    (hN : (min a₂ a₃ + min a₄ a₅) % 2 = 1 ∨ min a₂ a₃ = 1 ∨ min a₄ a₅ = 1) :
    GapAtLeast (starkGrid S a₂ a₃ a₄ a₅) 1 ∧
      GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (2 * √(heronMu φ ω S a₂ a₃ a₄ a₅)) ∧
      (BothColours S a₂ a₃ a₄ a₅ →
        4 * √(2 * ((S : ℝ) / 2) * ((S : ℝ) / 2 + 1) / Real.pi) ≤ 2 * √(heronMu φ ω S a₂ a₃ a₄ a₅)) :=
  VolumeGap.closed_region_mu h hκ hN

end

section

open VolumeGap
open Matrix Finset Module.End

/-- **Theorem 6.7** (Shifted Stark windows): For a vector `x` supported on the window `[a, b]`, `0 ≤ a ≤ b ≤ N - 2`, the rows `[a + 1, b + 1]` of
`(H - 1) x` have norm at least `c_* ‖x‖`, `c_*² = (15 - √97)/6`. -/
theorem theorem_6_7_stark_window {N : ℕ} {m : ℝ} (hm : 0 ≤ m) {a b : ℕ} (hab : a ≤ b) (hb : b + 2 ≤ N)
    {x : Fin N → ℝ} (hx : ∀ i : Fin N, ((i : ℕ) < a ∨ b < i) → x i = 0) :
    (15 - √97) / 6 * (x ⬝ᵥ x) ≤
      ∑ i : Fin N, if a + 1 ≤ (i : ℕ) ∧ (i : ℕ) ≤ b + 1 then ((stark N m *ᵥ x) i - x i) ^ 2 else 0 :=
  VolumeGap.stark_window hm hab hb hx

/-- **Theorem 6.7**: the equality at `N = 3`, `m = 0`, for the window `[0, 1]`. -/
theorem theorem_6_7_stark_window_sharp :
    ∃ x : Fin 3 → ℝ, x ≠ 0 ∧ x 2 = 0 ∧
    ∑ i : Fin 3, (if 1 ≤ (i : ℕ) then ((stark 3 0 *ᵥ x) i - x i) ^ 2 else 0) =
      (15 - √97) / 6 * (x ⬝ᵥ x) :=
  VolumeGap.stark_window_sharp

/-- **Corollary 6.8** (Ladders): for `j₁ ≥ 1`: if one of the outer spins is `1/2`, then `q ≥ 4√2` if `j₁` is an integer and `q ≥ 6.215` if `j₁ ≥ 3/2`
is a half-integer. (`j₁ = 1/2` is Theorem 6.10.) -/
theorem corollary_6_8_ladder_gap {S : ℕ} (hS : 2 ≤ S) {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (if Even S then 4 * √2 else 6.215) :=
  VolumeGap.ladder_gap hS ha h1

end

section

open VolumeGap
open Matrix Finset Module.End

variable {S a₂ a₃ a₄ a₅ : ℕ} {φ ω : ℤ → ℝ}

/-- **Corollary 6.8**: the middle bound `q ≥ 2 √μ c_*` with `c_* = √((15 - √97) / 6)`, for every `j₁ ≥ 1/2` and every pairing `π` whose first pair
contains a spin `1/2`; for half-integral `j₁ ≥ 3/2` also `2 √μ c_* ≥ 6.215` (if the region has sites of both colours; otherwise `8T = 0`). -/
theorem corollary_6_8_ladder_gap_mu (hS : 1 ≤ S) (h : HeronFactors S φ ω) (a : Fin 4 → ℕ) (π : Equiv.Perm (Fin 4))
    (h1 : min (a (π 0)) (a (π 1)) = 1) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3))
        (2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) * √((15 - √97) / 6)) ∧
      (Odd S → 3 ≤ S → BothColours S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3)) →
        6.215 ≤ 2 * √(heronMu φ ω S (a (π 0)) (a (π 1)) (a (π 2)) (a (π 3))) * √((15 - √97) / 6)) :=
  VolumeGap.ladder_gap_mu hS h a π h1

end

section

open VolumeGap

/-- **Theorem 6.10** (The spin-1/2 slice): The gap of the slice `j₁ = 1/2`, for positive outer spins in any order. -/
theorem theorem_6_10 {a : Fin 4 → ℕ} (ha : ∀ i, 1 ≤ a i) :
    GapAtLeast (gridMatrix 2 2 1 (a 0) (a 1) (a 2) (a 3)) 4.5579607 :=
  VolumeGap.spin_half_gap ha

end

section

open VolumeGap
open Matrix Finset Module.End

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- **Theorem 6.12** (The slice `j₁ = 1`): For `j₁ = 1` and all other spins every nonzero eigenvalue of `8T` satisfies `q ≥ 4.558`. -/
theorem theorem_6_12_spin_one_gap (a₂ a₃ a₄ a₅ : ℕ) :
    GapAtLeast (gridMatrix 2 2 2 a₂ a₃ a₄ a₅) 4.558 :=
  VolumeGap.spin_one_gap a₂ a₃ a₄ a₅

/-- **Theorem 6.12**: The slice `j₁ = 1` with a better constant: every nonzero eigenvalue of `8T` has modulus at least `4 √2 = 5.656…`. -/
theorem theorem_6_12_spin_one_gap_sqrt_two (a₂ a₃ a₄ a₅ : ℕ) :
    GapAtLeast (gridMatrix 2 2 2 a₂ a₃ a₄ a₅) (4 * √2) :=
  VolumeGap.spin_one_gap_sqrt_two a₂ a₃ a₄ a₅

end

section

open VolumeGap

/-- **Theorem 6.14** (The slice `j₁ = 3/2`): `q ≥ 3.7`. -/
theorem theorem_6_14_three_halves_gap {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    GapAtLeast (gridMatrix 2 2 3 a b c d) 3.7 :=
  VolumeGap.three_halves_gap ha hb hc hd

/-- **Theorem 6.14**: the second claim: `q ≥ 7.18` if the outer spins are at most `20`. -/
theorem theorem_6_14_three_halves_gap_twenty {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (h : a ≤ 40 ∧ b ≤ 40 ∧ c ≤ 40 ∧ d ≤ 40) :
    GapAtLeast (gridMatrix 2 2 3 a b c d) 7.18 :=
  VolumeGap.three_halves_gap_twenty ha hb hc hd h

/-- **Theorem 6.15** (The slice `j₁ = 2`): `q ≥ 4.5579607`. -/
theorem theorem_6_15 {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    GapAtLeast (gridMatrix 2 2 4 a b c d) 4.5579607 :=
  VolumeGap.spin_two_gap ha hb hc hd

end

section

open VolumeGap
open Matrix Finset Module

variable {S a₅ : ℕ} {a : Fin 3 → ℕ}

/-- **Theorem 7.1** (Three-spin pencil): the matrices: on `V[M₀]` the form of `A` is Hermitian, that of `B` is positive semidefinite, and
`A = (s U_z + U₊ G₋ / 2) B`. -/
theorem theorem_7_1_pencil_forms :
    (∀ v ∈ pencilSpace S a₅ a, ∀ w ∈ pencilSpace S a₅ a,
      inner ℂ v (toEuclideanLin (pencilA S a₅ a) w) = inner ℂ (toEuclideanLin (pencilA S a₅ a) v) w) ∧
    (∀ v ∈ pencilSpace S a₅ a, 0 ≤ (inner ℂ v (toEuclideanLin (pencilB S a) v)).re) ∧
    ∀ v ∈ pencilSpace S a₅ a, toEuclideanLin (pencilA S a₅ a) v =
      toEuclideanLin ((((S : ℂ) / 2) • uTot a 2 + (1 / 2 : ℂ) •
        (rais a (uTot a) * lowr a (gTot a))) * pencilB S a) v :=
  VolumeGap.pencil_forms

/-- **Theorem 7.1**: the scalar `β_g` of `B` on the total spin `g = γ/2`: `β_g = (s + j₅ + 1 - g)_{g - M₀} / (2s + 2)_{g - M₀}`. -/
theorem theorem_7_1_pencilB_scalar {γ : ℕ} {v : EuclideanSpace ℂ (SpinIndex a)} (hv : v ∈ pencilSpace S a₅ a)
    (hγ : toEuclideanLin (∑ k, gTot a k * gTot a k) v =
      (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v) (h0 : v ≠ 0) :
    ∃ r : ℕ, (γ : ℤ) = S - a₅ + 2 * r ∧ toEuclideanLin (pencilB S a) v =
      (((∏ i ∈ range r, (((S : ℝ) + a₅ - γ) / 2 + 1 + i)) / ∏ i ∈ range r, ((S : ℝ) + 2 + i) : ℝ) : ℂ) •
        v :=
  VolumeGap.pencilB_scalar hv hγ h0

/-- **Theorem 7.1**: the scalar `β_g`: on the part of `V[M₀]` with `G² = g (g + 1)`, `g = γ/2`, `B` is the scalar `β_g`. If this part is not zero,
then `β_g ∈ [0, 1]`, and `β_g > 0` exactly when `|s - j₅| ≤ g ≤ s + j₅`. -/
theorem theorem_7_1_pencilB_beta (S a₅ : ℕ) (a : Fin 3 → ℕ) (γ : ℕ) :
    (∀ v ∈ pencilSpace S a₅ a, toEuclideanLin (∑ k, gTot a k * gTot a k) v =
        (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v →
      toEuclideanLin (pencilB S a) v = (pencilBeta S a₅ γ : ℂ) • v) ∧
    ((∃ v ∈ pencilSpace S a₅ a, v ≠ 0 ∧ toEuclideanLin (∑ k, gTot a k * gTot a k) v =
        (((γ : ℂ) / 2) * ((γ : ℂ) / 2 + 1)) • v) →
      pencilBeta S a₅ γ ∈ Set.Icc (0 : ℝ) 1 ∧
        (0 < pencilBeta S a₅ γ ↔ |(S : ℝ) / 2 - a₅ / 2| ≤ γ / 2 ∧ (γ : ℝ) / 2 ≤ S / 2 + a₅ / 2)) :=
  VolumeGap.pencilB_beta S a₅ a γ

/-- **Theorem 7.1**: the spectrum with multiplicities: the solutions of `A v = -μ B v` in `V[M₀]` are the kernel of `B` plus a space of the dimension
of the `μ`-eigenspace of `T` on the invariant space. -/
theorem theorem_7_1_pencil_spectrum (μ : ℝ) :
    finrank ℂ ↥(pencilSpace S a₅ a ⊓
        LinearMap.ker (toEuclideanLin (pencilA S a₅ a + (μ : ℂ) • pencilB S a))) =
      finrank ℂ ↥(pencilSpace S a₅ a ⊓ LinearMap.ker (toEuclideanLin (pencilB S a))) +
      finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
        LinearMap.ker (toEuclideanLin (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
          tripleProduct (pencilSpins S a₅ a) 0 3 4) - (μ : ℂ) • LinearMap.id)) :=
  VolumeGap.pencil_spectrum μ

end

section

open VolumeGap
open Matrix Finset Module.End

/-- **Theorem 7.2** (The sharp slope): the spectrum of `8T` at `(s; 1/2, 1, 1, s - 1/2)`, `S = 2s ≥ 3`, is `0, ±8x₋, ±8x₊`. -/
theorem theorem_7_2_slope_family {S : ℕ} (hS : 3 ≤ S) {μ : ℝ} :
    HasEigenvalue (toLin' (gridMatrix 2 2 S 1 2 2 (S - 1))) μ ↔
      μ = 0 ∨ (μ / 8) ^ 2 = slopeRoot 1 (S / 2) ∨ (μ / 8) ^ 2 = slopeRoot (-1) (S / 2) :=
  VolumeGap.slope_family hS

/-- **Theorem 7.2**: `q_min = 8ν₀ s + O(1)`, with `0 ≤ q_min - 8ν₀ s ≤ 2`. -/
theorem theorem_7_2_qmin_slope_family_bounds {S : ℕ} (hS : 3 ≤ S) :
    8 * slopeNu * (S / 2) ≤ qmin (gridMatrix 2 2 S 1 2 2 (S - 1)) ∧
      qmin (gridMatrix 2 2 S 1 2 2 (S - 1)) ≤ 8 * slopeNu * (S / 2) + 2 :=
  VolumeGap.qmin_slope_family_bounds hS

/-- **Theorem 7.2**: a bound `q ≥ c j₁ - C` for all positive spins has `c ≤ 8ν₀`. -/
theorem theorem_7_2_slope_le {c C : ℝ} (h : ∀ S a₂ a₃ a₄ a₅ : ℕ, 1 ≤ S → 1 ≤ a₂ → 1 ≤ a₃ → 1 ≤ a₄ → 1 ≤ a₅ →
    GapAtLeast (gridMatrix 2 2 S a₂ a₃ a₄ a₅) (c * (S / 2) - C)) :
    c ≤ 4 * √(10 - 6 * √2) :=
  VolumeGap.slope_le h

end

section

open ThreeSpin
open Matrix Finset Module VolumeGap

variable (a : Fin 3 → ℕ)
variable {a}

/-- **Theorem 7.2**: on `1/2 ⊗ 1 ⊗ 1` at the weight `1/2` the characteristic polynomial of `U_z` is `x (4x⁴ - 20x² + 7)/4`. -/
theorem theorem_7_2_uz_charpoly :
    ∃ h : ∀ v ∈ wSpace ![1, 2, 2] 1,
    toEuclideanLin (uTot ![1, 2, 2] 2) v ∈ wSpace ![1, 2, 2] 1,
    ((toEuclideanLin (uTot ![1, 2, 2] 2)).restrict h).charpoly =
      Polynomial.C (1 / 4) * (Polynomial.X * (4 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 7)) :=
  ThreeSpin.uz_charpoly

end

section

open VolumeGap

/-- **Theorem 7.3** (Linear law on three bounded legs): if three of the legs `2, …, 5` have spin at most `3`, then `q ≥ 4.5579607` and
`q ≥ 8ν₀ j₁ - 1370`. The finite calculation is `boundedLegsCheck`, in the kernel. -/
theorem theorem_7_3_bounded_legs_gap {S : ℕ} {a : Fin 4 → ℕ} (hS : 1 ≤ S)
    (ha1 : ∀ k, 1 ≤ a k) (i : Fin 4) (ha : ∀ k, k ≠ i → a k ≤ 6) :
    GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) 4.5579607 ∧
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 1370) :=
  VolumeGap.bounded_legs_gap hS ha1 i ha

/-- **Theorem 7.3**: the constants `97` and `453` for spins at most `1` and at most `2`. -/
theorem theorem_7_3_bounded_legs_small {S : ℕ} {a : Fin 4 → ℕ} (i : Fin 4) (ha1 : ∀ k, k ≠ i → 1 ≤ a k) :
    ((∀ k, k ≠ i → a k ≤ 2) →
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 97)) ∧
    ((∀ k, k ≠ i → a k ≤ 4) →
      GapAtLeast (gridMatrix 2 2 S (a 0) (a 1) (a 2) (a 3)) (8 * slopeNu * ((S : ℝ) / 2) - 453)) :=
  VolumeGap.bounded_legs_small i ha1

end

section

open VolumeGap
open Matrix Finset Module.End Filter Topology

/-- **Theorem 7.4** (Sublinear growth in the largest spin): the family `(1/2; j - 1/2, j; j, j)`, `K = 2j`. -/
theorem theorem_7_4_qmin_growth_half {K : ℕ} (hK : 2 ≤ K) :
    qmin (gridMatrix 2 2 1 (K - 1) K K K) ≤
      2 * Real.pi * √(K * (2 * K + 1) * (Real.log K + Real.pi ^ 2 / 6)) / √(Real.log K ^ 3) :=
  VolumeGap.qmin_growth_half hK

/-- **Theorem 7.4**: the consequence: `q_min / j_max → 0` along the family. -/
theorem theorem_7_4_qmin_growth_half_tendsto :
    Tendsto (fun K : ℕ => qmin (gridMatrix 2 2 1 (K - 1) K K K) / (K / 2)) atTop (𝓝 0) :=
  VolumeGap.qmin_growth_half_tendsto

end

section

open VolumeGap
open Matrix Finset Module.End

/-- **Theorem 7.4**: second family: along `(1; j, j, j, j)`, `n = 2j + 1`, `q ≤ 8π n √((ln n + π²/6)/(2 ln³(n - 1)))`. Here `K = 2j ≥ 2`. -/
theorem theorem_7_4_qmin_growth_one {K : ℕ} (hK : 2 ≤ K) :
    qmin (gridMatrix 2 2 2 K K K K) ≤ 8 * Real.pi * ((K : ℝ) + 1) *
      √((Real.log ((K : ℝ) + 1) + Real.pi ^ 2 / 6) / (2 * Real.log K ^ 3)) :=
  VolumeGap.qmin_growth_one hK

end

section

open VolumeGap
open Matrix Finset Module

/-- **Theorem 8.1** (Factorial gap closing at valence six): The tangents are in general position, and on the invariant space the Ashtekar-Lewandowski
operator of the vertex with these signs is `A`. -/
theorem theorem_8_1_six_vertex (n : ℕ) :
    (∀ I K L : Fin 6, I < K → K < L → sixSign I K L ≠ 0) ∧
      ∀ ψ ∈ invariantSpace (sixSpins n),
        toEuclideanLin (volumeQ (sixSpins n) fun I K L => (sixSign I K L : ℝ)) ψ =
          toEuclideanLin (sixOp n) ψ :=
  VolumeGap.six_vertex n

/-- **Theorem 8.1**: for odd `n` the operator has a trivial kernel on the invariant space, for even `n ≥ 2` its kernel is two-dimensional. -/
theorem theorem_8_1_six_kernel {n : ℕ} (hn : 1 ≤ n) :
    finrank ℂ ↥(invariantSpace (sixSpins n) ⊓ LinearMap.ker (toEuclideanLin (sixOp n))) =
      if Even n then 2 else 0 :=
  VolumeGap.six_kernel hn

/-- **Theorem 8.1**: for odd `n ≥ 7` there is a nonzero eigenvalue below the factorial bound. -/
theorem theorem_8_1_six_gap_closes {n : ℕ} (hn : 7 ≤ n) (hodd : Odd n) :
    ∃ μ : ℂ, IsInvEigenvalue (sixSpins n) (sixOp n) μ ∧ μ ≠ 0 ∧
      ‖μ‖ ≤ 22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2)) :=
  VolumeGap.six_gap_closes hn hodd

/-- **Theorem 8.1**: the size of the bound: `exp(-n ln n + O(n))`. -/
theorem theorem_8_1_six_bound_size :
    ∃ K : ℝ, ∀ n : ℕ, 7 ≤ n →
    |Real.log (22700 * (((n : ℝ) + 1) * √(2 * n) / 4 + √n / 4) * √12 *
        (((n : ℝ) + 2) ^ (((n : ℝ) - 3) / 2) / ((n - 2).factorial : ℝ) ^ ((3 : ℝ) / 2))) +
      n * Real.log n| ≤ K * n :=
  VolumeGap.six_bound_size

end

section

open VolumeGap
open Matrix Finset Module
open scoped ComplexOrder

/-- **Theorem 9.1** (Rovelli–Smolin gap with a spin-1/2 edge): Five positive spins, one of them `1/2`, with `dim Inv ≥ 2`; `R` is the family of the
absolute values `|q̂_T|`. Then `Q_RS = ∑ |q̂_T| ≥ 3√3` on the invariant space. -/
theorem theorem_9_1_rovelli_smolin_gap {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace a))
    {R : Fin 5 → Fin 5 → Fin 5 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hR : ∀ I K L, I < K → K < L → (R I K L).PosSemidef ∧ R I K L * R I K L = (qHat a I K L)ᴴ * qHat a I K L)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    3 * √3 * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (toEuclideanLin (tripleSum R) ψ)).re :=
  VolumeGap.rovelli_smolin_gap ha h1 hdim hR hψ

/-- **Theorem 9.1**: the variant `∑ √|q̂_T|` of Giesel and Thiemann: it is at least `3·3^{1/4}`. Here `S` is the family of the square roots `√|q̂_T|`.
-/
theorem theorem_9_1_giesel_thiemann_gap {a : Fin 5 → ℕ} (ha : ∀ i, 1 ≤ a i) (h1 : ∃ i, a i = 1)
    (hdim : 2 ≤ finrank ℂ (invariantSpace a))
    {S : Fin 5 → Fin 5 → Fin 5 → Matrix (SpinIndex a) (SpinIndex a) ℂ}
    (hS : ∀ I K L, I < K → K < L → (S I K L).PosSemidef ∧ S I K L ^ 4 = (qHat a I K L)ᴴ * qHat a I K L)
    {ψ : EuclideanSpace ℂ (SpinIndex a)} (hψ : ψ ∈ invariantSpace a) :
    3 * (3 : ℝ) ^ ((1 : ℝ) / 4) * ‖ψ‖ ^ 2 ≤ (inner ℂ ψ (toEuclideanLin (tripleSum S) ψ)).re :=
  VolumeGap.giesel_thiemann_gap ha h1 hdim hS hψ

end

section

open VolumeGap
open Matrix Finset Module.End

variable {t : ℕ} {n : ℕ → ℕ} (M : ∀ k, Matrix (Fin (n (k + 1))) (Fin (n k)) ℝ)

/-- **Theorem 11.2** (The su(2) ladder without defect): Let `2s = t + 1`, `M_dᵀ M_d - M_{d-1} M_{d-1}ᵀ = -d/2` on `V_d` for `-s < d < s`,
`M_{-s}ᵀ M_{-s} ⪰ s/2` on `V_{-s}` and `M_{s-1} M_{s-1}ᵀ ⪰ s/2` on `V_s`. Then there is an orthogonal matrix `U`, whose columns are the vectors of an
orthonormal basis of `⊕ V_d`, that carries `W = ∑ (M_d + M_dᵀ)` to the direct sum of the chains `J_x(σ i / 2)`, `i ∈ I`, with `σ i / 2 ≤ s - 1` and
`σ i / 2 ≡ s (mod 1)`, and of the chains `J(κ i)` on `d = -s, …, s`, `i ∈ K`, with `κ i ≥ s(s + 1)/4`. The basis is adapted to the grading: the vector
that belongs to the site `d` of a chain lies in `V_d` (for `J_x(σ i / 2)` the site number `j` is `d = j - σ i / 2`, which is the number `d + s` in the
list `V_0, …, V_{t+1}`). -/
theorem theorem_11_2_su_two_ladder_split (hM : ∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
      (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin (n (k + 1))) (Fin (n (k + 1))) ℝ))
    (h0 : Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)))
    (h1 : Matrix.PosSemidef (M t * (M t)ᵀ -
      (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n (t + 1))) (Fin (n (t + 1))) ℝ))) :
    ∃ (I K : Type) (_ : Fintype I) (_ : Fintype K) (_ : DecidableEq I) (_ : DecidableEq K)
      (σ : I → ℕ) (κ : K → ℝ)
      (U : Matrix (Σ k : Fin (t + 2), Fin (n k)) ((Σ i : I, Fin (σ i + 1)) ⊕ (Σ _ : K, Fin (t + 1 + 1))) ℝ),
      (∀ i, σ i + 2 ≤ t + 1 ∧ σ i % 2 = (t + 1) % 2) ∧
      (∀ i, ((t : ℝ) + 1) / 2 * (((t : ℝ) + 1) / 2 + 1) / 4 ≤ κ i) ∧
      Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
      ((Uᵀ * ladderMatrix M : Matrix _ _ ℝ) * U : Matrix _ _ ℝ) =
        fromBlocks (blockDiagonal' fun i => jxChain (σ i)) 0 0
          (blockDiagonal' fun i => ladderChain (t + 1) (κ i)) ∧
      (∀ x i j, U x (Sum.inl ⟨i, j⟩) ≠ 0 → 2 * (x.1 : ℕ) + σ i = 2 * j + (t + 1)) ∧
      ∀ x i j, U x (Sum.inr ⟨i, j⟩) ≠ 0 → (x.1 : ℕ) = j :=
  VolumeGap.su_two_ladder_split M hM h0 h1

/-- **Theorem 11.2**: for the matrix `W`: if `s = (t + 1)/2` is a half-integer, every eigenvalue has modulus at least `1/2`; if `s` is an integer,
every nonzero eigenvalue has modulus at least `1`. -/
theorem theorem_11_2_su_two_ladder_gap (hM : ∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
      (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin (n (k + 1))) (Fin (n (k + 1))) ℝ))
    (h0 : Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n 0)) (Fin (n 0)) ℝ)))
    (h1 : Matrix.PosSemidef (M t * (M t)ᵀ -
      (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin (n (t + 1))) (Fin (n (t + 1))) ℝ))) :
    (Odd (t + 1) → ∀ μ, HasEigenvalue (toLin' (ladderMatrix (t := t) M)) μ → 1 / 2 ≤ |μ|) ∧
      (Even (t + 1) → GapAtLeast (ladderMatrix (t := t) M) 1) :=
  VolumeGap.su_two_ladder_gap M hM h0 h1

end

section

open VolumeGap
open Matrix Finset Module.End

/-- **Theorem 11.2**: Every singular value of the bipartite block of `J(κ)` is nondecreasing in `κ`, for all `κ > s(s - 1)/4`, `s = N/2`, where all
links are positive. This contains the range `κ ≥ s(s + 1)/4` of the theorem (for `s > 0`). The singular values are numbered from `0` in decreasing
order, and continued by `0`. -/
theorem theorem_11_2_ladderBlock_singularValues_mono (N : ℕ) {κ κ' : ℝ}
    (h0 : (N : ℝ) / 2 * ((N : ℝ) / 2 - 1) / 4 < κ) (h : κ ≤ κ') (k : ℕ) :
    (toEuclideanLin (ladderBlock N κ)).singularValues k ≤
      (toEuclideanLin (ladderBlock N κ')).singularValues k :=
  VolumeGap.ladderBlock_singularValues_mono N h0 h k

/-- **Theorem 11.2**: `J(s(s + 1)/4) = J_x(s)`, `s = N/2`. -/
theorem theorem_11_2_ladderChain_bottom (N : ℕ) :
    ladderChain N ((N : ℝ) / 2 * ((N : ℝ) / 2 + 1) / 4) = jxChain N :=
  VolumeGap.ladderChain_bottom N

/-- **Theorem 11.2**: For every `s = (t + 1)/2` there is a ladder that satisfies the three hypotheses, namely `W = J_x(s)` with one-dimensional
spaces, that has the eigenvalue `1/2` if `s` is a half-integer, and the eigenvalue `1` if `s` is an integer. -/
theorem theorem_11_2_su_two_ladder_sharp (t : ℕ) :
    ∃ M : ∀ _ : ℕ, Matrix (Fin 1) (Fin 1) ℝ,
      (∀ k < t, (M (k + 1))ᵀ * M (k + 1) - M k * (M k)ᵀ =
        (-(((k : ℝ) + 1 - ((t : ℝ) + 1) / 2) / 2)) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Matrix.PosSemidef ((M 0)ᵀ * M 0 - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      Matrix.PosSemidef (M t * (M t)ᵀ - (((t : ℝ) + 1) / 4) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) ∧
      (ladderMatrix (t := t) (n := fun _ => 1) M).submatrix (fun i => ⟨i, 0⟩) (fun i => ⟨i, 0⟩) =
        jxChain (t + 1) ∧
      (Odd (t + 1) → HasEigenvalue (toLin' (ladderMatrix (t := t) (n := fun _ => 1) M)) (1 / 2)) ∧
      (Even (t + 1) → HasEigenvalue (toLin' (ladderMatrix (t := t) (n := fun _ => 1) M)) 1) :=
  VolumeGap.su_two_ladder_sharp t

end

section

open VolumeGap
open Matrix Finset Module.End

variable {r₀ c₀ r₁ c₁ : Type*} [Fintype r₀] [Fintype c₀] [DecidableEq c₀] [Fintype r₁] [Fintype c₁]
  [DecidableEq c₁]

/-- **Corollary E.4**: for arbitrary real matrices `D₀`, `N`, `D₁` with `Nᵀ N = (4/3) D₀ᵀ D₀ + diag Λ` and `B = (D₀ 0; N D₁)`. `IsLambdaBound D₀ Λ C`
says `C ≥ sup_{x ≠ 0} xᵀ Λ x / ‖D₀ x‖²`. 1. The bound of `σ_min(B)²`, for every `τ > 0`. `B` must have a column, since `σ_min` of a matrix with no
columns has no meaning. If `F₀ = 0` or `F₁ = 0` (a chain with no column) then Lean reads the quotient as `0`, and the paper as `∞`. 2. The same bound
without division: every `g ≥ 0` with `g F₀ ≤ 1 - τ(4/3 + C_Λ)` and `g (1 + τ) F₁ ≤ τ` obeys `g ‖z‖² ≤ ‖B z‖²`. This also covers `F₀ = 0`, `F₁ = 0` and
a `B` with no columns. 3. `C_Λ = 0` is allowed if `Λ ≤ 0`. 4. If `D₀` has the left inverse `E` (for a square `D₀` this is `D₀⁻¹`), then
`C_Λ = ∑_c Λ_c⁺ R_c` is allowed, for any `R_c ≥ ∑_k E_{ck}²`. -/
theorem corollary_e_4 {D₀ : Matrix r₀ c₀ ℝ} {N : Matrix r₁ c₀ ℝ} {D₁ : Matrix r₁ c₁ ℝ} {Λ : c₀ → ℝ}
    (hN : Nᵀ * N = (4 / 3 : ℝ) • (D₀ᵀ * D₀) + diagonal Λ) :
    (Nonempty (c₀ ⊕ c₁) → Function.Injective D₀.mulVec → Function.Injective D₁.mulVec →
      ∀ F₀ F₁ C : ℝ, 1 / lamMin (D₀ᵀ * D₀) ≤ F₀ → 1 / lamMin (D₁ᵀ * D₁) ≤ F₁ → IsLambdaBound D₀ Λ C → ∀ τ > 0,
        min ((1 - τ * (4 / 3 + C)) / F₀) (τ / ((1 + τ) * F₁)) ≤ smin (lowerBlock D₀ N D₁) ^ 2) ∧
    (Function.Injective D₀.mulVec → Function.Injective D₁.mulVec →
      ∀ F₀ F₁ C : ℝ, 1 / lamMin (D₀ᵀ * D₀) ≤ F₀ → 1 / lamMin (D₁ᵀ * D₁) ≤ F₁ → IsLambdaBound D₀ Λ C → ∀ τ > 0,
        ∀ g : ℝ, 0 ≤ g → g * F₀ ≤ 1 - τ * (4 / 3 + C) → g * ((1 + τ) * F₁) ≤ τ →
          ∀ z : c₀ ⊕ c₁ → ℝ, g * ∑ i, z i ^ 2 ≤ ∑ i, (lowerBlock D₀ N D₁ *ᵥ z) i ^ 2) ∧
    ((∀ c, Λ c ≤ 0) → IsLambdaBound D₀ Λ 0) ∧
    (∀ [DecidableEq r₀] (E : Matrix c₀ r₀ ℝ) (R : c₀ → ℝ), E * D₀ = 1 → (∀ c, ∑ k, E c k ^ 2 ≤ R c) →
      IsLambdaBound D₀ Λ (∑ c, max (Λ c) 0 * R c)) :=
  VolumeGap.corollary_E4 hN

end

section

open VolumeGap
open Matrix Finset Module.End

variable {a₂ a₃ a₄ a₅ : ℕ}

/-- **Corollary E.4**: for the block `B` of `T` in a pairing in which no zigzag has a surplus column; the second part is the bound without division,
for chains with no column. -/
theorem corollary_e_4_T [Nonempty (gridDiag 3 a₂ a₃ a₄ a₅ (-1) ⊕ gridDiag 3 a₂ a₃ a₄ a₅ 3)]
    (h₀ : zigImbalance a₂ a₃ a₄ a₅ (-3) ∈ ({0, 1} : Set ℤ)) (h₁ : zigImbalance a₂ a₃ a₄ a₅ 1 ∈ ({0, 1} : Set ℤ))
    {F₀ F₁ C τ : ℝ} (hF₀ : 1 / lamMin ((zigD₀ a₂ a₃ a₄ a₅)ᵀ * zigD₀ a₂ a₃ a₄ a₅) ≤ F₀)
    (hF₁ : 1 / lamMin ((zigD₁ a₂ a₃ a₄ a₅)ᵀ * zigD₁ a₂ a₃ a₄ a₅) ≤ F₁)
    (hC : IsLambdaBound (zigD₀ a₂ a₃ a₄ a₅) (zigLambda a₂ a₃ a₄ a₅) C) (hτ : 0 < τ) :
    min ((1 - τ * (4 / 3 + C)) / F₀) (τ / ((1 + τ) * F₁)) ≤ smin (tBlock a₂ a₃ a₄ a₅) ^ 2 ∧
      ∀ g : ℝ, 0 ≤ g → g * F₀ ≤ 1 - τ * (4 / 3 + C) → g * ((1 + τ) * F₁) ≤ τ → g ≤ smin (tBlock a₂ a₃ a₄ a₅) ^ 2 :=
  VolumeGap.corollary_E4_T h₀ h₁ hF₀ hF₁ hC hτ

end

section

open VolumeGap
open Matrix Finset

/-- **Theorem F.2** (Ownership): Any `j₁ = S/2`, any spins, a colour class `ε ∈ {0, 1}` of columns. `D` is the set of column diagonals: any finite set
that contains all occupied ones, for example all `|δ| ≤ S` of the class. Every row diagonal `ρ` follows `OwnRule`: dropped, or owned by a neighbour
with `θ_ρ ∈ (0, 1)`, if it touches two column diagonals; owned with the coefficient `1` if it touches one. -/
theorem theorem_f_2 {S a₂ a₃ a₄ a₅ : ℕ} {ε : ℤ} (D : Finset ℤ)
    (hD : ∀ p ∈ colourSites S a₂ a₃ a₄ a₅ ε, p.1 - p.2 ∈ D) (own : ℤ → Option ℤ) (θ : ℤ → ℝ)
    (hown : ∀ ρ : ℤ, -(S : ℤ) ≤ ρ → ρ ≤ S → (ρ + S) / 2 % 2 = 1 - ε → OwnRule D own θ ρ) :
    (∀ x : colourSites S a₂ a₃ a₄ a₅ ε → ℝ,
      ∑ δ ∈ D, diagPart x δ ⬝ᵥ (stage S a₂ a₃ a₄ a₅ D own θ δ *ᵥ diagPart x δ) ≤
        (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x) ⬝ᵥ (bBlock S a₂ a₃ a₄ a₅ ε *ᵥ x)) ∧
    ∀ lam : ℝ, 0 < lam →
      (∀ δ ∈ D, Matrix.PosSemidef (stage S a₂ a₃ a₄ a₅ D own θ δ - lam • 1)) →
      Function.Injective (bBlock S a₂ a₃ a₄ a₅ ε).mulVec ∧ SminSqGe (bBlock S a₂ a₃ a₄ a₅ ε) lam :=
  VolumeGap.F2_ownership D hD own θ hown

end

end Papers.LqgVolumeGap
