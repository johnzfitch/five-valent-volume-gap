/-
"Growth with the Common Spin" (`uniform_gap/common_spin/common_spin.tex`): its theorems and corollaries with the numbers of the paper.
Each one is closed by the theorem in which it is proved. Where spins occur as natural numbers, they are the doubled spins.
-/
import LowerDegrees.Layers
import LowerDegrees.Main
import LowerDegrees.SpinExtension
import SharpSlope.Tail
import SharpSlope.TailMax
import SharpSlope.Unconditional
import ThreeSpin.Intercept
import ThreeSpin.PencilForm
import ThreeSpin.Rank

namespace Papers.CommonSpin

section

open SharpSlope
open Matrix Finset Module.End VolumeGap ThreeSpin

/-- **Theorem 1.1** (The sharp bound for every triple): the nonzero eigenvalues of `U_z` have modulus at least `ν_*`, with equality only at
`(1/2, 1, 1)` and `|M| = 1/2`; all other moduli exceed `√1.53 / 2`. -/
theorem theorem_1_1_sharp_slope {a : Fin 3 → ℕ} (ha : ∀ i, 1 ≤ a i) {M : ℤ} {μ : ℝ} (hμ : IsUzEigenvalue a M μ)
    (h0 : μ ≠ 0) :
    SharpLevel a M μ :=
  SharpSlope.sharp_slope' ha hμ h0

/-- **Theorem 1.1**: The slope of the gap along a ray with nonzero levels is at least `4√(10 - 6√2)`. -/
theorem theorem_1_1_ray_slope {b c a : ℕ} (hb : 1 ≤ b) (hc : 1 ≤ c) (ha : 1 ≤ a) (hbc : (b + c) % 2 = 0) (M : ℤ)
    (hne : rayMatrix b c a M ≠ 0) (a₅ : ℕ → ℕ) (h5 : ∀ S : ℕ, M ≤ S → (a₅ S : ℤ) = S - M) :
    ∃ σ : ℝ, 4 * √(10 - 6 * √2) ≤ σ ∧
      Filter.Tendsto (fun S : ℕ => qmin (gridMatrix 2 2 S b c a (a₅ S)) / (S / 2)) Filter.atTop
        (nhds σ) :=
  SharpSlope.ray_slope' hb hc ha hbc M hne a₅ h5

end

section

open ThreeSpin
open Matrix Finset Module.End VolumeGap

/-- **Theorem 1.1**: along a ray with a nonzero level the least `q` is `8 s ν + O(1)`, where `ν` is the least positive modulus of `U_z`. Here
`2ν = qmin (rayMatrix …)`. -/
theorem theorem_1_1_ray_asymptotic (b c a : ℕ) (M : ℤ) (hbc : (b + c) % 2 = 0) (hM : (a + b + c + M) % 2 = 0)
    (hne : rayMatrix b c a M ≠ 0) :
    ∃ K : ℝ, ∀ S a₅ : ℕ, (a₅ : ℤ) = S - M → (a + b + c : ℤ) ≤ 2 * S - M → a ≤ a₅ →
      |qmin (gridMatrix 2 2 S b c a a₅) - 8 * ((S : ℝ) / 2) * (qmin (rayMatrix b c a M) / 2)| ≤ K :=
  ThreeSpin.ray_asymptotic b c a M hbc hM hne

end

section

open SharpSlope
open Matrix Finset Module.End VolumeGap ThreeSpin

/-- **Theorem 1.2** (A finite-spin region). -/
theorem theorem_1_2_finite_region {S a b c d : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d)
    (hS : 1000 * c ≤ S) (hd : 50 * a ^ 2 ≤ d) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S a b c d)) μ) (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| ∧
      (¬(a = 1 ∧ b = 2 ∧ c = 2 ∧ (S = d + 1 ∨ d = S + 1)) → 4.93 * ((S : ℝ) / 2) < |μ|) :=
  SharpSlope.finite_region' ha hab hbc hcd hS hd hμ h0

/-- **Theorem 1.2**: for the four outer spins in any order: `o 0 ≤ o 1 ≤ o 2 ≤ o 3` are the doubled spins `A ≤ B ≤ C ≤ D`, and `σ` says which of them
sits at which edge. -/
theorem theorem_1_2_finite_region_any_order {S : ℕ} {o : Fin 4 → ℕ} (σ : Equiv.Perm (Fin 4)) (ha : 1 ≤ o 0) (hab : o 0 ≤ o 1)
    (hbc : o 1 ≤ o 2) (hcd : o 2 ≤ o 3) (hS : 1000 * o 2 ≤ S) (hd : 50 * o 0 ^ 2 ≤ o 3) {μ : ℝ}
    (hμ : HasEigenvalue (toLin' (gridMatrix 2 2 S (o (σ 0)) (o (σ 1)) (o (σ 2)) (o (σ 3)))) μ) (h0 : μ ≠ 0) :
    8 * slopeNu * ((S : ℝ) / 2) < |μ| ∧
      (¬(o 0 = 1 ∧ o 1 = 2 ∧ o 2 = 2 ∧ (S = o 3 + 1 ∨ o 3 = S + 1)) → 4.93 * ((S : ℝ) / 2) < |μ|) :=
  SharpSlope.finite_region_any_order σ ha hab hbc hcd hS hd hμ h0

end

section

open LowerDegrees
open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-- **Theorem 1.3** (Growth past the linear bound): `A < B < C ≤ D`, `A ≡ B ≡ C` modulo one, `C - B = m`, and `J` integral or `J + D ≥ A + B + C`:
then `q ≥ c_m J B^{1/4}`. Doubled labels, `S = 2J`. -/
theorem theorem_1_3_spin_growth {m : ℕ} (hm : 1 ≤ m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ S a b d : ℕ, 1 ≤ S → 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → (S % 2 = 0 ∨ a + b + (b + 2 * m) ≤ S + d) →
    GapAtLeast (gridMatrix 2 2 S a b (b + 2 * m) d)
      (κ * ((S : ℝ) / 2) * ((b : ℝ) / 2) ^ ((1 : ℝ) / 4)) :=
  LowerDegrees.spin_growth hm

/-- **Theorem 1.3**: for the four outer spins in any order: `σ` says which of `A, B, C, D` sits at which edge. -/
theorem theorem_1_3_spin_growth_any_order {m : ℕ} (hm : 1 ≤ m) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ (S a b d : ℕ) (σ : Equiv.Perm (Fin 4)),
    1 ≤ S → 1 ≤ a → a < b → (b - a) % 2 = 0 → b + 2 * m ≤ d → (S % 2 = 0 ∨ a + b + (b + 2 * m) ≤ S + d) →
    GapAtLeast (gridMatrix 2 2 S (![a, b, b + 2 * m, d] (σ 0)) (![a, b, b + 2 * m, d] (σ 1))
      (![a, b, b + 2 * m, d] (σ 2)) (![a, b, b + 2 * m, d] (σ 3)))
      (κ * ((S : ℝ) / 2) * ((b : ℝ) / 2) ^ ((1 : ℝ) / 4)) :=
  LowerDegrees.spin_growth_any_order hm

end

section

open LowerDegrees
open Finset VolumeGap ThreeSpin SharpSlope Filter Topology

/-- **Theorem 1.4** (The cost with `L` layers): the uniform formula `E_L(r) = m²/(2L) log(1 + N) + O_m(1)`. -/
theorem theorem_1_4_layer_cost {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, ∀ b a r L : ℕ, LowerDegrees.Admissible b a r → 1 ≤ L →
    |layerMin b m a r L - (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r)| ≤ K :=
  LowerDegrees.layer_cost hm

/-- **Theorem 1.4**: the transfer is feasible on the first layer and costs at most `E_1(r) + O_m(1)`. -/
theorem theorem_1_4_transfer_excess {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, ∀ b a r : ℕ, LowerDegrees.Admissible b a r →
    LayerFeasible b m a r 1 (fun i _ => transfer b m a r m i) ∧
      shellCost m r (transfer b m a r m) ≤ layerMin b m a r 1 + K :=
  LowerDegrees.transfer_excess hm

/-- **Theorem 1.4**: `ℰ_m > 2m`. -/
theorem theorem_1_4_two_mul_lt_diskMin {m : ℕ} (hm : 1 ≤ m) :
    2 * (m : ℝ) < diskMin m :=
  LowerDegrees.two_mul_lt_diskMin hm

/-- **Theorem 1.4**: `E_∞(r) → ℰ_m` as `N → ∞`, and the minimising arrays, weighted by `√ω_i` and extended by zero, converge in `ℓ²` to the minimiser
on the disk. -/
theorem theorem_1_4_all_layers_limit {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℕ → ℝ} (hf : DiskFeasible m f)
    (hf' : HasSum (fun p : ℕ × ℕ => f p.1 p.2 ^ 2) (diskMin m)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℝ, ∀ b a r : ℕ, LowerDegrees.Admissible b a r → N₀ ≤ layerScale b m a r →
      |layerMin b m a r (r + 1) - diskMin m| ≤ ε ∧
      ∀ x : ℕ → ℕ → ℝ, LayerFeasible b m a r (r + 1) x → layerCost m r (r + 1) x = layerMin b m a r (r + 1) →
        ∑' p : ℕ × ℕ, ((if p.1 + 2 * p.2 ≤ r then √(omega m p.1) * x p.1 p.2 else 0) - f p.1 p.2) ^ 2 ≤
          ε :=
  LowerDegrees.all_layers_limit hm hf hf' hε

end

section

open LowerDegrees
open Finset VolumeGap ThreeSpin SharpSlope Polynomial

/-- **Theorem 1.5** (A simultaneous extension): one bounded linear map, for every `d ≥ b + 2m`. It respects every degree cutoff and the parity, for
each of the weights `z`, `z₋`, `z₊`. -/
theorem theorem_1_5 {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, ∀ a b d : ℕ, 1 ≤ a → a < b →
    (b - a) % 2 = 0 → b + 2 * m ≤ d → ∀ ν : ℤ → ℝ, VerticalWeightAll a d ν →
    ∃ g : ℕ → ℝ[X] →ₗ[ℝ] ℝ[X], ∀ f : ℝ[X], f.degree ≤ a →
      (∀ y ∈ nodes a, f.eval (y : ℝ) =
        ∑ i ∈ range (a + 1), orthoOP (nodes b) (rayW b m) i y * (g i f).eval (y : ℝ)) ∧
      (∑ i ∈ range (a + 1), omega m i * ∑ y ∈ nodes a, ν y * (g i f).eval (y : ℝ) ^ 2 ≤
        K * (b + 1) * ∑ y ∈ nodes a, (rayW b m y * ν y : ℝ) * f.eval (y : ℝ) ^ 2) ∧
      (∀ r i : ℕ, f.degree ≤ r → (i ≤ r → (g i f).degree ≤ (r - i : ℕ)) ∧ (r < i → g i f = 0)) ∧
      ∀ ε : ℝ, ε ^ 2 = 1 → f.comp (-X) = C ε * f → ∀ i, (g i f).comp (-X) = C ((-1) ^ i * ε) * g i f :=
  LowerDegrees.simultaneous_extension_all hm

end

section

open SharpSlope
open Matrix Finset Module.End VolumeGap ThreeSpin

/-- **Theorem 5.3** (Weighted extension): for `B ≥ 43/2` and `1 ≤ m < 2B`. -/
theorem theorem_5_3 {a b m r : ℕ} (ha : 1 ≤ a)
    (hab : a < b) (hpar : a % 2 = b % 2) (hb : 43 ≤ b) (hm : 1 ≤ m) (hmb : m < b) (hr : r ≤ a) :
    ∃ x : ℕ → ℝ, Represents b m a r x ∧
      ((b : ℝ) + 1) * shellCost m r x ≤ ((m : ℝ) * (b + m + 1)) ^ ((5 : ℝ) / 4) * √m :=
  SharpSlope.weighted_extension' ha hab hpar hb hm hmb hr

end

section

open SharpSlope
open Finset VolumeGap ThreeSpin Filter Topology

/-- **Corollary 15.1** (The least cost in one degree): For fixed `m ≥ 1`, `B - A ≥ 1` and `|r - A| ≤ K₀`, as `B → ∞`: every representation costs at
least `(m²/4 - ε) log B`, the transfer costs at most `(m²/4 + ε) log B`. -/
theorem corollary_15_1_logarithm_necessary {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      shellCost m r (transfer (a + 2 * e) m a r m) ≤ ((m : ℝ) ^ 2 / 4 + ε) * Real.log a ∧
      ∀ x : ℕ → ℝ, Represents (a + 2 * e) m a r x →
        ((m : ℝ) ^ 2 / 4 - ε) * Real.log a ≤ shellCost m r x :=
  SharpSlope.logarithm_necessary hm he hε

/-- **Corollary 15.1**: uniqueness of the leading term: a representation with this leading cost differs from the transfer by `o(log B)`. -/
theorem corollary_15_1_optimal_unique {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ (B₀ : ℕ) (δ : ℝ), 0 < δ ∧ ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      ∀ x : ℕ → ℝ, Represents (a + 2 * e) m a r x →
        shellCost m r x ≤ ((m : ℝ) ^ 2 / 4 + δ) * Real.log a →
          shellCost m r (fun i => x i - transfer (a + 2 * e) m a r m i) ≤ ε * Real.log a :=
  SharpSlope.optimal_unique hm he hε

/-- **Corollary 15.1**: for fixed `m`, as `B → ∞`, the maximum over `A, r` of the minimum fraction over all representations is asymptotic to
`m^{1/4} log B / (4 (2B)^{1/4})`. -/
theorem corollary_15_1_maxMin_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun b => maxMin b m / predicted b m) atTop (𝓝 1) :=
  SharpSlope.maxMin_tendsto hm

/-- **Corollary 15.1**: the bound `𝒞 = O_m(1 + log(1 + N))`. -/
theorem corollary_15_1_transfer_cost_le {m : ℕ} (hm : 1 ≤ m) :
    ∃ K : ℝ, ∀ a b r : ℕ, 1 ≤ a → a < b → a % 2 = b % 2 →
    r ≤ a → shellCost m r (transfer b m a r m) ≤ K * (1 + Real.log (1 + tailN b m a r)) :=
  SharpSlope.transfer_cost_le hm

/-- **Corollary 15.1**: the asymptotics `𝒞 ∼ (m²/2) log N` as `N → ∞`. -/
theorem corollary_15_1_transfer_cost_asymp {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ a b r : ℕ, 1 ≤ a →
    a < b → a % 2 = b % 2 → r ≤ a → K ≤ tailN b m a r →
      |shellCost m r (transfer b m a r m) - (m : ℝ) ^ 2 / 2 * Real.log (tailN b m a r)| ≤
        ε * Real.log (tailN b m a r) :=
  SharpSlope.transfer_cost_asymp hm hε

/-- **Corollary 15.1**: For fixed `B - A = e` and `r = A + O(1)` (`|2r - 2A| ≤ K₀`) the fraction of the allowance used by the transfer is asymptotic
to `m^{1/4} log B / (4 (2B)^{1/4})`. -/
theorem corollary_15_1_transfer_fraction_asymp {m e K₀ : ℕ} (hm : 1 ≤ m) (he : 1 ≤ e) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℕ, ∀ a r : ℕ, B₀ ≤ a → r ≤ a → |2 * (r : ℤ) - a| ≤ K₀ →
      |fraction (a + 2 * e) m r (transfer (a + 2 * e) m a r m) / predicted (a + 2 * e) m - 1| ≤ ε :=
  SharpSlope.transfer_fraction_asymp hm he hε

/-- **Corollary 15.1**: for fixed `m`, as `B → ∞`, the maximum over `A, r` of the fraction used by the transfer is asymptotic to
`m^{1/4} log B / (4 (2B)^{1/4})`. -/
theorem corollary_15_1_maxTransfer_tendsto {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun b => maxTransfer b m / predicted b m) atTop (𝓝 1) :=
  SharpSlope.maxTransfer_tendsto hm

end

section

open LowerDegrees
open Finset VolumeGap ThreeSpin SharpSlope Filter Topology

/-- **Theorem 16.2** (The transition): `E_L(r) = ℰ_m + m²/(2L) log(1 + N) + o(1)` as `N → ∞` and `L → ∞` at arbitrary relative speeds. -/
theorem theorem_16_2 {m : ℕ} (hm : 1 ≤ m) {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ L₀ : ℝ, ∀ b a r L : ℕ, LowerDegrees.Admissible b a r → N₀ ≤ layerScale b m a r → L₀ ≤ L →
      |layerMin b m a r L - (diskMin m + (m : ℝ) ^ 2 / (2 * L) * Real.log (1 + layerScale b m a r))| ≤
        ε :=
  LowerDegrees.transition hm hε

end

section

open ThreeSpin
open Matrix Finset Module VolumeGap

variable (a : Fin 3 → ℕ)
variable {a}

/-- **Theorem 20.1** (Symmetric form of the pencil): `T = J₁·(J₂ × J₃ + J₄ × J₅)` at the doubled spins `(S, 2B, 2C, 2A, S - M)`. A Hermitian `h` with
the blocks of the theorem on the total spins `g ≤ 2s - M` has there the spectrum of `-2T` with multiplicities. If `H_s > R₀` all blocks occur and the
last inequality holds; `u` is any bound for the norm of `U_z` on the weight space. -/
theorem theorem_20_1 {S a₅ : ℕ} {M : ℤ} (hM : (a₅ : ℤ) = S - M) :
    ∃ h : Matrix (SpinIndex a) (SpinIndex a) ℂ, h.IsHermitian ∧
      (∀ v ∈ pencilBlocks a S M, toEuclideanLin h v ∈ pencilBlocks a S M) ∧
      (∀ γ γ' : ℕ, (γ : ℤ) ≤ 2 * S - M → (γ' : ℤ) ≤ 2 * S - M → ∀ v ∈ gBlock a M γ, ∀ w ∈ gBlock a M γ',
        inner ℂ w (toEuclideanLin h v) =
          if γ = γ' then (hParam S M : ℂ) * inner ℂ w (toEuclideanLin (uTot a 2) v) +
            inner ℂ w (toEuclideanLin (kTriple a) v)
          else if γ = γ' + 2 ∨ γ' = γ + 2 then
            ((√(hParam S M ^ 2 - ((max γ γ' : ℕ) / 2 : ℝ) ^ 2) : ℝ) : ℂ) *
              inner ℂ w (toEuclideanLin (uTot a 2) v)
          else 0) ∧
      (∀ μ : ℝ, finrank ℂ ↥(pencilBlocks a S M ⊓
          LinearMap.ker (toEuclideanLin h - (μ : ℂ) • LinearMap.id)) =
        finrank ℂ ↥(invariantSpace (pencilSpins S a₅ a) ⊓
          LinearMap.ker (toEuclideanLin ((-2 : ℂ) • (tripleProduct (pencilSpins S a₅ a) 0 1 2 +
            tripleProduct (pencilSpins S a₅ a) 0 3 4)) - (μ : ℂ) • LinearMap.id))) ∧
      (((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2 < hParam S M → pencilBlocks a S M = wSpace a M ∧
        ∀ u : ℝ, (∀ w ∈ wSpace a M, ‖toEuclideanLin (uTot a 2) w‖ ≤ u * ‖w‖) → ∀ v ∈ wSpace a M,
          ‖toEuclideanLin (h - (hParam S M : ℂ) • uTot a 2 - kTriple a) v‖ ≤
            (hParam S M - √(hParam S M ^ 2 - (((a 0 + a 1 + a 2 : ℕ) : ℝ) / 2) ^ 2)) * u * ‖v‖) :=
  ThreeSpin.symmetric_pencil hM

/-- **Theorem A.1** (The rank away from the lattice): `C - B` integral. -/
theorem theorem_a_1_rank_away {M : ℤ} (ha : ∀ i, 1 ≤ a i) (hpar : (a 0 + a 1) % 2 = 0) (H : ℂ) :
    wRank a M (lMatrix a H) ≤ wRank a M (uTot a 2) ∧
      ((¬∃ k : ℕ, k ≤ a 0 + a 1 + a 2 ∧ H = -((a 0 + a 1 + a 2 : ℕ) : ℂ) / 2 + k) →
        wRank a M (lMatrix a H) = wRank a M (uTot a 2)) :=
  ThreeSpin.rank_away ha hpar H

/-- **Theorem A.1**: the example `(B, C, A) = (1, 1, 1/2)`, weight `1/2`, `H = 5/2`: rank `4` falls to `3`. -/
theorem theorem_a_1_rank_example :
    wRank ![2, 2, 1] 1 (uTot ![2, 2, 1] 2) = 4 ∧
    wRank ![2, 2, 1] 1 (lMatrix ![2, 2, 1] (5 / 2)) = 3 :=
  ThreeSpin.rank_example

end

section

open ThreeSpin
open Matrix Finset Module VolumeGap Filter Topology

variable {a : Fin 3 → ℕ} {M : ℤ}

/-- **Theorem A.1**: At `(B, C, A) = (1, 1, 1/2)` and the weight `1/2` the monomials with the index triples
`(0,2,0), (1,1,0), (2,0,0), (0,1,1), (1,0,1)` are a basis of the weight space, `2 i ℒ(5/2)` has there the printed matrix (the image of the `j`-th
monomial is the `j`-th column), and this matrix has rank three. -/
theorem theorem_a_1_rank_example_matrix :
    LinearIndependent ℂ (fun i => monoVec ![2, 2, 1] (exampleIndex i)) ∧
      Submodule.span ℂ (Set.range fun i => monoVec ![2, 2, 1] (exampleIndex i)) = wSpace ![2, 2, 1] 1 ∧
      (∀ j, toEuclideanLin ((2 * Complex.I) • lMatrix ![2, 2, 1] (5 / 2)) (monoVec ![2, 2, 1] (exampleIndex j)) =
        ∑ i, exampleMatrix i j • monoVec ![2, 2, 1] (exampleIndex i)) ∧ exampleMatrix.rank = 3 :=
  ThreeSpin.rank_example_matrix

end

section

open ThreeSpin
open Matrix Finset Module VolumeGap

variable (a : Fin 3 → ℕ)
variable {a}

/-- **Theorem B.1** (The arithmetic spectrum): the criterion: for an occurring weight and `C - B ≥ 0` integral, `U_z` is injective on the weight space
exactly in mixed parities with `C ≥ A + B + |M|`. -/
theorem theorem_b_1_uz_invertible_iff {M : ℤ} (ha : ∀ i, 1 ≤ a i) (hpar : (a 0 + a 1) % 2 = 0) (hBC : a 0 ≤ a 1)
    (hM : wSpace a M ≠ ⊥) :
    wSpace a M ⊓ LinearMap.ker (toEuclideanLin (uTot a 2)) = ⊥ ↔
      (a 0 + a 2) % 2 = 1 ∧ (a 2 : ℤ) + a 0 + |M| ≤ a 1 :=
  ThreeSpin.uz_invertible_iff ha hpar hBC hM

/-- **Theorem B.1**: the spectrum with multiplicities of `-X₀⁻¹ N`: the eigenvalues are `±(C - A - B + 1 + i + 2j)`, `0 ≤ i ≤ 2p`, `0 ≤ j ≤ t - 1/2`,
where `P = 2p` is the even and `Q = 2t` the odd one of `2A`, `2B`. The dimensions add up to that of the weight space, so the matrix is diagonalisable.
-/
theorem theorem_b_1_arithmetic_spectrum {M : ℤ} (ha : ∀ i, 1 ≤ a i) (hpar : (a 0 + a 1) % 2 = 0)
    (hM : wSpace a M ≠ ⊥) (hmix : (a 0 + a 2) % 2 = 1) (hrect : (a 2 : ℤ) + a 0 + |M| ≤ a 1)
    {P Q : ℕ} (hPQ : (P = a 0 ∧ Q = a 2) ∨ (P = a 2 ∧ Q = a 0)) (hP : Even P) (z : ℂ) :
    finrank ℂ ↥(wSpace a M ⊓ LinearMap.ker (toEuclideanLin (nMatrix a + z • uTot a 2))) =
        ((range (P + 1) ×ˢ range ((Q + 1) / 2) ×ˢ ({1, -1} : Finset ℤ)).filter fun x =>
          z = x.2.2 * (((a 1 : ℂ) - a 2 - a 0) / 2 + 1 + x.1 + 2 * x.2.1)).card ∧
      finrank ℂ ↥(wSpace a M) = (P + 1) * (Q + 1) :=
  ThreeSpin.arithmetic_spectrum ha hpar hM hmix hrect hPQ hP z

/-- **Theorem B.1**: an example outside the criterion: on `1/2 ⊗ 1 ⊗ 1` at the weight `1/2` the characteristic polynomial of `U_z` is
`x (4x⁴ - 20x² + 7)/4`. -/
theorem theorem_b_1_uz_charpoly :
    ∃ h : ∀ v ∈ wSpace ![1, 2, 2] 1,
    toEuclideanLin (uTot ![1, 2, 2] 2) v ∈ wSpace ![1, 2, 2] 1,
    ((toEuclideanLin (uTot ![1, 2, 2] 2)).restrict h).charpoly =
      Polynomial.C (1 / 4) * (Polynomial.X * (4 * Polynomial.X ^ 4 - 20 * Polynomial.X ^ 2 + 7)) :=
  ThreeSpin.uz_charpoly

end

end Papers.CommonSpin
