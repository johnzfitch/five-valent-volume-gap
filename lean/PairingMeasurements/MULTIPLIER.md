# The sum of two logarithms in one sector

The proofs of `box_levels`, `levels_below`, `box_total`, `const_values` (`Main.lean`) and `mean_constant` (`ConservedQuantity/Mean.lean`). All five are finished.
The paper is `digammas.tex`, Sections 3, 7 and 8. The proof of the first two is not the paper's. It has no limit theorem for packets and no compactness.

## Numerical check of the frozen statements

`log (1 + l₃₄)` is a Stieltjes integral of resolvents of a tridiagonal matrix, so one sector can be computed up to `L = 13`.

- The frozen operators on the full tensor space give the spectrum of the tridiagonal model (six cases with `S = 1, 2, 3`, to `1e-15`).
- **`box_levels`.** Let `p` be the solution of `Re ψ(q + ip/2) = λ` for the level `λ` with the number `s = 1, 2`. The numbers `δ = π s / p - L` for `L = 5, …, 13`
  lie close to one curve `δ(p)` for each of `q = 1, 3/2, 2`, and `p δ(p)` decreases in size as `p → 0`. The values of `δ` at the smallest `p` are `-3.3`, `-4.7`, `-5.6`.
  The extrapolated `δ(0)` is between `-3.6` and `-4.2` for `q = 1` and between `-5.0` and `-5.9` for `q = 3/2`. A finite `δ(0)` means that the statement is right with the relative correction
  `-2 δ(0) / L`, which is why `L ≤ 7.9` did not decide it.
- **`levels_below`.** The slope of the number of levels in `L`, times `π`, is `p` within about six per cent for `p = 1, 2, 4, 8` (four sectors, `L ≤ 7.4`). The least level is above `ψ(q)` in all cases.
- `C = 1.36807745…`, `V = 0.49861567…`, and the constant of `Mean.lean` is `γ + C - 1/2 = 1.44529311…`.

## Notation in one sector

`a, b, c` are the spins `j₂, j₃, j₄`, and `g = j₅ + h`. The matrix of `(J₃ + J₄)²` in the basis `l = l₂₃` has the diagonal `v_l` and the links `-w_l` (paper, (3.12), (3.13)). It depends only on
`{A, C} = {a + b + 1, g + c + 1}` and `{α, β} = ±{a - b, g - c}`. Choose the names so that `C ≥ A` and `α ≥ |β|`. Then `l = α, α + 1, …, A - 1`. Put

    μ = α + β,  ν = α - β,  μ' = C - A,  σ = 1 + (μ + μ') / 2,
    a_l = (l-α)(l-β)(A+l)(C-l) / (2l(2l+1)),   b_l = (l+1+α)(l+1+β)(A-l-1)(C+l+1) / (2(l+1)(2l+1)),
    W_l > 0 with W_l a_l = W_{l-1} b_{l-1},    Ψ_s(x) = ½ (ψ(x+1-s) + ψ(x+1+s)).

For `v_l = √W_l y_l` the matrix becomes `(V y)_l = v_l y_l - a_l y_{l-1} - b_l y_{l+1}`, with rational coefficients. All identities below were checked with 40 digits on eight sectors.

## The exact identities

1. **Ladder.** For `y(s)_l = Γ(l+1-s) / Γ(l+1+s)`: `V y(s) = s'(s'-1) y(s) + c(s) y(s+1)`, `s' = σ - s`, `c(s) = (α-s)(s-β)(A+s)(C-s)`.
2. **Coefficients.** For an eigenvector of `V` with the spin `k`, the scalar product with `y(s)` is a polynomial in `s` times `Γ(α+1-s) / Γ(A+s)`. By 1 this polynomial and
   `(s-β)_{k-k₀} (k+1+σ-s)_{k₁-k}` satisfy the same first-order recursion, so they are proportional.
3. **Ground state.** The derivative of 2 in `s` gives `(Ψ_s(l) + Ψ_{s'}(k)) y(s) = τ(s) y(s)`, `τ(s) = ½ (ψ(α+1-s) + ψ(s-β) + ψ(A+s) + ψ(C+1-s))`. At `s = (μ+1)/2` one has `s' = (μ'+1)/2`,
   `τ = ψ(q) + ½ (ψ(A+s) + ψ(C+1-s)) = ψ(q) + L + O(1/M)`, and `√W_l y(s)_l` is a positive vector `ω_l`, close to a multiple of `l^{-1/2}`.
4. **Kernel.** The derivative of 2 at the pole `s = α + 1` gives the first column of `Ψ_m(k)`, `m = (μ'-ν)/2`. The commutator with `V` determines the other columns: for `l > l'` the entry is
   `-K(l,l')`, `K = ½ √((2l+1)(2l'+1)) σ_{l'} / (σ_l (l-l') (l+l'+1))`, with an explicit increasing `σ_l`, close to a multiple of `l^ν` below the upper end.

## Consequences

5. `log (1 + x) ≥ Ψ_s(x)`, because `ψ` is concave and `ψ ≤ log`. So `D - (τ - L)` is at least `R = Ψ_s(l) + Ψ_{s'}(k) - τ`.
6. The entries of `ψ(k + x)` off the diagonal are `≤ 0` in the basis `l`: `k + ½ = √(V + ¼)` has this property (iteration for the root), hence its resolvents are `≥ 0`, and `ψ` is a limit of sums of resolvents.
7. By 3 and 6, `⟨v, R v⟩ = ∑_{l > l'} K'(l,l') ω_l ω_{l'} |v_l/ω_l - v_{l'}/ω_{l'}|²` with `K' ≥ 0`.
8. **Moving cuts** (paper, Lemma 7.1): from `overlap_le`, on the whole tensor space. It gives the first part of `levels_below` alone, and it moves an estimate from one end to the other.

## The proof of `levels_below` and `box_levels`

Write `m(p) = Re ψ(q + ip/2)`, `λ_s = m(π s / L)`, and let `n` be the dimension of the sector. All constants depend only on the sector.

1. **Waves.** The identity 3 holds for complex `s`. On the line `s = (μ+1)/2 + iy` it gives a vector with the phase `2y log l`, and its imaginary part (with a suitable constant phase) is a real vector `u_s`,
   `2yL = π s`, that is small at both ends. `Wave.residual`: `|⟨u_s, (D - λ_s) v⟩| ≤ C y √ends(v) + C √(log n)/n |v|`, where `ends(v)` is the sum of `|v_i|² / (1 + i)` and of the same expression in the other basis.
2. **The waves see every low vector.** `Frame.frame`: if `⟨v, D v⟩ ≤ E |v|²` and `v` has little mass on finitely many labels at both ends, then `c L |v|² ≤ ∑_{s ≤ S} |⟨u_s, v⟩|²` with `S ≤ C L`.
   The proof uses the jump form at another `s`, where the lower bound of the jump weights is exact (`Frame.energy_jump`), so the overlap estimate is not needed in any sector; then averages over blocks in `log l`, and the
   finite Fourier transform.
3. **Overlaps.** `Spec.overlap`: `|⟨u_s, u_{s'}⟩| ≤ C` for `s ≠ s'`, and `c L - C ≤ |u_s|² ≤ C (L + 1)`.
4. **The right end.** `Spec.exists_tail` (from 8 above): the mass at the right end is bounded by the energy and by the mass on finitely many labels of the other basis.
5. **`levels_below`.** `Spec.upper_count`: the spectral subspace below `E`, with finitely many linear conditions and orthogonal to the waves with `λ_s < E + δ`, has a bounded dimension, by 1, 2 and Bessel.
   `Spec.lower_count`: the waves with `λ_s ≤ E - δ` are almost in the spectral subspace, and by 3 the matrix of the normalized overlaps differs from the identity by a bounded Hilbert-Schmidt norm. Both counts have an error `O(1)`.
6. **`box_levels`, upper bound.** `Spec.box_upper`: the span of `u_1, …, u_{s+1}`. Here `Spec.coer`, `c ends(v) ≤ ⟨v, (D - τ_h) v⟩ + C |v|² / n`, makes the errors `O(L^{-5/2})`.
7. **`box_levels`, lower bound.** `Spec.box_lower`: let `X < π² c_h (s+1)²`, and let `v` be in the spectral subspace below `τ_h + X / L²` and orthogonal to `u_1, …, u_s`. By 1, for `(D - λ_{s'})⁻¹ v`, one has
   `|⟨u_{s'}, v⟩| ≤ K |v| / s'`. The sum of the squares is bounded, but by 2 it is at least `c L |v|²`. So `v = 0`.

## State

Finished (no `sorry`):

| file | content |
|---|---|
| `Defs` | the definitions of `Main.lean`, moved without a change |
| `ConstNum`, `Const` | bounds for `ψ`, the numbers `C`, `V`, `γ + C - 1/2` |
| `BoxTotal` | `box_total` |
| `CountCuts`, `CountSquare`, `SectorForm` | the moving cuts (consequence 8), `Square.lower_spins`: `D ≥ -C` uniformly, on the whole space |
| `RadialLadder` … `RadialKernel` | identities 1 to 4: `Dat.ladder`, `Dat.coef`, `Dat.ground`, `Dat.column`, `Dat.kernel` |
| `SectorBasis` … `SectorForms` | the sector as a tridiagonal problem: `exists_model`, `join`, `reduction` |
| `BoxPositive`, `BoxForm` | consequences 5 to 7: `offdiag`, `form_eq` (the sum of squares), `exact_lower`, `log_lower` |
| `SectorProblem` | the sector in the words of `Main.lean`: `sectorSpace_eq`, `problem`, `bottom`, `no_levels` |
| `BoxBounds`, `BoxWeights` | powers for the weights and for the ground state |
| `WaveDigamma` … `WaveEst` | step 1; also `mm_small`, `mm_lower`, `mm_mono`: the multiplier near `p = 0` with the constant `c_q` |
| `WavePhys` | `Phys.two`: the two bases in the invariant space |
| `FrameDft` … `FrameThm` | step 2 |
| `SpecCount`, `SpecNear`, `SpecTrial` | counting with approximate eigenvectors, for a symmetric operator in a space of finite dimension |
| `SpecCoord`, `SpecPhys`, `SpecTail`, `SpecSector` | the matrix of `D` in coordinates, `countBelow` and `lowest` in terms of its eigenvalues, step 4, the constants of a sector |
| `SpecWave`, `SpecGram`, `SpecFlat`, `SpecOverlap` | steps 1 and 3 in coordinates |
| `SpecUpper`, `SpecLower`, `SpecLevels` | step 5 |
| `SpecCoer`, `SpecBoxUp`, `SpecBoxTrial`, `SpecResolvent`, `SpecBoxLow`, `SpecBox` | steps 6 and 7 |
| `SpecVec` … `SpecVecC` | `window`, `vec_limit`: the eigenvectors near the bottom of a sector are standing waves |
| `SpecInt`, `SpecModel`, `SpecSine`, `SpecAng` | sums and integrals, the data of a sector for a given basis (`sec_model`), `eig_sine`, the overlap of a sine and a plane wave (`ang_lim`) |

Nothing in these files uses an eigenvector of the conserved quantity. The theorems of `Main.lean` on such eigenvectors are in the `State` files (`STATE.md`) and the `Prof` files; no statement of `Main.lean` is open.
