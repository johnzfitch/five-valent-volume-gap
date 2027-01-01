# The right end: plan of the proofs

No wave transform is used. Notation: `u = e^{-s}/2`, `v = -cos t`, `x = u²/2`, `λ = 2σk` with `σ = ±1`, `k : ℕ`. A smooth function with `4 Z_uv = (uv - λ) Z` satisfies `2 Z_st + V Z = 0`.
All displayed identities and rates were tested numerically.

## 1. Sources (`right_impossible`, `right_cost`, `right_not_onto`, and `≠ univ` in `right_dense`)
With `b = λ + u cos t`, `ε = 2 e^S`, `h` smooth with support in `(S, S + 1)`, a translate of a fixed function, put
`F = -(2/√π) h(s) u⁻¹ · sin t / (sin² t + ε²) · b / (b² + 1)`. It is a test function, and
`|H F - h/√π| ≤ C (1/(1 + sin²t/ε²) + ε + 1/(1 + b²))` pointwise, so `‖H F - h/√π‖ ≤ C e^{S/2}`.
A zero mode `Z` with the mean `h` on a set that contains `(S, S + 1)` has `‖h‖² = ⟨Z, h/√π⟩ = ⟨Z, h/√π - H F⟩ ≤ C e^{S/2} ‖Z‖`.

## 2. Half-odd common spin
The wall `t = π` is free for `F`. Start with `G ∈ C_c^∞`, `F₀ = ½ ∫_{-∞}^s ∫_0^t G`, `F_{j+1} = -½ ∫∫ V F_j`. The partial sums solve `H P_n = G + V F_n`, and `V F_n → 0` in `L²(s > -S)`,
since `V = O(e^{-s})`. A slow cut-off at large `s` gives test functions. So the range is dense.

## 3. Explicit zero modes for `λ = 2σk`
`Φ_n(z) = ∑ (-z)^l / (l! (l+n)!)`, `S_ν(a, ξ) = a^ν Φ_ν(aξ)` for `ν ≥ 0` and `(-ξ)^{-ν} Φ_{-ν}(aξ)` for `ν < 0`: `∂_a S_ν = S_{ν-1}`, `∂_ξ S_ν = -S_{ν+1}`.
Let `a = (1 - v²)/8` and `T(ν, j, k)(u, v, ξ) = E^k (v^j S_ν(a, ξ))` with `E = ∂_v - σu/2`, defined by the recursion
`T(ν, j, k+1) = j T(ν, j-1, k) - ¼ T(ν-1, j+1, k) - σ(u/2) T(ν, j, k)`. For continuous `g` and any base point `e`

    Z(u, v) = (-σu/2)^k g(x) - ∫_e^x T(1, 0, k)(u, v, x - x') g(x') dx'

solves the equation. For `ν ≥ 2i + k`, `ξ ≥ -B`, `|v| ≤ 1`: `|T(ν, 0, k)| ≤ C (1 + u)^k / (1 + |ξ|)^i`, with `C` independent of `ν`.
If `g = γ^{(M)}` with `γ` of class `C^M` and compact support in `(0, ∞)`, and `e = 0`, then beyond the support `Z = ± ∫ T(M+1, 0, k)(u, v, x - x') γ(x') dx'`. With `M` large `Z` is square integrable: a zero mode.

## 4. `right_interior`
The mean is `√π⁻¹ (π (-σu/2)^k g(x) - ∫_0^x p(u, x - x') g(x') dx')`, a Volterra operator of the second kind. Take `h` continuous, a finite Neumann sum `G` (the error has a factorial), `γ = χ · (M-fold primitive of G)`, with
`χ = 1` on the relevant interval. The mean on `[a, b]` differs from `h` by at most `‖h‖/2`, and `‖Z‖ ≤ C ‖h‖`. Then iterate in the closed space of zero modes.

## 5. `right_dense`
Let `f ∈ L²(-∞, Y)` be orthogonal to the means. The difference of `Z` for the bases `β` and `0` is the full integral `∫ T(1,0,k)(u,v,x-x') g(x') dx' = ± ∫ T(M+1,0,k)(u,v,x-x') γ(x') dx'`. Put
`Ψ_ν(x') = ∫∫ f(s) T(ν,0,k)(u,v,x-x') dt ds`, `Ψ_ν' = Ψ_{ν+1}`, bounded uniformly in `ν ≥ M+1` on bounded intervals.
* `γ` with support below `x_Y = x(Y)`: the base `β` contributes nothing on `x ≥ x_Y`, so `∫ γ Ψ_{M+1} = 0`, and `Ψ_{M+1} = 0` on `(0, x_Y)`. By Taylor's formula it vanishes on `(0, ∞)`.
* So `f` is orthogonal to the means of `Z` with base `β` for every `γ`. These come from a Volterra equation solved downwards from `β`: every continuous function with compact support occurs up to a small error,
  and `γ` may be cut off below `x_Y`. Hence `f = 0`.

## State: finished
All theorems of the role are proved in the namespace `PrescribedMean.Right`, with the frozen types, and use only the axioms `propext`, `Classical.choice`, `Quot.sound`. `import PrescribedMean.Right` gives all of them.

| Theorem | File |
|---|---|
| right half of `no_zeroModes`: `no_zeroModes_right` | `RightOdd.lean` (with `RightPrim.lean`) |
| `right_impossible`, `right_cost`, `right_not_onto`, `means_ne_univ` | `RightNot.lean` (with `RightSource.lean`, `RightSourceBound.lean`, `RightCost.lean`) |
| `right_dense` | `RightDense.lean` (with `RightPsi.lean`) |
| `right_interior` | `Right.lean` (with `RightInterior.lean`, `RightOnto.lean`) |

Common tools: `RightBasic.lean` (pairings), `RightPhi.lean`, `RightKer.lean`, `RightDecay.lean` (kernels), `RightSol.lean`, `RightZero.lean`, `RightMode.lean` (the explicit zero modes),
`RightCut.lean` (iterated primitives, cut-off), `RightVolt.lean` (the Volterra equation), `RightAvg.lean` (the mean as an operator, approximate solutions).
