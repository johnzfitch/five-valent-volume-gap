# The tail with a free wall

For papers 8 and 11 with half-odd common spin. This note proves the statements in `FreeTail.lean` and deduces from them that a pair of the domain with support in
`s ≥ s₁` is a graph limit of test functions. It uses `tail_closed` and `good_density` from `Tail.lean`. It replaces Sections 4 to 7 of `strip.tex` and the free case
of Proposition 5.1 of `patterns.tex`. No parity of `λ` is needed.

Variables as in `TAIL.md`: `U = c cosh s`, `v = -c cos t`, `w = √(c² - v²)`, `Z = 4 ∂_U ∂_v - U v + λ`. A tail is a pair with `Z f = k`, `f = 0` for `U ≤ U₀` and for `v = -c`,
`f ∈ X = L²(dU dv/(⟨U⟩ w))`, `k ∈ Y = L²(⟨U⟩ w dU dv)`. The wall `v = c` is free.

With `P(p, v) = ∫ e^{ipU/2} f dU`, `K` the same for `k`, the equation is `-2i (p ∂_v - v ∂_p) P + λ P = K`, a rotation in the plane of `(p, v)`. The orbits are the circles
`p² + v² = ℓ²`. For `ℓ < c` the circle lies inside the strip; for `ℓ > c` there are two arcs from `v = -c` to `v = c`, one with `p > 0` and one with `p < 0`; `ℓ = c` is critical.
Put `z = p² - w² = ℓ² - c²`. (In `FreeTail.lean` the Fourier variable is `ξ = -p/(4π)`.)

## 1. Flattening at the critical orbit

`J` is the convolution in `U` with `j(x) = ½ J₀(w x/2)` for `x > 0`; its symbol is `1/ζ`, `ζ = √(w² - p²)`, `Re ζ ≥ 0`. `R_δ = (1 + δJ)⁻¹`, the solution operator of the Volterra
equation `u + δ J u = g`; its symbol is `ζ/(δ + ζ)`.

- Contraction: `⟨J u, u⟩ ≥ 0`, because `J₀(y) = (1/π) ∫_0^π cos(y sin θ) dθ` is an average of `cos`, so `⟨J u, u⟩` is an average of `¼ |∫ e^{i a U} u|²`. Then
  `‖u‖² ≤ ⟨u + δJu, u⟩ ≤ ‖g‖ ‖u‖`.
- Causality: `g = 0` for `U < s` implies `R_δ g = 0` there. With the contraction property this gives `∫_{U<s} |R_δ g|² ≤ ∫_{U<s} |g|²` for all `s`, so `R_δ` is a contraction for every nonincreasing
  weight, in particular for `1/⟨U⟩` on functions with support in `U ≥ 0`.
- `Z R_δ f = R_δ Z f` on tails: the kernel satisfies `4 j_{xv} = v x j` and `j(0, v) = ½` is constant. So `Z(Jf) = J(Zf)` for `f` that vanishes for `U ≤ U₀`, and `R_δ` maps tails to tails. Here `f(U, -c) = 0`
  is preserved because `R_δ` acts at fixed `v`.
- The symbol: for `g` with support in `U ≥ U₀` and `q = p + iε` all integrals converge absolutely, and `∫_0^∞ e^{iqx/2} j(x) dx = 1/√(w² - q²)`. For the Laplace transform `F(a) = ∫_0^∞ e^{-ax} J₀(bx) dx`: Bessel's equation gives
  `(a² + b²) F' + a F = 0`, so `(a² + b²) F² = 1`, and `Re F > 0` because `J₀` is an average of `cos`. Then let `ε → 0`; `e^{-εU/2} g → g` in `L²`.

The flattening operator is `R_δ³`, with symbol `m = (ζ/(δ+ζ))³ = O(|z|^{3/2})`. Put `f_δ = R_δ³ f`, `k_δ = R_δ³ k`. For fixed `δ`, `k_δ ∈ Y` because `m` is bounded and Lipschitz in `p` (`lipschitz_multiplier`). As `δ → 0`, `f_δ → f` in `X`:
the contractions converge on the dense set of `g ∈ L²(dU)`, where the symbol converges almost everywhere.

**`lipschitz_multiplier`.** `‖√⟨U⟩ u‖`: for dyadic `R` split `g = g 1_{|U|<R} + g 1_{|U|≥R}`. On `R ≤ |U| ≤ 2R` the images are bounded by `M ‖g 1_{|U| ≥ R}‖₂` and by `R⁻¹ ‖U M_a (g 1_{|U|<R})‖₂ ≤ C M R⁻¹ ‖⟨U⟩ g 1_{|U|<R}‖₂`, since `U` is a derivative in `p`.
Square, multiply by `R` and sum over the dyadic `R`. Another way: `∫ |U| |u|² dU = C ∫∫ |û(p) - û(q)|² (p-q)⁻² dp dq`.

**`mean_bound`.** The mean symbol is `S = (1/L) ∫_{e^{-L}}^1 (1 - m_δ) dδ/δ`. With `a(p,q)` for the difference quotient, by the double integral formula it is enough to bound `∫ |K(p)|² μ(p) dp` by `C ∫ ⟨U⟩ |k|² dU` for `μ(p) = ∫ |S(p) - S(q)|² (p-q)⁻² dq`.
Since `|∂_p m_δ| ≤ C (|p|/|ζ|²) min(|ζ|/δ, δ/|ζ|)` near the critical frequencies, `|∂_p S| ≤ (C/L)(1/|p-w| + 1/|p+w|)` there, and `S` is constant up to small terms for `|ζ| ≪ e^{-L}`. So `μ(p) ≤ C L⁻² / r` for the distance `r` of `p` to `±w` in `e^{-2L-C} < r < 1`, and it is smaller for smaller `r`. For intervals `I` of length `r < 1`
`∫_I |K|² dp ≤ C r log(2/r) ∫ U |k|² dU` if `k = 0` for `U < 1`: expand `|K|²` and use Cauchy-Schwarz with `∫∫ |Ǐ(U-U')|² dU dU'/(U U')`. The sum over the dyadic `r` is at most `C L⁻² ∑_{i ≤ CL} i ≤ C`. (A single `δ` would give `log(1/δ)`.) I computed the norm for `w = 0, 0.3, 1.3` and `L = 2, 4, 6, 8`: it is between 1.0 and 1.9 and decreases with `L`.

## 2. The outer part

For `z > 0` let `P₊(p, v) = ∫_{-c}^v e^{-iλσ(φ(v) - φ(v'))/2} (i / (2p')) m(z) K(p', v') dv'`, `σ = sgn p`, `p' = σ √(z + w'²)`, `φ(v) = arcsin(v/ℓ)`; and `P₊ = 0` for `z ≤ 0`. Let `g` be its inverse transform, `l` that of `1_{z>0} m K`. Then `Z g = l` and `g(U, -c) = 0`.
I checked the formula numerically for an explicit `f` (error 5e-13).

Estimates at fixed `δ`; `C` depends on `δ`, `c`, `λ`. On `z > 0`: `z ≤ p²`, `z ≤ p'²`, `p dp = p' dp'` at fixed `v, v'`, and `|m| ≤ C min(1, z^{3/2})`, `|∂_z m| ≤ C min(z^{-1}, z^{1/2})`.
- `‖g(·, v)‖₂ ≤ C ∫_{-c}^v ‖k(·, v')‖₂ dv' ≤ C (∫∫ w k²)^{1/2}`, because `∫ dv/w = π`. So `∫∫ g²/w < ∞`.
- `e = g_v`: from the transport equation `∂_v P₊ = ∂_p(v P₊/p) + v P₊/p² + (m K - λ P₊)/(-2ip)`. As `1/p² ≤ 1/z`, `P₊/p` and `P₊/p²` obey the same bound as `P₊`. So `‖⟨U⟩⁻¹ e(·, v)‖₂ ≤ C (‖k(·,v)‖₂ + ∫ ‖k(·,v')‖₂ dv')`.
- If one derivative falls on `K` or on the kernel: `‖e(·,v)‖₂ ≤ C (‖⟨U⟩ k(·,v)‖₂ + ∫ ‖⟨U⟩ k(·,v')‖₂ dv')`. Here `v ∂_p + p ∂_v` of `z`, `p'`, `φ` always has a factor `p`, and the powers of `1/p'` are at most five, against `z³` from `|m|²`.
- The two bounds with the splitting of `k` at `U = R` give `∫∫ w e² /⟨U⟩ < ∞`, as in `lipschitz_multiplier`.

**The trace at `v = c`.** Let `B` be the multiplier with the symbol `m 1_{z<0}`, and `g' = f_δ - B f`. The claim is `g' = g`.
(a) For almost every `v`, `‖(Bf)(·, v)‖_∞ ≤ C w ‖f(·,v)‖_{L²(dU/⟨U⟩)}`: the symbol has support in `|p| < w`, is Lipschitz, and is bounded there by `C w³`; estimate the kernel in `L²(⟨U⟩ dU)`. Because of `∫ ‖f(·,v)‖² dv/w < ∞` there are sequences `v → ±c` along which `Bf → 0` uniformly on bounded sets of `U`.
(b) Duality. Let `ψ` be smooth with compact support in `U`, `v₀ ∈ (-c, c)`, and `φ̂ = m̄ 1_{z>0} ψ̂` at `v₀`, first with an additional cutoff that vanishes for `z < η`. Let `Ψ(U, v)` for `v ≤ v₀` be the solution of `Z Ψ = 0` with `2 Ψ_U(·, v₀) = φ`; it is a superposition over `z > η` of
    `(1/p(v)) exp(∓ i (p(v) U + λ φ(v))/2)`, `p(v) = √(z + c² - v²)`, and decays rapidly in `U`. Then `d/dv ∫ f Ψ_U dU = -¼ ∫ k Ψ dU`, and `f(·, -c) = 0`, so `∫ f(U, v₀) φ dU = -½ ∫_{-c}^{v₀} ∫ k Ψ dU dv`. The right side is `∫ g(U, v₀) ψ dU` by the formula for `P₊`.
    Let `η → 0`: the cutoff functions `φ` converge in `L²(⟨U⟩ dU)`, since `m = O(z^{3/2})`, and `f(·, v₀) ∈ L²(dU/⟨U⟩)`.
    The left side is `∫ (f_δ - B f)(U, v₀) ψ dU`. So `g = f_δ - Bf` at almost every `v₀`. No distributions with support in the critical frequencies have to be excluded separately.
(c) `f_δ` and `g` are continuous up to `v = c`. With (a), `f_δ(U, c) = g(U, c)`.

## 3. Conclusion

Let `F` be a pair of the domain with support in `s ≥ s₁`, `s₁` so large that `c cosh(s₁/2) ≥ 1`. As in `TAIL.md` the bounded part of the potential is moved to the other side, and the pair is a tail `(f, k)` with `U₀ = c cosh s₁`. Let `χ(U)` be smooth, `0` for `U ≤ c cosh(s₁/2)` and `1` for `U ≥ U₀`.
For `δ > 0`: `f_δ = χ f_δ = χ g + χ (f_δ - g)`.
- `Z(χ g) = χ l + 4 χ' e ∈ Y`, and `χ g` is a tail with `(χ g)_v = χ e`. By `∫∫ w e²/⟨U⟩ < ∞` the integrals of `F_t² = w² e²` over unit bands in `s` are bounded. `good_density` applies.
- `Z(χ (f_δ - g)) = χ (k_δ - l) - 4 χ' e ∈ Y`, with zero traces at both walls. `tail_closed` applies (for `closed = True`; its graph is contained in the graph for the free wall).
So `f_δ` is in the closed graph for every `δ > 0`.
Let `Λ` be a continuous linear functional on `H × H` that vanishes on the closed graph. Then `Λ(f, k) = Λ(f - f_δ, k - k_δ)` for all `δ`. Take the mean over `e^{-L} < δ < 1` with `dδ/δ`. The first components of the means converge to zero. The second components are the images of `k` under the mean symbols; they are bounded in `Y` by
`mean_bound`, and converge weakly to zero because `|m_δ| ≤ 1`, `m_δ → 1` almost everywhere. So `Λ(f, k) = 0`. ∎
