# Plan for the phase rule (`phase.tex`)

`ρ = c²`, `L = log (1/ρ)`, `k = λ/2`, `n = dn/2`, `κ = r + ip`, `μ = e^{πiκ}`, `v = ρ e^w / 4`. The equation is `f'' = (P(cosh w)/8 + E) f` on `Re w > 0`.
`cosh w = ±1` only at the points `πiℤ` of the imaginary axis. The coefficient has the period `2πi` and is even in `w`.
`Ode.lean` has existence, uniqueness and the Wronskian for `f'' = q f` on convex sets.

## 1. `linear_test`

Put `K = Im (f ḡ)`, `F(s,t) = (K(s-it) - K(s+it))/2`, `G(s,t) = (K(s+it) + K(s-it))/2`, `σ = 4 Im E`. Then `2F_{st} + VF = σG` and `2G_{st} + VG = σF` inside,
since `V = Im P(cosh w) / 2` and `2∂_s∂_t = 2i(∂_w² - ∂_w̄²)`. The claim follows from `(F, σG) ∈ stripGraph` (by `InDomain.mem_stripGraph`, `HalfStrip/Domain.lean`) and
`⟪ℒφ, G⟫ = σ⟪φ, F⟫` for the test functions `φ` (integration by parts; `φ` vanishes near the corners and for large `s`).

* **The first corner.** The solutions extend to `S₊ = {0 < Im w < π}` and `S₋ = {-π < Im w < 0}` (convex sets that overlap the right half-plane in convex sets).
  With the column `φ = (f, g)`: `φ₊(-w) = A φ₋(w)` on `S₋` with a constant matrix `A`, `det A = -1` (Wronskian). One solution at `0` is `w^(1/2+m)` times an even
  power series; every solution with `SingularAt m · 0` is a multiple of it. So `f - g` is one, and `(1, -1) A = α (1, -1)` with `α = e^{πi(1/2+m)} = i(-1)^m`.
  Since `det A = α²`, also `tr A = 2α`, and `A = α (1 + h N)`, `N = ((1,-1),(1,-1))`.
* **The second corner.** `φ(2πi - w) = M A⁻¹ φ₊(w)` on `S₊`, `M = diag(μ, μ⁻¹)`. The exponents at `πi` are `1/2 ± n`, so `tr (M A⁻¹) = 2i cos πn`, that is
  `μ + μ⁻¹ - h (μ - μ⁻¹) = 2iα cos πn`. For integral `J`, `μ` is real; for half-odd `J` it is imaginary and `cos πn = 0`. In both cases `h` is real.
* **Consequences.** `A` is a phase times a real matrix of determinant one, so `K(it) = K(-it)` for `0 < t < π` and `F(0, t) = 0`. Also `K(w + 2πi) = ±K(w)` with the sign `+`
  for integral `J`; so `F(s, π) = 0`, respectively `G(s, π) = 0`. At `πi` the matrix `M A⁻¹` is a phase times a real matrix and not scalar (the multipliers would have
  modulus one), so the two singular coefficients there have a real ratio and the square of the singular solution drops out of `K`.
* **Size at the corners.** With a second solution `O(|w|^(1/2-m) (1 + |log|w||))` the cross products give `K = O(|w| (1 + |log|w||))`. The identity of `InDomain` with the
  double primitive follows on `[ε, s] × [ε', t]` and by the limit `ε, ε' → 0`; no bound on derivatives is needed.
* **Infinity.** Solutions `U = e^{-v/2} v^{-(k+1)/2}(1 + O(1/v))` on `|Im w| ≤ π` and `V_± = e^{v/2} v^{(k-1)/2}(1 + O(1/v))` on `0 ≤ ±Im w ≤ π` (Lemma 2.1; integral equations on
  rays). `φ = A₊U + BV₊`. `Im (B B̄') = 0` removes `|V|²`. From `V₊(w + 2πi) = q V₋(w)`, `U(w + 2πi) = q⁻¹U(w) + τV₋(w)`, `q = e^{πi(k-1)}`: `MB = τA₊ + qB`. The numbers
  `q, μ, μ⁻¹` lie on one real line through zero, `|q| = 1`, `|μ| ≠ 1`, so `τ ≠ 0` and `A₊` has a real ratio too. Hence `K = O(1/|v|) = O(e^{-s})`.
* `F ≠ 0`: otherwise `G = 0` and `K = 0`, against the Wronskian of `f, g` (different multipliers).

## 2. `connection`

* **The number `E`.** On a fixed vertical segment of length `2π` in `Re w > 0` the propagator is analytic in `(E, ρ)`. At `ρ = 0` its trace is `2 cos(2π√E)`. At `E = κ²/4` the
  derivative in `E` has modulus at least a constant times `p`. A contraction (Newton with fixed slope) on the disc of radius `Cρ/p` gives one root of `tr M = 2 cos πκ`,
  continuous in `p`.
* **The normalisation.** For `z = ±κ` let `f_z` have the multiplier `e^{πiz}` and the mean `(1/2π)∫_{-π}^{π} e^{-z(s+it)/2} f_z(s+it) dt = 1`. The mean does not depend on `s` (periodicity and
  Cauchy). In the coordinate `w' = w - L` the function `e^{-zL/2} f_z(L + w')` has the same normalisation.
* **Left, `ρ = 0`.** `2^{-z} u^{z/2} (1-u)^{(m+1/2)/2} ₂F₁(A_z, B_z; 1+z; u)`, `u = sech²(w/2)`, `A_z, B_z = (1+z+m±n)/2`, has the multiplier `e^{-πiz}`, mean one, and by `Series.lean` the
  singular coefficient (constant) · `T(z)`, `T(z) = 2^{-z}Γ(1+z)/(Γ(A_z)Γ(B_z))`.
* **Right, `ρ = 0`.** `e^{zw'/2} e^{-v/2} ₁F₁((1+z+k)/2; 1+z; v)`, `v = e^{w'}/4`, has the growing coefficient `g(z) = 2^z Γ(1+z)/Γ((1+z+k)/2)`. And `g(z)T(z) = 𝒢(z)`.
* **Stability.** On each side work on one fixed vertical segment. The propagator changes by `O(ρ L^N)`. Project the unperturbed column on the eigenspace of the perturbed propagator
  with `(T₀ - e^{-πiz})/(e^{πiz} - e^{-πiz})`; the denominator costs `C/p`. The singular coefficient at `0` is a constant times the Wronskian with the regular solution, the growing
  coefficient is the Wronskian with `U`; both depend on the parameters with a Lipschitz bound. Everything unperturbed is meromorphic in `z` near `±r`, so it and its inverse are at
  most powers of `1/p`.
* The ratio of the growing coefficients after division by the singular ones is `e^{κL} (g(κ)/T(-κ)) / (g(-κ)/T(κ)) = e^{κL} Q(κ)` up to the factor `1 + η`.

Tested numerically for six patterns at `c = 0.1` and `0.03`: `|E - κ²/4|/ρ` and `|η|/ρ` stay bounded up to powers of `L`.

## 3. `approx_unique`, `phase_rule`, `levels_simple`

* For a record with `β ≤ x` the function `p ↦ pL + φ_r(p)` is increasing on `(0, 1)` for large `L`, and the root is `β/(2r L) (1 + O(1/L))`. Two records with different `β` separate at the
  order `1/L`; with the same `β` they have different `R` and separate by a power of `1/L` (`phase_germs` and analyticity: the first different Taylor coefficient).
* The ratio in `connection` is real where its argument `pL + arg Q(κ) + arg(1 + η)` is a multiple of `π`, and `arg Q(r + i0⁺)` is `πδ_r/2` modulo `π` (`order_parity`; `Q` is real on the real axis).
  The intermediate value theorem on an interval of length `ρ L^{N+1}` around the approximate root gives a real ratio; `linear_test` gives a singular value within `O(ρ L^N)` of `2rp`.
* For a number `x` between two values of the list `endLevel` the count of the `σ_i` below `x/L` is the number of records with `β < x` (`FreeEnd.low_levels`). As many different singular
  values have been found, so these are all of them.
