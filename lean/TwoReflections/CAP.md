# The high end: a proof of `right_solution`

**State.** The statement is proved in `Right.lean`, with no `sorry`. `right_solution_both` in `RightBoth.lean` also gives the waves of the output `G`, and
`Amp.cap_waves` in `RightEnd.lean` gives the waves of all components `aₙ` together.

Notation: `J = S/2`, `r = R/2`, `k = lam/2`, `z = 1 + J - ip`, `al = J + r`, `be = J - r`, `c = cosh t`, `s = sinh t`, `T = tanh t`, `y = 1/c`.

**Origin.** The cap problem is the operator `J · ∇` on sections with values in spin `J` over hyperbolic three-space, for fields that do not change along a geodesic
and have the angular number `k` around it; `t` is the distance from the geodesic. So there is an explicit solution, an integral over the boundary sphere.

## 1. The solution

`w = τ + iθ`, `z₁ = exp(w/2)`, `z₂ = exp(-w/2)`, `a = exp(t/2)(z₁+z₂)/2`, `b = exp(-t/2)(z₁-z₂)/2`, `N = 2(|a|²+|b|²) = 2(c cosh τ + s cos θ)`,

`f(U) = c ∫∫ exp(-ikθ) (a(U+1) + b(U-1))^al (b̄(U+1) - ā(U-1))^be N^(-z) dτ dθ = ∑ aₙ Uⁿ`, `τ ∈ ℝ`, `θ ∈ (0, 2π)`.

With `d = n - J` and `qₙ = (k - (n-J)/c)/s`:
`(S-n+1)(∂+q_{n-1}) a_{n-1} + (n+1)(∂-q_{n+1}) a_{n+1} = 2irp aₙ`  (D).
`F_l = (-1)^l a_{2l+1} / √C(S,2l+1)` and `G_j = -iRp (-1)^j a_{2j} / √C(S,2j)` solve the cap problem. (D) is an identity between the kernel and its derivatives; the
derivatives in `θ`, `τ` integrate to `ik` and `0`. The kernel is at most `C/N` in modulus, so everything is bounded near `t = 0`, uniformly in `p`.

## 2. Raising

A first-order operator maps the kernel of `(al, be, z)` to `2z` times the kernel of `(al+1, be+1, z+1)`, pointwise.

## 3. `J = r`

`M_j = c ∫∫ exp(-ikθ) a^j b^(S-j) N^(-z)` satisfy, for `1 ≤ j ≤ S` and `0 ≤ j < S`,
`M_j' = (T + ip - (T+1/T)(S-j+1)/2) M_j - (j-1)/(2sc) M_{j-2} + (k/s) M_{j-1}`,
`M_j' = (T - ip - (T+1/T)(j+1)/2) M_j - (S-j-1)/(2sc) M_{j+2} + (k/s) M_{j+1}`.
So for large `t`: `M_S ~ β exp(ipt)`, `M_0 ~ α exp(-ipt)`, the others are `O(exp(-t/2))`, uniformly in `p`. No second-order equation appears, hence no loss at `p → 0`.

* `α = π i^S exp(-iπk) 2^(-J+ip) / (J - ip)`: the integral concentrates at `w = iπ` (dominated convergence for fixed `p`; the uniformity comes from the equation).
* `β`: the complex conjugate with `ξ ↔ η` (`M_j → conj M_{S-j}`) is a second bounded solution. Two bounded solutions are proportional: the flux is conserved and zero, so
  `|α| = |β|` for every bounded solution, and one with `α = β = 0` vanishes. Compare the leading terms at `t = 0`: with `n₀ = J + clamp(k, -J, J)`, `m = |k - (n₀-J)|`,
  `a_{n₀} ~ κ t^m`, `κ = real · Γ((z+m+n₀-J)/2) Γ((z+m-n₀+J)/2) / Γ(z)`, so `β = conj α · (-1)^(S-n₀) κ / conj κ`.

## 4. `J > r`

Uniform bounds with all derivatives are needed here, because the operator contains `∂`: the class `Cl w n` of functions of `(p, t)` that are `O(exp(-wt))` for `t ≥ 1`,
uniformly in `0 < p ≤ 1`, together with `n` derivatives in `t`.

At `t → ∞` the raising operator is `(U²-1)(∂ - 1 - J)` on any sequence, so the two waves `exp(∓ipt)` get the factors `-(J+1±ip)`; none is small. The quotient changes by
`(J+1-ip)/(J+1+ip) = W_{J+1}/W_J`.

## 5. The amplitude one, and the vector `e`

`aₙ ~ A exp(-ipt) x'ₙ + B exp(ipt) xₙ`, `xₙ` the coefficient of `Uⁿ` in `(U+1)^al (U-1)^be`, `x'ₙ = (-1)^(S+n) xₙ`. `|α|` has a positive lower bound on `0 < p ≤ 1`, so
one may divide by the incoming amplitude. `y^(ip)` and `(2 exp(-t))^(ip)` differ by `O(exp(-2t))`. `e_l = (-1)^l x_{2l+1} / √C(S,2l+1)`; `Cᵀ C e = R² e` because
`(1-U²) f' + S U f = (al-be) f` for `f = (U+1)^al (U-1)^be`; `e ≠ 0` because `R ≠ 0`.

## 6. The files

* Algebra: `RightAlg`, `RightAlgCap`, `RightAlgTwo`, `RightAlgAll` (the two identities), `RightField`, `RightVec` (the vector `e`), `RightGamma` (`R_R` from `κ`).
* The integrals: `RightNice` (integration over the sphere), `RightKernel`, `RightDeriv`, `RightEqs`, `RightSolve`, `RightCap` ((D) gives `IsCap`), `RightPsi`, `RightMono`,
  `RightBase` (Section 3, the equations).
* `J = r`: `RightOde`, `RightExpand` (waves), `RightZero` (uniqueness), `RightFlux` (`|α| = |β|`, the conjugate), `RightGaussInt`, `RightPeak`, `RightAlpha` (the number `α`),
  `RightBeta`, `RightLead`, `RightCore` (the number `κ`).
* `J > r` and the end: `RightClass`, `RightWaves`, `RightLift`, `RightAmp`, `RightEnd`, `RightBoth`, `Right`. Definitions: `RightDefs`.

Tests: `cap_kernel.py` (D), `cap_raise.py` (raising, and the equations at `J = r`), `cap_numeric.py` (the integral solves the cap problem and has the quotient `R_R`),
`cap_bounds.py` (the two inequalities of the statement, `0.01 ≤ p ≤ 1`).
