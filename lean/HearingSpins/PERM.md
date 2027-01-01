# `trace_perm`: Proposition 4.1, first part (the trace for `(u, v, k)` and `(u, k, v)`)

The proof here is not the one of the paper (formal series in `t`) and not one by a three-term recurrence. It uses an integral transform over one period.

Notation: `u = m + n`, `v = m - n`, `k = λ / 2`, `t = ρ / 4`, `s = (v - k) / 2 > 0`, `p = w + iθ`, `x = e^w`, `y = e^p`.

1. `T f (w) = ∫_0^{2π} sin(θ/2)^(s-1) exp(Λ(w, θ)) f(w + iθ) dθ`, where `exp Λ` is, up to a constant,
   `(cosh w - 1)^γ (cosh w + 1)^δ e^{t cosh w} (cosh p - 1)^α (cosh p + 1)^β e^{-t cosh p} sinh p sinh(w + iθ/2)^(s-1)`,
   `α = -1/4 - (u+v)/4`, `β = -1/4 + (u-v)/4`, `γ = -s/2 - α`, `δ = -s/2 - β`. In the variable `X = cosh w` this is the Euler transform with the kernel `(Y - X)^(s-1)`.
2. `T` maps solutions for `(u, v, k)` to solutions for `(u, k, v)` with the same `E`: `(∂_w² - q̃)(integrand) = ∂_θ B`, `B = 0` at `θ = 0, 2π`.
3. `T` commutes with the translation by `2πi`. By Cayley-Hamilton the two traces agree for each `E` for which `T ≠ 0`.
4. `T ≠ 0` for `E = -κ²`, `κ` large. (`T = 0` does occur for some `E`, for example `ρ = 0`, `E = ((1+v)/2)²`.)
5. The trace is entire in `E`, so the traces agree for all `E`. No condition on `ρ`.

## State: complete

`HearingSpins.Perm.trace_perm` in `PermMain.lean` has the type of the frozen `HearingSpins.trace_perm`. No `sorry`; axioms `propext`, `Classical.choice`,
`Quot.sound`. `Exchange.lean` holds the frozen statement and uses it.

| file | contents |
|---|---|
| `PermTrace` | `trace_diff` (the trace is entire in `E`), `cayley` (characteristic equation), `trace_eq_of_map` (step 3) |
| `PermKernel` | the rational functions of `x, y`; `la_eq`, `kernel_id` (the algebraic identity behind step 2) |
| `PermLog` | the logarithm `Lam` of the kernel, its derivatives in `w` and `θ`, its period |
| `PermWeight` | the weight `sin(θ/2)^(s-1)`, its integrability, the derivative under the integral |
| `PermInt` | the integrand, its derivatives, joint continuity |
| `PermSol` | `Tf_sol` (step 2), `trace_of_ne` (step 3 for the transform) |
| `PermLarge` | `sol_large` (the solution for `E = -κ²`), `laplace` (the right end dominates) |
| `PermMain` | `trace_large` (step 4), `trace_lt` (step 5), `trace_perm` |

Compile in this order, each with `lake env lean -o .lake/build/lib/lean/HearingSpins/X.olean HearingSpins/X.lean`.

Numerical checks made before the proof: the kernel identity, `(T f)'' = q̃ T f`, the translation, the equality of the traces at one complex point, and the
formulas of the paper for `b_l`, `c_l`, `p_l`, `q_l`.
