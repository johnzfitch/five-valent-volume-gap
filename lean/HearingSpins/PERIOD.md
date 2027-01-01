# Plan for `Period.lean` (`inverse.tex`, Theorem 3.1 and Proposition 4.1)

Tested numerically: the traces of the pairings agree to 1.6e-11 (8 random cases), both sides of Theorem 3.1 agree to 4 or 5 digits (3 cases), the error in Proposition 4.1 is `O(ρ²)`.

## Theorem 3.1 without derivatives of the solutions in `L`

Two parameters `ρ`, `ρ' = ρ e^δ` with the same `κ`; `f, g` solve at `ρ` and `F, G` at `ρ'`, with the multipliers `μ, 1/μ`, `μ = exp πiκ`. `⟨·⟩` is the mean over a vertical period.

1. **Corners.** If all singular coefficients at `0` are 1, then `⟨F g - f G⟩ = 0`.
   * `Pair.turn_first`: `f(-w) = α ((1 + h) f - h g)`, `g(-w) = α (h f + (1 - h) g)` on `Lo`, `α² = -1`, and the same for `F, G` with `h'`.
   * The regular solution at the second corner is an eigenvector of `[[μ (1 - h), -h/μ], [μ h, (1 + h)/μ]]` for the eigenvalue `αβ`; the determinant is 1, so `μ + 1/μ + h (1/μ - μ) = αβ + 1/(αβ)`. Hence `h = h'`, and the eigenvector has the same direction.
   * So `D = F g - f G` satisfies `D(-w) = -D(w)` on `Lo`. Near `0`: `f - g`, `F - G` are regular, so `D` is bounded. Near `± πi` the same with the common direction.
   * Let `Φ' = D` on `Om`. `Φ(-w) - Φ(w)` is constant on `Lo`, and zero by `w → 0`. `Φ(w + 2πi) - Φ(w)` is constant on `Rp`; `w → -πi` gives zero.
2. **Infinity.** If all growing coefficients are 1, then `⟨F(· - δ) g - f G(· - δ)⟩ = 0`.
   * On `0 ≤ ± Im w ≤ π` write `(f, g) = A_± U + (1, 1) V_±`. The directions of `A_±` depend only on `μ` and `λ`. So the determinant is a multiple of `U'(· - δ) V - V'(· - δ) U = O(e^(-Re w))`.
3. **Ratio.** Without normalisation: `(b_F / b_G) / (b_f / b_g) = ⟨F g⟩ / ⟨f G⟩` and `(B_F / B_G) / (B_f / B_g) = ⟨F(· - δ) g⟩ / ⟨f G(· - δ)⟩`. So `R(ρ') / R(ρ) = ⟨F(· - δ) g⟩ ⟨f G⟩ / (⟨f G(· - δ)⟩ ⟨F g⟩)`, exactly.
   With `δ → 0` and solutions that are continuous in the parameters: `log R(ρ') - log R(ρ) = - δ ⟨f' g - f g'⟩ / ⟨f g⟩ + o(δ)`, that is `∂_L log R = W / ⟨f g⟩`, `W = f' g - f g'` (`δ` is minus the change of `L`).
4. **Energy.** `f₁` at `κ₁`, `E₁` and `g` at `κ`, `E`: `(f₁' g - f₁ g')' = (E₁ - E) f₁ g`, and over a period the left side changes by the factor `exp (πi (κ₁ - κ)) - 1`. So `(E₁ - E) / (κ₁ - κ) → W / (2 ⟨f g⟩)`. This also shows `⟨f g⟩ ≠ 0`, if the branch exists.
5. The branch, the solutions and their continuity: `PhaseRule/Connection{Trace,Stable,Root}.lean`.

## Proposition 4.1, second part (`energy_first_order`), without the lattice of the paper

`PeriodFree.lean`: the trace does not depend on the base point `s` (one solution with a multiplier gives it), and for `s → ∞` the coefficient at `ρ = 0` tends to `E`; so `Δ(κ²/4, 0) = 2 cos πκ` for all real `m, n`.
`PeriodFirst.lean`: the branch exists (`exists_branch`) by the quantitative inverse function theorem in `κ` with the bounds `TR_bounds`; `moment`: for solutions `f, g` at `ρ = 0` with inverse multipliers
`(κ² - 1) ⟨cosh w · f g⟩ = (n² - m²) ⟨f g⟩`, by a primitive made from the equation of third order for `f g`, tested with `sinh w`.
`PeriodOrder.lean`: solutions change by `O(ρ + |E - κ²/4|)`.
`PeriodBranch.lean`: with `f` at `ρ` and `g` at `0`, `⟨(q_ρ - q_0) f g⟩ = 0`; to first order this is `(E - κ²/4) ⟨f g⟩ + ρ λ/8 ⟨cosh w · f g⟩ = O(ρ²)`, and `⟨f g⟩ ≠ 0`, since the Wronskian of `f, g` is not zero.

## Proposition 4.1, first part (`trace_perm`, in `Exchange.lean`)

Done, with an integral transform; see `PERM.md`.
