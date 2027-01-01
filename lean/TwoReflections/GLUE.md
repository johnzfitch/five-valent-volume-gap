# Joining the two ends: the plan

Statements: `Glue.lean`, `Main.lean`. `GlueNeeds.lean` keeps only the definition `IsWhole`; the statement about the high end is `ModeCap.right_full` (`ModeCap*.lean`).
Notation: `J = S/2`, `n = J + b - c` (diagonal, `0 ≤ n ≤ S`), `u = b + c`, `N = (u+1)/2` (row), `M` = second smallest doubled spin + 1, `y = N/M = 1/cosh t`, `T = tanh t`.

## 1. `nullity_fixed` (done: `Null*.lean`)
The matrix nullity does not depend on the pairing. For the pairing with a free first row the source nullity is the number of sources of the first row; for every other
pairing it follows from the number of sites, in closed form.

## 2. `fixed_spin_rule` (done from the three statements of `Glue.lean`: `Count*.lean`, `Count.fixed_spin_rule`)
Counting with the error `exp(-ηL)` and with a finite list of levels. `Count.fixed_levels_simple`: the levels up to a fixed index are simple.

## 3. `fixed_quasi_mode` (done: `Mode*.lean`, `Mode.quasi_mode_vector`)
The strong residual is small, on sources and outputs together, so no graph norm and no cutoff at the cap are needed. (`ModeSpec.lean`: residual → eigenvalue → level.)

**The vector.** `w(b,c) = i^(u-J) N^(-1/2) a_n / √C(S,n)`, with
* on the right `a_n = a_n(t)`, the solution of `(S-n+1)(∂+q_{n-1}) a_{n-1} + (n+1)(∂-q_{n+1}) a_{n+1} = iRp a_n`, `q_n = (k-(n-J)/cosh t)/sinh t` (`CAP.md`, (D)): it contains `F` (odd `n`)
  and `G` (even `n`), and `a_n = prof_n (R_R y^(-ip) + (-1)^(n+1) y^(ip)) + O(e^(-t/2))`, `(k-(n-J)) a_n = O(T)`, two bounded derivatives;
* on the left `a_n = R_R M^(ip) · (gauge) · g`, `g` from `left_solution`. The two waves agree if `R_L R_R M^(2ip) = 1`, which is the phase rule;
* between them the cutoff `χ = clamp (2 - N/√M)`.

**Residual on the right.** With `U = √(M₁² - (N+h/2)²)`, `V = √(M₂² - (N-h/2)²)`, `h = n-J`, the two links between the diagonals give exactly
`(N/M)(U a_n(t₋) - V a_n(t₊)) → (∂+q_n) a_n` and `(N/M)(U a_n(t₊) - V a_n(t₋)) → -(∂-q_n) a_n`, `t± = t(N ± 1/2)`, `M₁ - M₂ = k`,
`U² - V² = k(M₁+M₂) - 2Nh`. The error is `C(1/N + 1/x)`, `x = M T²`, if `x ≥ K₀`, and `O(1)` on the other rows (at most `K₀ + O(1)`). The sum of `N^(-1)(error)²` over `N ≥ √M` is `O(M^(-1/2))`.

**Residual on the left.** The links differ from their limits by the factor `1 + O(N²/M² + 1/M)`; the sum over `N ≤ 2√M` is `O(1/M)`.

**The cutoff.** The two vectors differ by `O(N^(-1/2) M^(-1/4))` for `N ≍ √M`; the commutator gives `O(M^(-1/2))` for the sum of squares. So `η = 1/4`.

**The norm** is bounded below: on the diagonal `n = 0`, from two blocks of rows whose phases differ by an angle in `[π/8, π]`.

Tests: `glue_right.py` (gauge and residual), `glue_need.py` (the statement `right_full`, 9 cases, `p = 0.9, 0.3, 0.03`).

## 4. The wave (done: `CountGap`, `CountWave`, `CountFlip`)
From 2 and 3: the level of the record is separated by a power of `1/log M` from the others, so the unit eigenvector is within `C M^(-1/8)` of `W/‖W‖`, `W` the quasi-mode of 3.
`‖W‖² = 2κ log M + O(1)`; with the factor `(2κ log M)^(-1/2)` and the explicit wave `flat` the distance is `O((log M)^(-1/2))`. `Good.wave` contains all estimates of one level, for a
numbering `e` with the properties `Good`. At a site `|W - flat|² ≤ C (N^(-5/2) + 1/M)`: the exponent `5/2` is that of `left_solution_strong`.

## 5. `fixed_low_levels` (done: `Low*.lean`)
**Upper bound** (`LowUpper`): the quasi-modes give a level next to the prediction of each of the first records.

**Lower bound** (`LowMain.lower`), by contradiction along an ultrafilter on which `log M · q_i/(2M) ≤ lead(e i) - ε`.
1. `LowAlg`: then the matrix has `ν + i + 1` orthonormal vectors on the sources, the zero modes included, with singular values at most `Λ · 2M / log M`; `ν` is the constant of 1.
2. Coordinates (`LowSet`, `LowLink`): `a_n(k) = (-1)^k √N √C(S,n) F`. In them the operator is a first-order difference of the diagonals `n` with a small right side.
3. `LowStep` ... `LowBound`: the vectors scaled to the square norm `log M` satisfy `Σ_n |a_n(k)| ≤ C` for the rows `N ≤ (1-θ)M`, for a fixed small `θ`. The input is a Hardy inequality at the corner and a discrete
   Gronwall estimate; the mass of the rows near the cap is `O(1)` (`LowTail`).
4. `LowOsc`, `LowSlow`: the change of `a_n` between two rows far from both ends is small with their `log`-distance divided by `log M`, so `a_n` has a continuous limit `g_n(s)`, `N = M^s`, `0 ≤ s ≤ 1`, uniformly on
   `M^η ≤ N ≤ M^(1-η)`. No boundary value is needed.
5. `LowMean`, `LowPair`, `LowFam.gram`: the scalar products tend to `Σ_n ∫ g_n g'_n / C(S,n)`. So the limits are orthonormal.
6. `LowZero.coef_zero`: the matrix is symmetric, so the pairing with the quasi-mode of a record `q` vanishes if the limit of the singular value differs from `lead q`. In the limit the
   quasi-mode is the wave `cos` or `sin` of `target q · (s - 1)` (`LowRefl`, `LowWave`, `LowOrth`).
7. `LowComplete`: the waves of one `R` are complete in `L²(0,1)` (Parseval of `FreeEnd/LowerBasis`), with the constant if `R` is free at both ends; the profiles `P_R` are complete in `n`.
8. Only the `i` records before `e i` and the `ν` constants can pair with the limits: a combination of the `ν + i + 1` limits is orthogonal to all of them, so it is zero, against 5.

## 6. The cluster (done: `ModeSpan`, `CountCluster`)
`J` is the set of the other levels with the leading term of the level `i`; the same leading term and the same `R` give the same record, so they have another `R`. All other eigenvalues,
also zero and the negative ones, are at distance at least `2M a / log M`. With the residual `O((2M)² M^(-1/2))` the square of the distance of `W` from the span of the cluster is
`O(M^(-1/2) (log M)²)`.

## Order of the files
`Glue` imports `CountRecords`, `ModeMain` and `LowMain`; `CountMain` imports `Glue`; `CountPatt` holds the filter of the pattern, which both halves use.
`Count.fixed_spin_rule` is Theorem 1.1; `Main.lean` repeats it as `fixed_spin_rule`. The definitions are in `Defs.lean`.
