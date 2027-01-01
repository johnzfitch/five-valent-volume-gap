# The proof of Theorem 1.1 of `reflections.tex`

Notation: `J = S/2`, `r = R/2`, `x = ip`, `σ = 2rp = Rp`, `n = dn/2`, `k = lam/2`, `a = |j₂ - j₃|` (the charge `m` of the first pair), `u = ℓ + t`, `d = ℓ - t`,
`N = (u + 1)/2`. The spins of the two pairs are `ℓ` and `t`. "Tested" gives the script in the folder of the numerical checks (`refl_*.py`).
All pieces are proved. `CAP.md` has the proof for the high end, `GLUE.md` the one for the joining of the two ends.

| piece | file |
|---|---|
| `prediction_unique` | `Main.lean`, `Prediction.lean` |
| commutation of raising and shift with the two operators | `LeftCoeff*.lean`, `LeftGrid.lean` |
| moments: three-term equation, shift, raising | `LeftMoment.lean` |
| solution of the three-term equation, growing wave | `LeftCert`, `LeftRec`, `LeftGauss`, `LeftConv`, `LeftWave` |
| first moment under the shift; amplitude in closed form | `LeftStart.lean`, `LeftAmplitude.lean` |
| `left_shift`, `left_raise` | `LeftEdge.lean`, `LeftEdgeRaise.lean` |
| `left_exists` | `LeftUnique*.lean`, `LeftExists.lean` |
| `left_solution` | `LeftSolution.lean`, see Section 2 |
| `right_solution` | `Right.lean`, `RightBoth.lean` |
| `glue_identity`, `nullity_fixed`, `fixed_germs`, `fixed_quasi_mode`, `fixed_low_levels` | `Glue.lean`, with the proofs in `GlueIdentity`, `Null*`, `GlueGerms`, `Mode*`, `Low*` |
| `fixed_spin_rule` | `CountMain.lean`, `Main.lean` |
| `fixed_levels_simple`, the wave of a level, the wave with its cluster | `CountMain`, `CountWave`, `CountFlip`, `CountCluster` |

## 1. The route at the low end

The paper integrates over the complex plane. The route here is algebraic and stays on the grid.

1. **Two commuting operators.** `opM` (eigenvalue `2rx`) is the operator of the problem, `opC` (eigenvalue `r² + x²`) is the limit of the conserved quantity of paper 24.
   In the rational gauge of `LeftGrid.lean` all coefficients are rational functions. The function `g` there and the normalised vector `f` satisfy
   `f = i^(u-J) ((J+d)! (J-d)! (u+J+1)!/(u-J)! · (ℓ+m)!/(ℓ-m)! (2ℓ+1) · (t+n)!/(t-n)! (2t+1))^(1/2) g`, with signed charges `m`, `n`.
2. **Two ladders.** `raise` maps the solutions for `J` to those for `J + 1`, `shift` those for `(m, n)` to those for `(m + 1, n + 1)`. Both commute with both
   operators (`raise_opM`, `raise_opC`, `shift_opM`, `shift_opC`, and the versions for the rows `t = 1/2` and for the first row).
3. **Moments.** `S_s(t) = ∑_ℓ s^(ℓ+t) (2ℓ+1) g(ℓ,t)`, `s = ±1`. On them `opC - s opM` is a three-term operator in `t`, symmetric in `J`, `J + m`, `n`, with the eigenvalue
   `(r - s x)²` (`moment_three`, `moment_eq`).
4. **Solution.** With `T = max(|n|, |J + m|)` and `L` the other one of the two numbers, the solution is a convolution of two Gauss sequences (`wave_solve`; Wilson polynomials). Since
   `Re y = r > 0` for `y = r - s x`, the wave `t^y` dominates, and its amplitude is a quotient of Gamma functions (`wave_tendsto`).
5. **First moment.** The shift multiplies it by a polynomial in `y²` (`start_up`, `start_stay`, `start_down`).
6. **Closed form.** With 4 and 5 the amplitude is, up to factors that do not depend on `y`, `Γ(y) / ∏ Γ((1-u'±J+y)/2) Γ((1-v'±J+y)/2)`, `u' = J+m+n`, `v' = J+m-n`: each
   shift changes both by the same polynomial (`amp_up`, `amp_stay`, `amp_down`, `shape_step`), and at `J + m ≤ -|n|` the solution begins at one site (`amp_start`).
7. **`J = r`.** Then `S_+` contains only the wave `N^(-x)` and `S_-` only `N^(x)`, so the quotient of the two amplitudes is the reflection coefficient. `shape_quotient` is
   the formula of the paper, because `W_J V_r = Γ(r+x)/Γ(r-x)` for `J = r`. Tested from end to end: `refl_end.py`.
8. **`J > r`.** Each `raise` multiplies the wave `N^(-x)` by `-(J+1+x)/2` and `N^(x)` by `-(J+1-x)/2`, so the coefficient by `(J+1-x)/(J+1+x) = W_{J+1}/W_J`, and the profile by `1 - X²`.
   The moments do not see the leading waves for `J > r`, because the sums `∑ (±1)^j` of the profile vanish.

The other routes: (A) needs the Lorentz group and singular integrals; (B) is contained in this route; (C) would need the limit `J → ∞` of the solutions.

## 2. The proofs at the low end (`Left.lean`)

* **`left_shift`, `left_raise`.** The ladder identities hold for all functions on `ℤ²`; the coefficients of the links to sites outside vanish, or the function vanishes there (`op_off`, `op_cut`).
* **First-order system** (`LeftFirst`, `LeftConsistent`). The lowering operator from `J` to `J - 1` (`lower'`) together with `opM` gives the values at `(ℓ+1, t)` and `(ℓ, t+1)` from those at
  `(ℓ, t)`, `(ℓ-1, t)`, `(ℓ, t-1)`. For `J = r` it gives zero, and the system is closed.
* **Expansion for `J = r`** (`sol_expand`). Along the diagonals the system is a recursion with the coefficients of `N^(∓x)` up to `O(1/N²)` (`east_step`, `two_waves`). The bound is uniform for `|p| ≤ P`,
  `p = 0` included.
* **Amplitudes for `J = r`** (`left_main`). `moment_limit`: the limit of a moment is the amplitude of one wave. `exists_good`: a family of solutions, polynomial in `x`, with known first moments, along
  a path of shifts and changes of the sign of `n` from a pattern that begins at one site. `refl_shape`: the quotient is `-R_L`.
* **From `J` to `J + 1`** (`Lev.next`, `tower`). The induction carries two expansions: that of the values, and that of `lower'`, in a calculus of `O(N^(-3/4))` uniform in `0 < p ≤ P` (`LeftApp`). By
  the first-order system, now with the source `lower'`, they give the differences along the diagonals to the order `1/N` (`Lev.diff`). The leading terms of `raise` cancel in pairs along two diagonals; the
  differences and a term `(J+1)/(2N)` remain. `lower' ∘ raise = 4 ((J+1)² - r²) ((J+1)² - x²)` closes the induction. No averages are needed.
* **`left_solution`** (`left_solution_P`): for `0 < p ≤ P` with any `P`, and with `g ≠ 0`. The first rows are bounded because the families are polynomial in `x`.
* **`left_exists`.** Existence from `left_solution_P` and the changes of sign `flipM`, `flipN`. Uniqueness (`left_unique`): for `|m| ≥ |n| + J` the grid begins at one corner, which determines
  everything. The shift is injective, because `back ∘ shift = (μ² - (r+x)²)(μ² - (r-x)²)`, `μ = m+n+1`, is not zero for `r, p > 0`; a path of shifts and changes of the sign of `n` leads to the first case.
* **The error** is proved as `O(N^(-3/4))` (`left_solution_strong`, `left_solution_strong_P`; the forms with `-1/2` are corollaries for the same `g`). The method gives every exponent below 1: the
  only loss is the decaying part of `two_waves`, `d (t+1) ≤ (1 - 1/N) d t + C/N²`, of order `log N / N`; all sources are `O(1/N)`. The numbers agree (`refl_rate.py`, 8 patterns, `p = 0.9` to `0.001`).
* **All solutions of `opM g = σ g`.** For even `S` there is no expansion that is uniform up to `σ = 0`: at `σ = 0` the space of solutions has infinite dimension (rows with `S/2` sites give `S/2` equations for
  `S/2 + 1` new values; the truncated nullity grows with the number of rows, `refl_general.py`). For odd `S` there is numerical evidence for such an expansion, tested with `S = 1, 3, 5`, `|σ| ≤ 2`,
  `σ = 0` included, error `O(1/N)`.

## 3. The high end (`Right.lean`)

The proof is in `CAP.md`.

Tested: `refl_right.py` integrates the system from the cap and finds the full matrix of reflections: it is diagonal in the frequencies with `R_R` on the diagonal (`S ≤ 6`, up to 5 values of
`k` for each `S`, `p = 0.3` and `0.02`; the pattern `S = 5`, `k = -3.5` is ill-conditioned from the start `t = 10⁻⁴` and agrees from `t = 10⁻⁵`). `refl_right2.py`: the bounds are uniform for
`10⁻³ ≤ p ≤ 0.9`.

## 4. Joining the ends (`Glue.lean`)

* **`glue_identity`.** For `p > 0` write `H_{-l}(p)` by the reflection formula; both sides have modulus one and are continuous in `p`; the logarithmic derivatives agree by `phaseDeriv_eq`; the
  sign at `p → 0` is the parity of `order_parity`. Tested with the frozen `delta`: `refl_glue.py`, 8430 cases, error at most `2e-5` (from the numerical unwrapping of the argument).
* **`nullity_fixed`.** `FreeEnd/Nullity*.lean` proves this only if the differences `D` of the outer spins are small against `S` (`Big` contains `8 D + 8 ≤ S`), so it does not cover a fixed `S`. The method carries over: the
  nullity does not depend on the pairing (`matNull_perm`), and one pairing with a known source nullity and a count of the sites give the rest; the short first rows change the count.
  Tested: `refl_glue.py`, 2888 grids with `S ≤ 7`, 776 of them with zero singular values, no mismatch.
* **`fixed_germs`.** As `phase_germs`: the derivatives of the two sides differ by `log (R/R') + o(1)` for large `y`, also with the Gamma term; both sides are analytic.
  Tested: `refl_germ.py`, 1168 pairs.
* **`fixed_quasi_mode`.** Let `p` solve the phase rule. The mode is `left_solution` on `i ≤ a^(1/2)`, `right_solution` sampled on `i ≥ a^(1/2)`, and a cutoff between; by `glue_identity` the waves
  agree. The residual is `O(M^(-η))`. The links at the cap are singular: measure the residual in the dual of the graph norm, as in the paper. Replacing `a` by `M` costs `O(1/M)`.
* **`fixed_low_levels`.** By compactness along an ultrafilter: normalised eigenvectors with `σ log M` bounded have limits at both ends and in the middle. The middle gives the scalar problems with the end
  conditions of `leftFree`, `rightFree`, and `nullity_fixed` excludes positive levels with `σ log M → 0`. No boundary values and no energy inequality are needed.
* **`fixed_spin_rule`.** `PhaseRule.Rule.count` with the three statements above, as in `RuleRoot`, `RuleSep`, `RuleMain`, with `phase - 2 gammaPhase` in place of `phase` and with the error
  `exp (-η L)` in place of `exp (-L)`.
  Tested: `reflections_check.py`, six patterns with `S ≤ 4` and `M ≤ 40001`.
