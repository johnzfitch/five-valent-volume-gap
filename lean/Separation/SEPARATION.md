# Plan and state for "Completeness of Separation" (`complete.tex`)

Notation: `ρ = c²`, `L = log (1/ρ)`, `K = f* C f`, `σ = 4 Im E`, `D = ∂_w² - P(cosh w)/8`, `H = 2∂_s∂_t + V = 2i (D - D̄)`.

## Check of the frozen statements

Numerically at `c² = 1/2` for `(m, dn, λ) = (0,1,1), (1,1,1), (1,2,0), (0,0,0)` the first four levels of the finite grids (extrapolated) were compared with `4 Im E` for the parameters `E` at which a
search found a solution of the linear test. For `dn = 1` all four agree to about `3·10⁻⁵`. For `(1,2,0)` and `(0,0,0)` three of four agree; the search did not return a parameter for the levels
`3.5428` and `3.6109`. (The search starts from finitely many guesses and is not complete; the theorem below settles the question.) No error found in the definitions.

`Main.lean` keeps the definitions; `Copy.lean` has the same definitions word by word in another namespace, because the helper files come before `Main.lean`.

## 1. Converse half and independence: DONE

`Herm.lean` (algebra: `exists_im` writes `K` as `Im (g₁ ḡ₂)`), `CornerCoeff.lean`, `CornerBound.lean`, `InfBound.lean`, `InfMain.lean` (sizes), `Ext.lean` (half-turn, translation, second corner),
`Converse.lean` (`mem_of_test`), `Indep.lean` (`products_independent`).

## 2. The forward half without perturbation theory

The paper follows each level to the long strips by analytic perturbation theory and a bound of the mass. There is a shorter way. The finite volume operator commutes with the operator `Q` of
`ConservedQuantity/Main.lean`, and `Q` is a difference operator of second order on the grid that tends to `2 (D + D̄)`. So a joint eigenvector of the finite operators tends to a pair with `D K = E K`.
Steps:

* **F1, commutation on the grid.** With the signs of `finiteOp` the operators `Q` (diagonal, `+` on the links `(±1, ±1)`, `-` on the links `(±1, ∓1)`) on the sources and on the outputs satisfy
  `A Q = Q A`.
* **F2, consistency.** With `L = ℓ + 1/2`, `C = k + 1/2`, `X = (L + C)/K`, `Y = (C - L)/K` and `ξ_p = (2/K) ψ(X, Y)` for a smooth `ψ` with compact support in `X > 1`, `|Y| < 1`:
  `(8/a²)(Q - κ_a) ξ` tends to the step function of a differential operator applied to `ψ`. All weights are functions of the middle of the link.
* **F3, limits.** `GraphConverges` (compactness): the eigenvectors of `A* A` near `σ²`, chosen as eigenvectors of `Q` too, tend to an orthonormal basis of the singular space.
  The eigenvalue of `Q` converges because `⟪F, φ⟫ ≠ 0` for some test function `φ`; no bound is needed.
* **F4, regularity.** `D K = E K` in the sense of distributions with `K` in `L²` gives `K = f* C f` on each of the two open strips: for a solution `f` the distribution `f ∂_w K - f' K` is antiholomorphic.
* **F5, the test.** `F = 0` for `t = 0` gives one matrix `C` for both strips; `F = 0` for `s = 0` gives the half-turn; `F = 0`, respectively `G = 0`, for `t = π` gives the translation; `K ∈ L²` gives
  the null columns (for the index zero and for half-odd indices nullity follows from the half-turn). The tool is the independence of the products `f̃_a f_b` on a line.

## 3. State of the forward half: DONE

`every_wave_separates` in `Main.lean` has a complete proof (`Forward.singularSpace_eq`). It does not use the hypothesis `2m ≤ dn`.

* F1 `Grid.lean` (`finiteOp_qOp`). F2 `ConsLink`, `ConsOp`, `ConsGrid`, `ConsStep`, `ConsLim` (`consistency`), `Tst.lean`, `TstPsi.lean` (`exists_psi`: the limit of `Q` is
  `aOp = ∂_s² - ∂_t² - 4 Re (P/8) + const` on test functions of the strip).
* F3 `Pick.lean`, `Joint.lean`, `JointLim.lean`, `JointMain.lean` (`exists_joint`: a nonzero `u` in the singular space is not orthogonal to some `x` with a joint eigenpair `(x, y)`).
* F4 `Cauchy.lean` (`pd_tr_eq`), `Wirt.lean`, `RepLoc.lean`, `RepGlob.lean`, `RepStrip.lean` (`exists_matrix`: a weak solution is `f* C f`), `WeakH.lean`, `WeakEq.lean`, `WeakK.lean`,
  `WeakTwo.lean` (`weak_up`, `weak_down`: with `4 E = μ - const + i σ` the functions `y/σ - x` and `(y/σ + x)(s, -t)` are weak solutions on the upper and the lower strip).
* F5, the walls: `Line.lean`, `TestLine.lean`, `TestThree.lean` (`eq_of_low`, `half_of_left`, `turn_of_high`), `Walls.lean`, `WallsTwo.lean` (`exists_one`: one matrix, the half-turn, the closed wall);
  the free wall: `FreeOne.lean`, `FreeWall.lean`, `FreeEndWall.lean` (`turn_free`; test functions that do not vanish for `t = π` show that `G` is constant there).
* F5, the columns: `CornerReg.lean`, `CornerAsy.lean`, `CornerNull.lean` (the two solutions at a corner and their coefficients), `CornerTurn.lean` (`null_of_turn`: index zero and half-odd index),
  `NonInt.lean`, `CornerL2.lean` (`null_of_L2`: integer index `≥ 1`), `InfTail.lean`, `InfNull.lean` (`null_inf`), `NullCols.lean` (`zero_col`, `pi_col`, `inf_cols`).
* The end: `Forward.lean` (`pair_of_joint`, `finite_dim`, `singularSpace_eq`).

## 4. `global_branches`: DONE

`Branches.lean` has the frozen statement; `Open.lean` proves it for the definitions of `Copy.lean`. No file of the folder has a `sorry`.

* **Rellich's theorem.** `PencilSplit`, `PencilSum`, `PencilFin`, `PencilBranch`, `PencilMain` (`branch`), `PencilDeriv` (`deriv_branch`).
* **Continuation.** `Global.lean`, `GlobalMain.lean` (`global`: from `Fam N` to analytic functions on the whole line that count `N`).
* **Assembly.** `ListDim.lean` (`finrank_eq`), `Assemble.lean` (`branches`).
* **`Family.family`: the multiplicities form a family `Fam`.** `FamFred` (Fredholm), `FamTransfer`, `FamLocal`, `FamLoc` (`Disp`: an analytic displacement gives `Loc` and the bound for the speed), `FamShift`
  (`φ = s + η χ`), `FamMeas`, `FamAlg`, `FamPot` (`W_η` is analytic and bounded), `FamVal`, `FamGraph` (the graphs correspond), `Family`. The identity `(ℒ_η F) ∘ φ = ℒ₀ F̃ / φ' + W_η F̃` was checked numerically
  (relative error `5·10⁻³⁰`). The hypothesis `2m ≤ dn` is not needed.

## 5. `growth`: a proof by counting

Notation: `4E = μ - c₀ + iσ`, `E = z²`, `z = x + iy`, `x, y > 0`, `σ = 8xy`, `ρ = e^{-L}`, `T(ρ, E)` the trace of the propagator over `2πi`. The *label* of a joint pair is the number `R` with `|4x - R| ≤ 1/4`.
The proof does not need a bound for `e(L)`, nor the phase for `p = O(1)`: two branches with the same label never meet, so the number of levels with label `R` below a branch cannot change; but it tends to infinity if
`L e(L)` does.

* **G1. Labels on one branch: DONE.** `GroLabel`, `GroCross`, `GroEig`, `GroObs`, `GroMove`, `GroTest`, `GroAlg`, `GroJoint`, `GroBranch` (`cross`: values `μ` near `μ₀` occur for all lengths near `L₀` if they occur
  frequently; the values are bounded near `L₀`; `exists_JP`: a level has a joint pair).
* **G2. Two branches: DONE.** `GroTwo`: if two different branches with joint pairs `(μ, μ')` meet at `L*`, there are two orthogonal joint pairs at `L*` with the limits of `μ` and `μ'`.
  `GroLab`: the label is constant on a branch (`lab_const`), and two branches with the same label do not meet (`meet`).
* **G3. The trace: DONE.** `GroVolt`, `GroTr`, `GroTrace` (`tr_bounds`): `|T(ρ, E) - 2 cos 2πz| ≤ C ρ e^{2πy} / (1 + |z|)` for all `E` and `0 ≤ ρ ≤ 1`, and a bound of the same kind for differences.
  `GroPair` (`pair_at`): a joint pair is a pair of a matrix `C` that satisfies the test. `GroHerm` (`trace_conj`), `GroOne` (`det_trace`, `test_conj`), `GroStrip` (`Tr0_conj`): `conj T = (-1)^dn T`.
  `GroReal`, `GroWin` (`cond`, `first`) and `GroFact` (`has_label`): with `Lσ ≥ K` and `L ≥ L₁(K)` every joint pair has a positive label with the parity of `dn`.
* **G4. One pair for each label: DONE.** `GroUniq` (`uniq_le`: one root in the window of a label; `trace_ne`: there `T ≠ 0, ±2`). `GroHerm` (`dim_one`) and `GroOne` (`four_of_regular`, `test_one`): the matrices of the test
  have real dimension one, because an eigenvector of `M` without a singular part at `w = 0` would have a multiplier with the fourth power one. `GroStrip` (`Tr0_one`), `GroFact` (`one_pair`).
* **G5. Many levels with each label: DONE.** `GroProf` (`pair_of_solutions`: `LinearTest.linear_test`, but with the pair), `GroLevel` (`exact_pair`: `Rule.exact_level`, but with the pair and the parameter `E`),
  `GroIndep` (independence of products of solutions, without the test), `GroMany` (`joint_of_product`, `many`).
* **G6. The count: DONE.** `GroCount` (`Facts`: the three facts), `GroMain` (`growth_of`), `Open` (`facts`, `growth`, `global_branches`).

Numerical checks before the proof (three patterns, `L = 4` to `9`, `x ≤ 30`, `y ≤ 3`): `|T - 2 cos 2πz| (1 + |z|) e^{-2πy} / ρ ≤ 12`.
