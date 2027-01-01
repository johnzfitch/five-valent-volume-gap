# The left end: plan

Notation: `E = L²(strip)`, `R` the closure of the range of `H`, `J h = h(s)/√π`, `T = J*` the mean, `Q` the projection to `R`, `N = {h | J h ∈ R}`.
`Dom F G` says that `F` is continuous on the closed strip, zero on the walls, `O(r^α)` at the corners, and `F = ½ I (G - V F)`, `I` the double
primitive (`HalfStrip.InDomain` without the condition `F ∈ L²`).

1. **Volterra** (`LeftVolt`). For bounded `A` the equation `u + A I u = g` has a solution with `e^{-M s} u ∈ L²`; the same with the mean over `t` removed.
   So `R` is dense for half-odd common spin, and `R + ran J` is dense for integral common spin. This gives `no_zeroModes` and `left_injective`.
2. **A priori bounds** (`LeftDom*`). `Dom F G` with bounded support in `s` is in the closed graph, so `FreeEnd.LeftEnd.left_estimate` and the corner estimate
   hold for all pairs of `Dom`. By compactness and `sl_span`, `∫_{1<s<2} F² ≤ C ‖G‖²` if `F` is orthogonal to the `m` products there.
   So the set of the `G` with a solution `F` is closed; it is `R` for a closed wall, and everything for `n = 1/2` with a free wall.
   The normalised `F(s, t)` is a bounded functional of `G`; so weak convergence of `G` gives convergence of `F` at each point, and
   `T G = ∫ V F dt / √π` converges in `L²`: `T` is compact on `R`.
3. **Count** (`LeftCount*`). `F` on the half `t < π/2` is a solution for `(m, 1/2)`, free wall, with a bounded perturbation, and on `t > π/2` for `(n, 1/2)`
   reflected. The data are `m + n` numbers and `f ∈ E`; the condition is `(1 - K) f = k(a)`, `K` compact. The map `(a, f) ↦ (1 - K) f - k(a)` is onto by 1 and
   the closed range, so its kernel has dimension `m + n` (index zero). It maps onto `N` with a kernel of dimension `m`. So `dim N = n`.
4. **Consequences.** `1 - J* Q J` is positive with a compact perturbation. Unique continuation (`h = 0` near `∞` implies `h = 0`) gives the bounded intervals,
   `n = 0` gives `N = 0`.
5. **Analyticity**: the slices of `F_t` solve a linear equation with analytic coefficients in `L²(0, π)`, also in `z = e^{-s}` at `0`.
6. **Long intervals**: a basis of `N` with distinct orders at `z = 0`.
7. **Short intervals**, `Y = e^{-L}`. Upper bound: the weighted corner estimate with an exponent at distance `δ ~ 1/(1 + L)` from the critical one gives
   `∫_{s < Y} (∫ V F dt)² ds ≤ C Y (1 + [n > 0] L) ‖G‖²` for `G` in `R`. Lower bound: a bump of size `Y` at the corner for `n = 0`; for `n > 0` the homogeneous solution
   `R sin (2 n θ)` of the corner equation (`R`, `θ` polar coordinates there), cut off by `η (log R / L)` with `η` supported in `[-5/4, -1/4]`. The cutoff also removes a
   neighbourhood of the corner, so that the trial function is smooth.

## State

Complete: `Left.lean` contains `no_zeroModes` (the left half of the statement in `Main.lean`), `left_injective`, `left_codimension`, `left_zero`, `left_interior`,
`left_obstruction`, `left_bounded`, `left_long`, `left_short`. No file contains `sorry`.

Files in the order of the imports: `LeftBasic`, `LeftMean` (the mean `tm` and its adjoint `jm`), `LeftAbs`, `LeftVolt`, `LeftDom` (`Dom`), `LeftRange` (`rng`, the growth
condition `Gr`), `LeftDense`, `LeftEst` (`Est`), `LeftSol` (`Sol`), `LeftCore`, `LeftApri` (`apri_sol`), `LeftLimit` (`limit`), `LeftHom` (`hom_span`, `mass`), `LeftNorm`
(`mem_rng_iff`, `free_onto`), `LeftFred` (abstract, `count`), `LeftSeq` (`seqc`, `mn_dct`, `mn_img`), `LeftComp` (`mean_cpt`), `LeftExt` (`ext`), `LeftFlip` (`sol_flip`, `half`),
`LeftPhi`, `LeftGlue`, `LeftGlueOp` (`exists_K`), `LeftBack`, `LeftKer`, `LeftCount` (`finrank_Nn`), `LeftCost` (`cost_le`, `le_cost`, `lower_bd`, `means_eq`), `LeftWhole`
(`codimension`, `finite_of`, `cost_mono`, `zero`).

- Step 5: `LeftOde` (analytic linear equations in a Banach space), `LeftPotAna` (the potential as an analytic function of `z`), `LeftAna` (`ana`), `LeftObs` (`obstruction`, `interior`, `bounded`).
- Step 6: `LeftGerm` (`taylor`), `LeftTail`, `LeftRep`, `LeftLong` (`long`).
- Step 7, upper bound: `LeftDuhamel`, `LeftSharp` (`wave_est`), `LeftSharpQuad` (`quad_est`), `LeftSharpCor` (`corner`), `LeftSharpMean`, `LeftSmall` (`mean_small`), `LeftShortUp` (`upper`).
- Step 7, lower bound: `LeftTrial` (`trial_low`), `LeftSmooth` (`sol_smooth`), `LeftTrialZero` (`low_zero`), `LeftHomog` (the homogeneous solution), `LeftCut` (the cutoff), `LeftLog` (`low_pos`, `short`).
