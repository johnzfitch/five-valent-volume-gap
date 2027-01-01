# The three theorems of `Main.lean`: the structure of the proof

All three theorems are proved.

Coordinates: `r = R/2`, `κ(ζ) = R/2 + iζ/R`, `ω = y + it`, `ξ = e^{-ω}`; equation `f'' = (z²/4 + a(ξ)) f` with a real power series `a = pa E`; `V(y,t) = 4 Im a(e^{-(y+it)})`.

| Step | Content | File | State |
|---|---|---|---|
| A | series `e^{-zω/2} ∑ c_j ξ^j`, coefficients holomorphic in the energy, bounds | WaveCoeff, WaveSeries, WaveEnd | done |
| A' | lift of the phase factor to an analytic `θ`; `e^{2iθ(0)} = -1` if free, `1` if not | WaveLift, WavePhase | done |
| B1 | Cauchy estimates for `Re h(σ)/σ` with a parameter (`Cauchy.master`) | WaveCauchy | done |
| B2 | the function `x` (`H.HH`), all derivatives, bounds against `a = 0` | WaveProd, WaveH | done |
| B3 | `Re x(0) = 0`; needs `ρ0 = 0` for a free frequency (terminating hypergeometric series) | WaveUL, WaveIdent, WaveFree, WaveGate | done |
| B4 | the family `F = (K(y,-t)-K(y,t))/2`, `G = (K(y,t)+K(y,-t))/2`, times `√(2/π)`, `K(σ) = Re x(σ)/σ`; equation, `norm`, reflection, purity | WaveFam, WaveSmooth, WaveFun, WaveEst, WaveGood | done |
| C | graph conditions for `σ > 0`, left end and right end; reflection `K(-σ;y,t) = e^{2iθ0} K(σ;y,-t)` (`CutW.cut_ne`) | WaveSol, WaveLocF, WaveLocG, WaveCorner, WaveLeftA-C, WaveTailA-B, WaveRightA-C, WaveCut | done |
| D | Green identity, `L²` continuity in `σ`, graph conditions at `σ = 0`; **`exists_waves` is proved** | WaveGram, WaveBand, WavePair, WaveClose, WaveExists | done |
| E | uniqueness: a pair solution with `sobolev = O(e^{-y})` at an energy `σ ≠ 0` vanishes; hence every wave family is `±` the constructed one (`Same.same`) | WaveReg, WaveWallA-B, WaveSlice, WaveUniq, WaveSame | done |
| F | **`overlaps`** | WaveOvA-D, WaveOverlap | done |
| G | **`wave_at_zero`**: purity from the reflection, deficit `= -R θ'(0)` by the digamma function, the mixed term `∫ G Z` tends to zero | WaveDigamma, WaveDeficit, WaveModeA-B, WaveZero | done |

Details.
* B3. For `R = 2j0`: `ee_j(0) = 0` for `j < j0`, `ee_{j0}(0) = iρ0` with `ρ0` real, `ee_{j0+l}(0) = iρ0 cc_l(r)`; so `x(0) = e^{iθ0} iρ0 e^{-ry}|φ|²`. Not free: `e^{iθ0}` real. Free: `ρ0 = 0`,
  because the explicit solution with `z = -r` is a terminating series; if `e^{-zω/2} ψ(e^{-ω})` solves the equation then `j(j+z) ψ_j = ∑ a_i ψ_{j-i}`.
* C. Up to a real factor `K = Im (f conj g)` with `f, g` normalised at the singular end, as in `PhaseRule.LinearTest`; there only the tail estimate needs `c > 0`.
  Left: tail-free copy, membership in the strip graph for bounded support (`Corn.mem_local`, valid for every `c`). Right: sector argument for `y → -∞` (`PhaseRule/Infinity*.lean`).
* D. `⟨χU_σ,χU_τ⟩ (σ-τ) =` boundary terms; the defect `‖χU_σ‖² - D(σ,σ)` vanishes off a countable set (separability of `L²`), then everywhere.
* E. A smooth pair solution `(F, G)`: testing the cutoffs with `η(y) a(t)` gives `F_y(y,0) = 0`, and `F_y(y,π) = 0` (integral spin) or `G_y(y,π) = 0`. Then `F_y = ½∫_0^t (σG - VF)`,
  and `d/dy ∫_0^π (F² + G²) = O(e^{-y}) ∫ (F² + G²)`: the terms with `σ` cancel by parts. A solution that tends to zero is zero.
* F. For `σ ≠ τ`: `(σ-τ) ∫ χ_Y² U·U' = ∫ 2χ_Yχ_Y' bdry` (`Pair.Cutd.pair`), the same for the free waves on `y > 0`, and the difference of the boundary terms is `O(e^{-Y/2} |σ-τ|)`; `σ = τ` by `Close.seq`.
