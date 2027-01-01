# `standing_waves_resolve` (Theorem 1.1) and `remaining_cylinder` (Theorem 8.1): the proofs

Notation: `Ω (F, G) = (H* G, H F)`, `S (F, G) = (H* G, -H F)` (skew, `S² = -Ω²`), `R = 2r`, `W c = ∑_R ∫ U^R_σ c_R(σ) dσ / (πR)` (the synthesis), `T = W*`. At `y = ∞` both `H` and `H*` are `2 ∂_y ∂_t`.

## Ways to prove completeness

| Way | What it needs | Verdict |
|---|---|---|
| Paper: outgoing amplitudes of the resolvent | complex energies, an evolution in `ℓ²(r)` with bounds uniform in `r`, compactness at the physical end, convergence of Poisson integrals | long |
| Box `y < Y`, compact resolvent, `Y → ∞` | the eigenvectors of the box are not single waves (all channels are coupled), so a second limit argument | long |
| Green function and Stone's formula | as the paper | long |
| Generalised eigenfunctions | a Hilbert-Schmidt rigging; `∑ 1/r` diverges | does not work directly |
| **Exact movers (Enss)** | the free operator `S₀` moves the pairs `a(y)(sin (Rt/2), ± cos (Rt/2))` rigidly with the speeds `± R`, `R ≥ 1` | chosen |

## The argument by exact movers

Let `N = {u : T u = 0, u ⟂ ker Ω}`. It is invariant under `(1 + Ω²)⁻¹` and `Ω`, and under `(F, G) ↦ (F, -G)` because `U_{-σ} = ± (F_σ, -G_σ)`. To show: `N = 0`.

1. **Chains.** By the functional calculus of `A = (1 + Ω²)⁻¹` the vectors `u = u₀` that have a chain `u_k ∈ N`, `k ∈ ℤ`, `S u_k = u_{k+1}`, `‖u_k‖ ≤ D b^|k|` are dense in `N`. For such `u` the series
   `z_k(s) = ∑ s^j u_{k+j} / j!` gives `z_k' = z_{k+1} = S z_k`, `‖z_k(s)‖ = ‖u_k‖`, `z_k(s) ∈ N`.
2. **Far away the packets are everything.** If `g` is a mover of one frequency with a smooth compact profile, then `‖T g_s‖ → ‖g‖` for the translates `g_s`, so `⟨z, g_s⟩ → 0` uniformly for `z ∈ N`, `‖z‖ ≤ 1`
   (Plancherel in `σ/R` and Riemann-Lebesgue for the reflected part).
3. **Duhamel.** For `g = g₊` a finite sum of right movers with support in `y > n'`: `d/ds ⟨z(s), g_s⟩ = -⟨z(s), V̂ g_s⟩`, `V̂ (F, G) = (V G, -V F)`. With 2, `|⟨z(0), g⟩| ≤ ∫₀^∞ |⟨z(s), V̂ g_s⟩| ds`.
   The support of `g_s` lies in `y > n' + s`. Left movers: `s → -∞`.
4. **Means.** The mean `(0, q₀)` does not move. But `u_k = S u_{k-1}`, so its mean is `-[V F_{k-1}, g₀]`, which contains only the part of `u_{k-1}` without mean.
5. **Closing.** Let `n' < n ≤ ∞`, and let all `z_k(s)` vanish on `y > n`. Put `κ = ∫_{n'}^n sup_{y' ≥ y} |V| dy`, `w = sup_{y ≥ n'} |V|`. If `‖1_{y>n'} z_k(s)‖ ≤ D b^|k|` for all `k`, `s`, then by 3 and 4
   `‖1_{y>n'} z_k(s)‖ ≤ 2κ (1 + w b) D b^|k|`. For `2κ (1 + w b) ≤ 1/2` all these norms are zero. The first step is `n = ∞`, `n'` large; then finitely many short steps reach every `n'` inside the radial domain, since
   `V` is bounded on `y ≥ n'`. So `u = 0`.

No compactness, no estimate at the physical end, no complex energies.

## The other parts

* `W` on the bounded, compactly supported, finitely supported coefficients is an isometry: `‖W c‖²` on `y < Y` is a double integral of the two-energy integral, `OvC.ov_all` is uniform on compact energy sets, the kernel
  `sin (X(σ-τ)) / (σ-τ)` is a truncated Plancherel integral, the rest vanishes by Riemann-Lebesgue. `W` extends to `Spec E`, `T = W*`, `T T* = 1`.
* `T h` on bands: Fubini. Inversion formula: the definition of `W`.
* `Ω W c = W (σ c)`: cut waves, integration in `σ` against the annihilator of the closed graph, a cutoff of width `n` with `χ' = O(1/n)`. So `T Ω = σ T`, and `ran W ⟂ ker Ω`.
* `Ω h = k ↔ T k = σ T h` off the kernel: `⇐` by truncation in `σ` and closedness.

## `remaining_cylinder` (Theorem 8.1): the route

Notation: `d = expo E`, `A = factor E`, `J h` is the lift of `h(y - Y) / √π`, `G₀` is the zero-energy wave of the frequency `d` (`R = 2d`, not free),
`κ(y) = ∫_{x > y - Y} e^{-dx} h(x) dx`, `β = ± A / (2 d √2)`. The form is `⟨h, B_Y h⟩ = dist(J h, zero modes)²`.

1. **Qualitative part.** `B_Y = J* (1 - P) J`, `P` the projection to the zero modes. Norm below one and `means = univ` follow from compactness and from the injectivity of `h ↦ P J h` (`RemainAbs`).
2. **The main vector.** `J h - β e^{-dY} κ G₀` solves the adjoint equation with a source `O(e^{-(d + 3/4) y})` (`RemainPot`, `RemainSource`), and `κ G₀` is orthogonal to the zero modes up to `O(e^{-Y/2})`,
   by `∂_σ F` at `σ = 0` (`RemainOrth`). So `dist(J h, zero modes) = |β| e^{-dY} ‖κ G₀‖` up to a smaller error, if the vector `J h - β e^{-dY} κ G₀` is near the zero modes. This last statement is `Edge`.
3. **The square norm.** `‖κ G₀‖²` is the form of `K_Y` up to a small error, by the mass formula with the deficit of paper 19 (`RemainForm`, `RemainMass`).
4. **Norms.** `K_Y` is a rank one operator of size `Y` plus a bounded operator, so the limit of `‖B_Y‖` follows with the exact constant (`RemainRank`, `RemainLimit`, `RemainNorm`). `RemainEnd` assembles 1 to 4.
5. **Left end.** `H F = G` has a solution with `F = O(√(1 + y) ‖G‖)`; this gives `Edge` and the compactness (`RemainLeft`, `RemainEnd`).
6. **Right end.** The radial domain is the whole line and the zero modes are explicit (`PrescribedMean`, `ZZ`), so `Edge` is proved by an explicit zero mode with the mean `J h`:
   * the solutions `P l g` for all `l` at once, `∂_v P l = P (l+1) + (σu/2) P l`, with a Hardy step (`RemainTower`);
   * a source for `s ≥ s₂` with the exact mean, by a Volterra equation (`RemainVolt`); for `s < s₂` a change to a square integrable zero mode (`RemainLow`);
   * the evolution from `s = ∞` with a Gronwall estimate (`RemainEvo`), the solutions with a given mean (`RemainComp`, `RemainFine`, `RemainDiff`, `RemainSmall`);
   * the comparison: a function `G`, the limit of zero modes, such that `J h + Λ G - z` is small for a zero mode `z`, `Λ = o e^{-dY} κ` (`RemainHat`, `RemainMaj`);
   * `o G + β G₀` is square integrable and is a zero mode; subtracting it gives `Edge` (`RemainEdge`). The constants cancel exactly at `y = ∞` (`RRight.cancel`);
   * the comparison also gives `dist(J h, zero modes) = O(e^{-Y/2}) ‖h‖`, so the far part of the operator is small; the near part is compact by the interior theorem (`RemainRight`).
   `RemainFinal` takes the weak equation of `G₀` from the cut waves.

The proof of the paper computes `B_Y` with the transform of Theorem 1.1 (all energies, one channel). Here the distance is compared with explicit vectors at zero energy, and the statement of Theorem 1.1 is not used, only some lemmas from its proof (`TransformWave`, `TransformEig`, `TransformTest`). The statement is the same.

## Files

* Theorem 1.1: `Transform{Calc, Chain, Omega, Orbit, Basis, Test, Vec, Mover, Sum, Dual, Step, Close, Four, Half, Unif, Wave, Ker, Iso, Nice, Syn, Eig, Inj, Op, Inv, Osc, Far, Main}.lean`.
* Theorem 8.1, both ends: `Remain{Kernel, Rank, Limit, Norm, Form, Pot, Zero, Prof, Cut, Orth, Source, Mass, Abs, Left, End}.lean`.
* Theorem 8.1, right end: `Remain{Tower, Low, Volt, Evo, Comp, Fine, Diff, Small, Hat, Maj, Right, Edge, Final}.lean`.
