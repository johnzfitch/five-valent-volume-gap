# Formalization plan and working rules

Working record, started 30 December 2026. It says what is being formalized, in which file, and by which rules. The results that are
finished are listed in the `README.md` and `CORRESPONDENCE.md` of each library, not here.

## Papers and libraries

| # | Paper | TeX source | Library |
|---|---|---|---|
| 1 | The Volume Gap at Five-Valent Vertices | `../sec*.tex`, `../app*.tex` | `VolumeGap` |
| 2 | A Uniform Volume Gap at Equal Weights | `../uniform_gap/house_style/*.tex` | `UniformGap` |
| 3 | The Sharp Five-Valent Gap at Common Spin One Half | `../uniform_gap/sharp/sharp.tex` | `SharpHalfGap` |
| 4 | The Three-Spin Limit of the Five-Valent Volume Operator | `../uniform_gap/archive/chirality.tex` | `ThreeSpin` |
| 5 | The Sharp Slope on Every Fixed-Difference Ray | `../uniform_gap/archive/slope.tex` | `SharpSlope` |
| 6 | The Cost of Lower Degrees in the Five-Spin Problem | `../uniform_gap/archive/layers.tex` | `LowerDegrees` |
| 7 | Square-root growth in the five-spin crossover (assumed to be the seventh) | `../uniform_gap/archive/growth.tex`, `../uniform_gap/archive/diameter.tex` | `SquareRootGrowth` |

Papers 1 to 7 are finished. The table names the published files. Papers 4 to 7 were formalized from slightly earlier texts with the same numbered statements; `FINDINGS.md` says where those are.
Nothing outside `lean/` is edited.

## Papers 8 to 25: numbers 3 to 20 of the list in `papers/lean/ROADMAP.md`

Started 31 December 2026. The statements are frozen against the drafts at commit `d31697e`. Thirteen of them are
now in `../uniform_gap/archive/`, unchanged and with the same file names, together with the drafts of papers 4 to 7. Five current papers replace
these drafts, with other numbers. `../uniform_gap/concordance.md` has the old and the new numbers, and `../uniform_gap/statements.md` the state
of every current statement.

| # | List | Paper | TeX source | Library |
|---|---|---|---|---|
| 8 | 3 | The Spectrum on the Half-Strip | `../uniform_gap/archive/strip.tex` | `HalfStrip` |
| 9 | 4 | Which Angular Modes Reach the Far End? | `../uniform_gap/archive/modes.tex` | `AngularModes` |
| 10 | 5 | Harmonic Numbers in the Five-Spin Gap | `../uniform_gap/archive/harmonic.tex` | `HarmonicGap` |
| 11 | 6 | Four Outer Spins at Fixed Differences | `../uniform_gap/archive/patterns.tex` | `FixedDifferences` |
| 12 | 7 | Which End Is Free? | `../uniform_gap/archive/ends.tex` | `FreeEnd` |
| 13 | 8 | Three Harmonic Numbers | `../uniform_gap/archive/three.tex` | `ThreeHarmonic` |
| 14 | 9 | One Equation for the Five-Spin Strip | `../uniform_gap/archive/phase.tex` | `PhaseRule` |
| 15 | 10 | Completeness of Separation | `../uniform_gap/archive/complete.tex` | `Separation` |
| 16 | 11 | A Crossing at the Bottom of the Strip | `../uniform_gap/archive/crossing.tex` | `LevelCrossing` |
| 17 | 12 | Hearing the Four Outer Spins | `../uniform_gap/archive/inverse.tex` | `HearingSpins` |
| 18 | 13 | Six Coefficients of One Level | `../uniform_gap/archive/six.tex` | `SixCoefficients` |
| 19 | 14 | Which Wave at Zero? | `../uniform_gap/archive/masses.tex` | `ZeroWaves` |
| 20 | 15 | All the Waves of One End | `../uniform_gap/archive/transform.tex` | `WaveTransform` |
| 21 | 16 | Two Reflections at Fixed Common Spin | `../uniform_gap/growth/patterns/every-common-spin/reflections.tex` | `TwoReflections` |
| 22 | 17 | The Three Pairings on One State | `../uniform_gap/growth/patterns/three-pairings/pairings.tex` | `ThreePairings` |
| 23 | 18 | Prescribing the Mean up to the Boundary | `../uniform_gap/growth/patterns/boundary/boundary.tex` | `PrescribedMean` |
| 24 | 19 | The Other Conserved Quantity | `../uniform_gap/growth/patterns/conserved/conserved.tex` | `ConservedQuantity` |
| 25 | 20 | What the Three Pairings Measure | `../uniform_gap/growth/patterns/digammas/digammas.tex` | `PairingMeasurements` |

**Order.** First the shared definitions: the operator on the half-strip with its core, closure and singular values (`HalfStrip/Defs.lean`), and functions of
a pair spin (`ConservedQuantity/Defs.lean`). At the same time the parts that need no strip: Theorems 1.1, 1.2 and Propositions 2.1, 4.1 of 24, Lemma 3.1 of 22,
Lemma 4.1 of 18, Appendix A of 21, Theorem 6.1 of 19, the finite rank in Section 3 of 23, Section 5 of 14, Sections 3 to 5 of 10, Lemma 4.1 of 11, and
the number 3.0891403505 of 8. Then the limit theorem of 8 and 11, and after it the papers on small `c`.

**What Mathlib v4.35.0 does not have:** the spectral theorem for unbounded self-adjoint operators (needed by 20 and 23), min-max for compact operators, Kummer's
connection formula (14 to 17), the irrationality of ζ(3) (18 and 22). Each is proved here or the theorem that needs it stays open in `COVERAGE.md`. None becomes
an axiom or a hypothesis that is not named. A theorem that takes a result of an earlier paper as a hypothesis is a lemma, not a proved row.

**Tests.** Every frozen statement is tested numerically against its definitions before anybody proves it, with the edge cases of its range.

## Rules

1. **No `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `Lean.ofReduceBool`** in finished files. Only
   `propext`, `Classical.choice`, `Quot.sound`. `decide +kernel` is allowed: it uses only the kernel.
2. **Statements are frozen.** A file with target statements was written by the lead against the TeX. The person or agent who proves them does not
   change a definition or a statement marked `FROZEN`, does not add a hypothesis to it, and does not hide one in a structure or a type class.
   If a statement is false or unprovable as written: stop, and report a counterexample or the exact obstruction.
   A hypothesis must be satisfiable, otherwise the theorem is empty. Spins are positive in the papers, but `gridMatrix` accepts the
   spin zero, where several bounds fail (`EqualWeightsZero.lean`): every statement and every finite computation about a gap names the
   positivity of its spins, and a numerical test must cover exactly the range that the statement covers, with its edges.
3. **Definitions are shared.** `VolumeGap/Basic`, `EvenChain`, `HalfChain`, `FourValent`, `Grid` are read-only.
4. **One owner for each file.** Nobody edits a file of somebody else.
5. **Small files.** At most about 600 lines and one minute of compile time; split otherwise. No `set_option maxHeartbeats` above 800000.
6. **Computer steps.** What the kernel can check is checked in the kernel. Otherwise the finite check is an explicit, named hypothesis of the
   theorem, and it is listed under "Not formalized". It is never an axiom.
7. **Findings.** An error or an unclear point in a paper is reported with the TeX line and, if possible, a counterexample.

## Checking

From `lean/`: `lake env lean VolumeGap/File.lean` checks one file (10 to 60 s) and prints nothing but `module system` warnings when it is
fine. To import an unfinished module of your own, write its `.olean`:
`lake env lean -o .lake/build/lib/lean/VolumeGap/File.olean VolumeGap/File.lean`. Only the lead runs `lake build` and `lake env lean Axioms.lean`.
Plain `lake env lean` does not apply the `leanOptions` of `lakefile.toml`, and a proof can depend on them. Add `-DrelaxedAutoImplicit=false -DmaxSynthPendingDepth=3 -Dpp.unicode.fun=true`
to get the same result as `lake build`.
Never run `lake update`, `lake exe cache get` or `lake clean`: `.lake/packages` is a junction to a Mathlib that other projects use.

## Conventions

- Spins are doubled natural numbers: `S = 2 j₁`, `a₂, …, a₅ = 2 j₂, …, 2 j₅`. Lattice labels are doubled integers.
- `8T` is `gridMatrix 2 2 S a₂ a₃ a₄ a₅`, `4T` is `gridMatrix 1 1 …`; the paper's `A_{α,β}` is `gridMatrix α β …`.
- "Every nonzero eigenvalue has modulus at least `g`" is `GapAtLeast M g`; `q_min` is `qmin M`.

## Rules for agents

- Check a file with `lake env lean <Lib>/File.lean` from `lean/` in the Bash tool and filter the `module system` warning. When a file of yours is
  finished, or another module of yours must import it, write its `.olean`: `lake env lean -o .lake/build/lib/lean/<Lib>/File.olean <Lib>/File.lean`.
  Missing `.olean` files of other people's modules: report it, or write them the same way from the unchanged source.
- Run one Lean process at a time; others share the machine. Give commands a timeout below 600 s.
- Do not run `lake build`, `lake update`, `lake clean`, `lake exe cache get`, or any git operation. Edit only your own files.
- Do not grep the whole Mathlib tree (slow drive); search a chosen subfolder of `.lake/packages/mathlib/Mathlib`, or use `exact?`, `#check`.
- `if_pos`/`if_neg` are deprecated here in favour of `ite_eq_left`/`ite_eq_right`; `add_apply` is ambiguous with `Matrix.add_apply`.
- Before proving an inequality, test it numerically in Python; find `nlinarith` certificates by computation, not by trial. State small lemmas about
  real variables without the ambient structures.
- Save finished lemmas in the files as you go, so that a successor can continue.
- A frozen statement that is false or unprovable: stop on it, report the counterexample or the exact obstruction. Never weaken it. If a step of the
  paper is wrong but the statement is true, repair the step and report it with the TeX line.
- No network services.
- Final report, at most 250 words: what is proved with no `sorry` of your own, with the `#print axioms` output of each frozen statement (say through
  which foreign file a `sorryAx` enters); helper modules and reusable lemmas; what is left, as exact Lean statements; errors or unclear points in
  the paper with the TeX line; compile times. Claim only what you checked.

### The current papers (31 December 2026)

`Papers/` states the theorems and corollaries of the thirteen current papers with Lean proofs under their present numbers, one file for each. Each statement is closed by
the theorem that proves it, so a changed statement in a library stops the build there. Three corollaries of the current papers say more than the drafts did. Their proofs are in
`ThreeHarmonic/Cubic.lean`, `FixedDifferences/Inverse.lean` and `HalfStrip/FamilyUpper.lean`.

### State of papers 8 to 25 (31 December 2026)

**Proved, axioms checked.** `ThreePairings/Overlap.lean` (Lemma 3.1), `TwoReflections/TwoColumns.lean` (Appendix A), `SixCoefficients/Moments.lean`
(Lemma 4.1), `ConservedQuantity/Main.lean` (nine theorems: Theorems 1.1, 1.2 and Propositions 2.1, 4.1 of paper 24), `ZeroWaves/Rational.lean` (Theorem 6.1 of
paper 19), `HarmonicGap/Profile.lean` (Sections 3 to 5 of paper 10, by another proof: a first-order system with an explicit flux instead of the Laplace transform
and the Hille-Hardy formula), `AngularModes/Example.lean` (the example of paper 9), `FreeEnd/RightWave*.lean` (Lemma 3.1 of paper 12 with its dual, `ENDS.md`), and for
paper 14 `PhaseRule/Phase.lean` (the phases), `Series.lean` (the coefficients of `₂F₁` and `₁F₁`), `Ode.lean`, `Infinity.lean` (Lemma 2.1 for the decaying solution).
In `HalfStrip`, for papers 8 and 11:

| Files | Content |
|---|---|
| `Abstract*` | closed graphs with a compact domain: singular lists, resolvents, min-max values and their convergence |
| `Sampling*` | Lemma 2.1: test functions sampled on the grids converge in graph norm |
| `Compact*` | Lemma 2.1: graph-bounded sequences on the grids have a subsequence that converges in `L²` to a pair of the domain |
| `Operator*` | closability, infinite rank, levels of the finite operators |
| `Local*` | Lemma 3.1 of paper 8: density on bounded strips for the half-step family, up to the corner |
| `Regular*` | density on bounded strips for all patterns, away from the corners |
| `BoundStates*` | an orthonormal family for the corner with two zero traces (`CORNER.md`) |
| `Corner*` | Lemma 3.1 of paper 11: the corner with two zero traces, for all `m` |
| `FreeCorner*` | the corner between a wall with a zero trace and a free wall |
| `Tail*` | Proposition 5.1 of paper 11 for integral common spin: density at infinity (`TAIL.md`) |
| `Number*` | a trial function for paper 8 with quotient below 3.09, in the kernel |
| `FamilyTest` | a `C²` trial function is in the domain |
| `FreeTail*` | density at infinity for a free wall (`FREETAIL.md`) |
| `Trials*`, `Family`, `Levels`, `Uniform*`, `Minimum*`, `Kernel`, `Main` | the theorems of paper 8 |
| `FixedDifferences/Main`, `Spins` | the theorems of paper 11, and the singular values as a function of the four outer spins |

**Papers 8 and 11 are finished.** `FreeTailOuter*` proves the last step (a rough boundary layer on a free wall) by duality and the Riesz theorem. The sketch in `FREETAIL.md` had
formulas for a rough kernel there; they are not needed.

**Papers 9 to 17: one chain.** Paper 12's Theorem 1.1 (`FreeEnd/Main.lean`) is the limit of `L σ_i` for every pattern. Paper 9's theorem is its case `m = 0`,
`dn = 1`. The plan is in `FreeEnd/ENDS.md`; the statements about the two ends are in `FreeEnd/Parts.lean`. Paper 14's phase rule gives the levels up to
`O(L^N e^{-L})`; together with paper 12 it implies the main theorems of papers 10 and 13, because `φ_r'(0)` contains the harmonic numbers. So 14 comes next, and
the masses of paper 10 (`HarmonicGap/Profile.lean`) are proved for their own sake. The plan for paper 14 is in `PhaseRule/PHASE.md`: the linear test (Proposition 2.2 and
Lemma 3.1), the ratio of the growing coefficients (Lemma 4.1) and the count. If one of these stays open, the theorems of 10 and 13 to 17 stay open and `COVERAGE.md` says so.
Watch the letter `k`: `λ = 2k` or `2k + 1` in paper 12, `k = a - b` (possibly half-odd) in paper 14, a shift index in paper 10.

**Papers 8 to 25 are finished.** What is left out is in `COVERAGE.md`; of paper 25 the largest part is Theorem 9.1
(the statement, the numbers and the missing lemma are at the end of `PairingMeasurements/STATE.md`). The proof of paper 12 has two bounds for the min-max values: the upper one by trial functions (`FreeEnd/Upper*`), the lower one by a
pointwise limit of the modes on the long rectangle, with dominated convergence (`FreeEnd/Lower*`). The two ends are in `LeftEnd*`, `RightWave*` and `RightMass*`, the nullity in `Nullity*`. Paper 14 is the linear test
(`PhaseRule/LinearTest*`), the ratio of the growing coefficients (`Connection*`) and the count (`Rule*`). Papers 10 and 13 follow from the phase rule and the slopes of the phase (`Slope*`, `Integral*`).

Papers 22, 24 and 25 use the wave of 21 (`TwoReflections/CountCluster.lean`). 23 was attempted without the transform of 20: a zero mode is determined by its values on a wall, and its mean is then a Volterra
operator of these values.

`FixedDifferences/Spins.lean` defines the singular values as a function of the four outer spins, in any pairing. The corollaries that compare spins use it.

Tested: all corollaries of 12 to 14 on the 120 patterns with doubled spins up to 7; the shapes of 17 on 6600 patterns; the exponential term of 17 by integrating the
ordinary equation; the coefficients of 18 against the phase, with exact rationals; the lists `𝒜`, `ℬ` against the order of `Q` in paper 14 and against the three-pairing rule; the nullity `|𝒜 ∩ ℬ|` on 284 grids; the phase rule against grids for six
patterns at `c = 0.2` and `0.12`; the ratio of the growing coefficients, by integrating the ordinary equation for six patterns at `c = 0.1` and `0.03`; the dimension and the monotone bounds of Proposition 9.1; `I_k = H_k` for `k = 1, 2, 4`.

Also tested: the codimension in 23 (exactly `n` eigenvalues of the defect tend to one, on 7 patterns); the rule of 21 on grids with `M` up to 40001; the substitution rule of 22 on exact states;
the constants `C`, `V` of 25; the deficits and the free lists of 19 against the phases (270 cases); the pattern, the length, the height and the slopes of the crossing in 16. Of 24: Theorems 1.3 and 1.4 on exact
states of seven patterns, the limits and the constant of Corollary 6.1. Of 22: the limits of the off-diagonal elements for three patterns. The box levels in
Theorem 1.2 of 25 were tested in one sector up to `L = 13`.

**Trap.** In a definition `∃ α > 0, … x ^ α …` elaborates `α` in ℕ. This made the first version of `InDomain` too strong (no function with the corner behaviour
`r^(1/2)` satisfied it) and the compactness statement false. It says `∃ α : ℝ, 0 < α ∧ …` now. In the same way `ContDiff ℝ ⊤` means analytic; smooth is `ContDiff ℝ ∞`.

**Trap.** In ℕ, `dn / 2 - 1 - j` is zero for `dn = 0`. So the first version of `IsSource.equation` (paper 19) was false for `m = 1`, `dn = 0`, a pattern that the
paper excludes (`m ≤ n` for integral `n`). It has this hypothesis now.

**Trap.** An `if … then … else …` inside an arithmetic expression has no expected type, so its literals are natural numbers: `13 / 2` became `6` in the first version of
`SixCoefficients.secondCorr_form`, which was false. Write the type at a literal of each branch. All frozen statements were scanned for divisions and subtractions in ℕ and ℤ.
