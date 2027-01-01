# Lean proofs for the volume-gap papers

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the papers in this repository. They were
written by Anthropic's Claude, through Claude Code, in December 2026.

| Library | Paper | What is proved |
|---|---|---|
| `VolumeGap` | *The Volume Gap at Five-Valent Vertices* | the normal form, the four-valent law, the gap for one triple product, the theorem that the gap closes, the equal-weight theorems and Sections 7 to 11, for the operator on invariant vectors |
| `UniformGap` | *A Uniform Volume Gap at Equal Weights* | all results |
| `SharpHalfGap` | *The Sharp Five-Valent Gap at Common Spin One Half* | all theorems, with the finite check |
| `ThreeSpin` | *The Three-Spin Limit of the Five-Valent Volume Operator* | all theorems, with the finite computation |
| `SharpSlope` | *The Sharp Slope on Every Fixed-Difference Ray* | all theorems, with the check of the small triples |
| `LowerDegrees` | *The Cost of Lower Degrees in the Five-Spin Problem* | all theorems |
| `SquareRootGrowth` | *Square-root growth in the five-spin crossover* and its supplement on bounded diameter | all theorems, with the number `3.137237` |
| `HalfStrip` | *The Spectrum on the Half-Strip* | all theorems, with the bound `3.09` |
| `AngularModes` | *Which Angular Modes Reach the Far End?* | all theorems |
| `HarmonicGap` | *Harmonic Numbers in the Five-Spin Gap* | all theorems |
| `FixedDifferences` | *Four Outer Spins at Fixed Differences* | all theorems |
| `FreeEnd` | *Which End Is Free?* | all theorems |
| `ThreeHarmonic` | *Three Harmonic Numbers* | all theorems |
| `PhaseRule` | *One Equation for the Five-Spin Strip* | the phase rule, the linear test and the corollary on integral common spin |
| `Separation` | *Completeness of Separation* | each singular space is spanned by products; global analytic branches, one for each record |
| `LevelCrossing` | *A Crossing at the Bottom of the Strip* | all theorems, with the crossing to 14 digits |
| `HearingSpins` | *Hearing the Four Outer Spins* | all theorems |
| `SixCoefficients` | *Six Coefficients of One Level* | all theorems, with the irrationality of `ζ(3)` |
| `ZeroWaves` | *Which Wave at Zero?* | all theorems |
| `WaveTransform` | *All the Waves of One End* | all theorems, with the wave transform |
| `TwoReflections` | *Two Reflections at Fixed Common Spin* | all theorems, with the wave of each fixed level |
| `ThreePairings` | *The Three Pairings on One State* | all theorems |
| `PrescribedMean` | *Prescribing the Mean up to the Boundary* | all theorems |
| `ConservedQuantity` | *The Other Conserved Quantity* | all theorems, with the correction to the mean |
| `PairingMeasurements` | *What the Three Pairings Measure* | the three theorems of the introduction and the joint law; the general correction to the mean (Theorem 9.1) is not formalized |
| `Papers` | the thirteen current papers with Lean proofs, one file each | the theorems and corollaries under the numbers of the current papers, each closed by the theorem above that proves it |

- [`COVERAGE.md`](COVERAGE.md) goes through the papers statement by statement. It names the Lean theorem, the lemmas that
  the Lean proofs replace by others, and the claims that are not formalized. No theorem takes a computation as a hypothesis.
- Papers 4 to 20 of [`PLAN.md`](PLAN.md) were formalized from drafts that are now in [`uniform_gap/archive/`](../uniform_gap/archive/README.md). Five current papers
  replace them, with other numbers. [`uniform_gap/statements.md`](../uniform_gap/statements.md) lists every statement of the current papers with its Lean name.
- [`Papers/`](Papers) is the place to start if you have a current paper in hand. `Papers/OnePhase.lean`, for example, states the theorems and
  corollaries of *One Phase for the Low Levels* with their present numbers.
- `CORRESPONDENCE.md` in each library prints the Lean statements row by row. `generators/correspondence.py` writes these files from the
  sources.
- [`generators/`](generators/README.md) has the programs that wrote the tables which the kernel checks. No proof depends on them.
- [`FINDINGS.md`](FINDINGS.md) lists the errors and unclear points that the formalization found in the papers, and the passages that the Lean proofs do not follow.
- [`PLAN.md`](PLAN.md) has the working rules.

## Checking the proofs

Install [elan](https://github.com/leanprover/elan), which fetches the Lean version named in `lean-toolchain`. Then, in this folder:

```sh
lake exe cache get          # downloads the compiled Mathlib
lake build                  # checks every proof
lake env lean Axioms.lean   # fails if a theorem uses more than Lean's three standard axioms
```

The largest file with a finite computation needed 7.3 GB of memory. If the computer runs short of memory, let `lake` check fewer files
at a time, for example with `LEAN_NUM_THREADS=3 lake build`.

There is no `sorry` in a finished file, and no check is delegated to compiled code: the finite computations run in Lean's kernel, which takes
most of the build time.

## License

MIT, like the other code in this repository. See [`LICENSE`](../LICENSE).
