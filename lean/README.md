# Lean proofs for the volume-gap papers

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the papers in this repository. They were
written by Anthropic's Claude, through Claude Code, in December 2026.

| Library | Paper | What is proved |
|---|---|---|
| `VolumeGap` | *The Volume Gap at Five-Valent Vertices* | the normal form, the four-valent law, the gap for one triple product, the theorem that the gap closes, the equal-weight theorems and Sections 7 to 11, for the operator on invariant vectors. Case (h) of Theorem 6.1, for all spins at most 19 and a common spin of at least 3, takes the computation of the paper as a named hypothesis |
| `UniformGap` | *A Uniform Volume Gap at Equal Weights* | all results |
| `SharpHalfGap` | *The Sharp Five-Valent Gap at Common Spin One Half* | all theorems, with the finite check |
| `ThreeSpin` | *The Three-Spin Limit of the Five-Valent Volume Operator* | all theorems, with the finite computation |
| `SharpSlope` | *The Sharp Slope on Every Fixed-Difference Ray* | all theorems, with the check of the small triples |
| `LowerDegrees` | *The Cost of Lower Degrees in the Five-Spin Problem* | all theorems |
| `SquareRootGrowth` | *Square-root growth in the five-spin crossover* and its supplement on bounded diameter | all theorems, with the number `3.137237` |

- [`COVERAGE.md`](COVERAGE.md) goes through the papers statement by statement. It names the Lean theorem, the hypotheses that are
  left, the lemmas that the Lean proofs replace by others, and the claims that are not formalized.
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
