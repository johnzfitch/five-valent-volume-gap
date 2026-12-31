# Formalization plan and working rules

Working record, started 30 December 2026. It says what is being formalized, in which file, and by which rules. The results that are
finished are listed in the `README.md` and `CORRESPONDENCE.md` of each library, not here.

## Papers and libraries

| # | Paper | TeX source | Library |
|---|---|---|---|
| 1 | The Volume Gap at Five-Valent Vertices | `../sec*.tex`, `../app*.tex` | `VolumeGap` |
| 2 | A Uniform Volume Gap at Equal Weights | `../uniform_gap/house_style/*.tex` | `UniformGap` |
| 3 | The Sharp Five-Valent Gap at Common Spin One Half | `../uniform_gap/sharp/sharp.tex` | `SharpHalfGap` |
| 4 | The Three-Spin Limit of the Five-Valent Volume Operator | `../uniform_gap/chirality/chirality.tex` | `ThreeSpin` |
| 5 | The Sharp Slope on Every Fixed-Difference Ray | `../uniform_gap/slope/slope.tex` | `SharpSlope` |
| 6 | The Cost of Lower Degrees in the Five-Spin Problem | `../uniform_gap/layers/layers.tex` | `LowerDegrees` |
| 7 | Square-root growth in the five-spin crossover (assumed to be the seventh) | `../uniform_gap/growth/growth.tex`, `diameter.tex` | `SquareRootGrowth` |

The table names the published files. Papers 4 to 7 were formalized from slightly earlier texts with the same numbered statements; `FINDINGS.md` says where those are.
Nothing outside `lean/` is edited.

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
