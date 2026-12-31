# The Volume Gap at Five-Valent Vertices in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Volume Gap at Five-Valent Vertices*
(`lqg_volume_gap.tex` at the top of this repository).

The library covers the operator on invariant vectors, its normal form, the grid, and Sections 3 to 11 with the appendices.
[`../COVERAGE.md`](../COVERAGE.md) goes through the paper statement by statement and says what is proved, with which hypotheses, and which
lemmas are replaced by others. `CORRESPONDENCE.md` prints the Lean statements. [`../FINDINGS.md`](../FINDINGS.md) lists the places where
the text needs a correction or a further condition.

No theorem of the paper has a hypothesis left. The finite computation for case (h) of Theorem 6.1, all spins at most `19`, runs in the kernel
(`SmallRangeKernel1.lean` to `SmallRangeKernel83.lean`) and is the longest part of the build.

## Where to begin

| Subject | Lean | File |
|---|---|---|
| Spectral gaps of matrices: `GapAtLeast M g`, `qmin M` | `gapAtLeast_iff_le_qmin`, `qmin_isLeast` | `Basic.lean` |
| The volume operator on spin spaces and its invariant vectors | `volumeQ`, `invariantSpace` | `Operator.lean` |
| Theorem 1.1, the normal form | `normal_form` | `NormalForm.lean` |
| Proposition 4.4, the grid as a matrix, and as the operator in a recoupling basis | `gridMatrix`, `operator_eq_grid` | `Grid.lean`, `OperatorGrid.lean` |
| Theorems 3.1, 5.3 and 5.4 for the operator | `four_valent_operator`, `closing_operator`, `one_product_operator` | `VertexLaws.lean` |
| Theorems 6.1, 6.14, 6.15, 7.3, equal weights | `equal_weight_gap`, `equal_weight_gap_small`, `three_halves_gap`, `spin_two_gap`, `bounded_legs_gap` | `EqualWeights.lean` |
| Theorem 8.1, six edges | `six_vertex` | `ValenceSix.lean` |

## Conventions

- Spins are doubled: `S = 2j₁` and `a = 2j` are natural numbers.
- `gridMatrix 2 2` is `8T` in a recoupling basis, so its eigenvalues are the values `q` of the paper.
- Sites are numbered from `0`; the paper numbers them from `1`.
- Theorem 3.1 has an explicit certificate and does not use the Stark spectrum of Lemma 3.2, which is proved separately.

## Trust

`Axioms.lean`, in the folder above, checks that every theorem depends only on `propext`, `Classical.choice` and `Quot.sound`, the standard
axioms of Lean and Mathlib. There is no `sorry`, and no check is delegated to compiled code.
