# The Volume Gap at Five-Valent Vertices in Lean

Machine-checked proofs, in Lean 4.35.0 with Mathlib v4.35.0, for the paper *The Volume Gap at Five-Valent Vertices*
(`lqg_volume_gap.tex` at the top of this repository).

This library is a beginning. It has the matrix level of the paper: explicit real symmetric matrices and their nonzero
eigenvalues. Proved are the tools for spectral gaps, the sharp four-valent law (Theorem 3.1), the gap for one triple
product (Theorem 5.4, which is Theorem 1.3), and the recoupling grid as a matrix with one of its identities. That these matrices are the
operators of the paper in a recoupling basis is not proved. `CORRESPONDENCE.md` prints the Lean statements next to the
paper's statements.

## Statements

The numbers are those of the PDF.

| Paper | Lean | File |
|---|---|---|
| The smallest nonzero eigenvalue modulus `q_min` | `GapAtLeast`, `qmin`, `qmin_isLeast`, `gapAtLeast_iff_le_qmin`; for chains it is the smallest positive eigenvalue: `qmin_isLeast_pos` | `Basic.lean` |
| Not numbered: a lower bound from one colour class, an upper bound from a test vector | `gap_of_class`; `exists_eigenvalue_of_test_vector`, `qmin_le_of_test_vector` | `Basic.lean` |
| **Theorem 3.1**, sharp four-valent law, and its equality case, for the matrix (4) | `four_valent_law`, `four_valent_law_eq_iff` | `FourValent.lean` |
| Definition 3.1 and equation (5), the Stark matrix | `starkSq`, `stark` | `FourValent.lean` |
| Lemma 3.2, only that for an even number of sites every eigenvalue has modulus at least `1` | `stark_sum_sq_le` | `FourValent.lean` |
| **Lemma 3.3**, factorisation | `Sorted4.fourSq_eq` | `FourValent.lean` |
| **Lemma 3.4**, site scaling | `jacobi_site_scaling`, `site_scaling`, `site_scaling_qmin` | `Basic.lean` |
| **Lemma 3.5**, the multiplier | `Sorted4.multiplier_F`, `Sorted4.multiplier_F_eq_iff`, `Sorted4.multiplier_logConcave`, `Sorted4.multiplier_unimodal`, `Sorted4.multiplier_C0`, `Sorted4.multiplier_C2`, `Sorted4.multiplier_C3` | `FourValent.lean` |
| **Proposition 4.4**, the grid: the matrix, as a definition; it is symmetric, nonnegative and bipartite | `gridMatrix`, `gridMatrix_isHermitian`, `gridMatrix_nonneg`, `gridMatrix_eq_zero_of_colour`, `hasEigenvalue_gridMatrix_iff` | `Grid.lean` |
| Equation (7) | `gridP_eq`, `gridP_eq'` | `Grid.lean` |
| Lemma 5.1, only the first claim, that an even chain is invertible | `injective_jacobi_even` | `Basic.lean` |
| **Theorem 5.4** = Theorem 1.3, one triple product, and its equality case, on the blocks | `one_product_gap`, `one_product_gap_eq_iff` | `FourValent.lean` |
| Lemma 6.3, scaling with kernels, in the form for eigenvalues | `GapAtLeast.scale` | `Basic.lean` |
| Proposition 6.13, only the identity, and Lemma F.1, only the second part | `zBlock_gram_sub` | `Grid.lean` |

## Where the formal statement differs from the paper

- **The matrices.** `fourMatrix` is the zero-diagonal Jacobi matrix with the links (4), and `gridMatrix` is the matrix of Proposition 4.4. That
  they are `J₁·(J₂×J₃)` and `iA_{α,β}` in a recoupling basis follows in the paper from the Wigner-Eckart theorem and the 6j
  symbols. It is not proved here.
- **Theorem 5.4.** The operator commutes with `J₁ + J₂ + J₃`. The Lean theorem is about its blocks (`IsTripleBlock`), each of which is `8` times
  a four-valent matrix. The splitting of the invariant space into these blocks is not proved.
- **Theorem 3.1** is proved with an explicit certificate and does not use the Stark spectrum of Lemma 3.2.
- **Sites** are numbered from `0`; the paper numbers them from `1`. In `Grid.lean` all spins are doubled.
- **Proposition 6.13.** The identity holds for a column diagonal other than the wall `d = -s`.

## Not formalized

- The operators on spaces of invariant vectors, Theorem 1.1 (normal form), and Lemmas 4.1 and 4.3 and Propositions 4.2 and 4.5.
- Lemma 3.2 in full (the Stark spectrum), Lemma 5.1 beyond its first claim, Proposition 5.2 and Theorem 5.3 (the gap closes; this is
  Theorem 1.2).
- Section 6, except for the two rows above: among others Theorem 6.1, the gap at equal weights, and the zigzag structure of Proposition 6.13.
- Sections 7 to 11, among others Proposition 11.1, and the appendices, except for the second part of Lemma F.1.
- The computer-assisted parts of the paper.

## Trust

Every theorem in `CORRESPONDENCE.md` was checked with `#print axioms`. They depend only on
`propext`, `Classical.choice` and `Quot.sound`, the standard axioms of Lean and Mathlib. There is no
`sorry`, and no check is delegated to compiled code.
