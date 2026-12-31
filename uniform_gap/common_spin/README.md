# Growth with the Common Spin

Draft of 31 December 2026, 59 pages: [`common_spin.pdf`](common_spin.pdf), source [`common_spin.tex`](common_spin.tex). No independent expert has read it. All its theorems are proved in Lean 4. [Proved in Lean](../concordance.md#proved-in-lean) has the list.

It puts together three drafts: [*The Three-Spin Limit of the Five-Valent Volume Operator*](../chirality/README.md), [*The Sharp Slope on Every Fixed-Difference Ray*](../slope/README.md) and [*The Cost of Lower Degrees in the Five-Spin Problem*](../layers/README.md). [Old and new numbers](../concordance.md) says where each statement went.

Let T be the equal-weight operator, J the common spin, and A ≤ B ≤ C ≤ D the four outer spins. Write q for the modulus of a nonzero eigenvalue of 8T.

- **Zeros (Proposition 2.2).** Let J and one outer spin grow with their difference fixed. Then T/J becomes an operator U on a weight space of the other three spins. The finite operator has exactly as many zero modes as its limit once J is large enough, so no nonzero level disappears.
- **The sharp bound (Theorem 1.1).** Every nonzero level of U has modulus at least √((5 − 3√2)/2), for every triple of spins. Equality holds only at the spins ½, 1, 1.
- **Five finite spins (Theorem 1.2).** If J ≥ 1000 C and D ≥ 100 A², then q > 4√(10 − 6√2) J.
- **Growth (Theorem 1.3).** Let A < B < C be all integers or all half-odd, and fix the gap m = C − B. If J is an integer, or if J + D ≥ A + B + C, then q ≥ c J B^(1/4), where c > 0 depends only on m. The proof gives no value for c.
- **The cost of an extension (Theorems 1.4 and 1.5).** All of this rests on one problem about polynomials. With one total degree the cost has a logarithm. With L degrees of the same parity the logarithm is divided by L. With all of them it is gone, and the cost tends to a constant, which for m = 1 is between 2.471 and 2.485 (Proposition 19.1). A single linear extension respects every degree cutoff.
- **The next term and an arithmetic spectrum (Section 20 and Appendix B).** The scalar triple product of the three spins gives the next term. When U is invertible, a matrix pencil belonging to T is singular exactly at an explicit list of numbers with spacing one.

**Open.** The growth when the gap m also grows, and for the half-odd J that Theorem 1.3 leaves out. The lower bound 4√(10 − 6√2) J for all five spins. [*The Square-Root Law*](../square_root_law/README.md) has the exact order when the outer spins stay close together and J is comparable to √B.

The paper uses Sections 2 and 3 of *A Uniform Volume Gap at Equal Weights*, which is also a draft.

## The programs

The programs are in the folders of the three drafts. Three of them prove something here. The others are checks, and the guides there describe them.

| Program | What it proves | Where |
|---|---|---|
| [`slope/certificate.py`](../slope/certificate.py) | The two inequalities behind the extension theorem, in interval arithmetic. | Section 10 |
| [`slope/small.py`](../slope/small.py) | 11,270 small triples, in exact arithmetic. | Section 5.4 |
| [`layers/disk.py`](../layers/disk.py) | The bounds 2.471 and 2.485. | Proposition 19.1 |

The source uses the etch-and-sketch style files and LuaLaTeX.
