# The Square-Root Law

Draft of 31 December 2026, 48 pages: [`square_root_law.pdf`](square_root_law.pdf), source [`square_root_law.tex`](square_root_law.tex). No independent expert has read it. Theorem 1.1 is proved in Lean 4, and so is Corollary 23.1 with lim sup in place of lim. The other results are not. [Proved in Lean](../concordance.md#proved-in-lean) has the list.

It puts together four drafts: [*Square-Root Growth on the Half-Step Family* and *The Crossover for Four Spins of Bounded Diameter*](../growth/README.md), [*The Spectrum on the Half-Strip*](../growth/strip/README.md) and [*Four Outer Spins at Fixed Differences*](../growth/patterns/README.md). [Old and new numbers](../concordance.md) says where each statement went.

Let T be the equal-weight operator, J the common spin, and B the second smallest of the four outer spins. Write q₁ ≤ q₂ ≤ … for the positive levels of 8T.

- **The law (Theorem 1.1).** Let the four outer spins differ by at most a fixed number, and let J/√B stay between two positive constants. Then q₁/J has exactly the order √B, and so has every fixed level. Only a bounded number of levels lie below a fixed multiple of B.
- **Limits of all low levels (Theorem 1.2).** Fix the differences of the outer spins, and let (J + ½)/√(2B + 1) tend to c > 0. Then every fixed level, divided by 2(2B + 1), has a limit. The limits are the singular values of a mixed derivative with an explicit potential on a half-strip. They do not depend on how the outer spins are paired.
- **The half-step family (Corollary 1.3).** For the outer spins j − ½, j, j, j and J near 2√j the limit of q₁/(J√j) is below 3.09.
- **Convergence in norm (Theorem 22.1).** The resolvents of the squared matrices converge in operator norm, and the number of zero modes is the same in the limit.
- **Upper bounds that converge (Section 23).** Finite variational problems give the limits from above, to any accuracy.

**Open.** Whether q₁/(J√B) has a positive lower bound over all five spins, and where it is least. A certified lower bound for the limit on the half-step family.

The paper uses Sections 2 and 3 of *A Uniform Volume Gap at Equal Weights*, which is also a draft. [*One Phase for the Low Levels*](../one_phase/README.md) computes the limits for small c.

## The programs

Only the bound 3.09 depends on a computation. [`growth/strip/verify.py`](../growth/strip/verify.py) proves it from the integers in [`trial.txt`](../growth/strip/trial.txt), in exact arithmetic, and [`growth/strip/moments.py`](../growth/strip/moments.py) proves it again by another method. The other programs are checks. The guides of the [first two drafts](../growth/README.md), the [third](../growth/strip/README.md) and the [fourth](../growth/patterns/README.md) describe them.

The source uses the etch-and-sketch style files and LuaLaTeX.
