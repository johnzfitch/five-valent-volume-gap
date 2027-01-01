# Hearing the Spins

Draft of 31 December 2026, 15 pages: [`hearing.pdf`](hearing.pdf), source [`hearing.tex`](hearing.tex) with the figure [`plot.tex`](plot.tex). No independent expert has read it. All its results are proved in Lean 4. These files are not public yet, and [the table](../statements.md#hearing-the-spins) says what they cover.

It replaces two drafts, which are in the [archive](../archive/README.md). [Old and new numbers](../concordance.md) says where each statement went.

It continues [*One Phase for the Low Levels*](../one_phase/README.md) and uses its notation: the levels σ₁ ≤ σ₂ ≤ … of the limiting strip for four outer spins with fixed differences, and the length L of the strip.

- **One level determines the spins (Theorem 1.1).** If a single level is known exactly for arbitrarily large L, the four outer spins are determined up to a common shift.
- **Six coefficients are enough (Theorem 1.2).** Take one level and expand a/σ − L in even powers of σ. The leading number a and the first six coefficients determine the four outer spins up to a common shift, and for integral J up to reflection. The proof uses Apéry's theorem that ζ(3) is irrational.
- **How long a tie can last (Theorem 2.1).** Two levels of one pattern separate at order 1/L⁴ at the latest. For the outer spins B − 5, B, B + 15, B + 15 the levels 86 and 87 agree up to there.
- **What the expansion does not see (Theorem 8.1).** For integral J a pattern and its reflection have the same expansion in 1/L. The first difference is of size e^(−L), and the sign of the product of the three differences of pair sums decides which level is smaller.

**Open.** Whether fewer than six coefficients are enough.

## The programs

Only the example of the tie depends on a computation. [`growth/patterns/waves/coefficients.py`](../growth/patterns/waves/coefficients.py) gives its count and its rational bounds in exact arithmetic. `series.py`, `shoot.py`, `identities.py` and `plot.py`, in [`growth/patterns/phase`](../growth/patterns/phase/README.md), are checks and the figure.

The source uses the etch-and-sketch style files and LuaLaTeX.
