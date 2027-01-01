# Waves at the Ends

Draft of 31 December 2026, 24 pages: [`waves.pdf`](waves.pdf), source [`waves.tex`](waves.tex). No independent expert has read it. All its theorems are proved in Lean 4. These files are not public yet, and [the table](../statements.md#waves-at-the-ends) says what they cover.

It replaces two drafts, which are in the [archive](../archive/README.md). [Old and new numbers](../concordance.md) says where each statement went.

It continues [*One Phase for the Low Levels*](../one_phase/README.md). For small c the strip there is long, and each of its two ends can be studied by itself.

- **The two ends separately (Theorem 1.1).** Each end has a standing wave for every frequency and energy. The overlap of two waves of one end is a sine of the difference of their phases.
- **Which wave to use at zero (Theorem 1.2).** For integral J there are infinitely many adjoint solutions at energy zero with the same tail. The limit of the standing waves is the one with the least mass. The masses of the two ends add up to the constant that corrects the length of the strip.
- **The waves are complete (Theorem 1.3).** At each end they give a unitary transform for the whole nonzero spectrum.
- **What is left over (Theorem 1.4).** For half-odd J nothing is left. For integral J the space of zero modes is so large that their angular mean can be any square-integrable function on a given interval inside the end.
- **Rational products (Theorem 6.1).** At a free left end the angular products of the waves at zero are rational functions, given in reduced form.

**Answered since.** What happens to a prescribed mean when the interval reaches the physical boundary is in [*Prescribing the Mean up to the Boundary*](../growth/patterns/boundary/boundary.pdf).

**Open.** Bounds that hold for growing differences or indices.

## The programs

No proof depends on a computation. `profiles.py`, `packets.py` and `tail.py`, in [`growth/patterns/waves`](../growth/patterns/waves/README.md), are checks.

The source uses the etch-and-sketch style files and LuaLaTeX.
