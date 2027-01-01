# A Uniform Volume Gap at Equal Weights

Draft of December 2026, 46 pages: [`equal_weight_gap.pdf`](equal_weight_gap.pdf). Not part of a release.

Corrected on 31 December 2026, after the proof had been formalized in Lean. Three reasons that were missing are now given: why the second coordinate is 1 or at least 2 (Sections 4 and 5), why ρ changes by at most √8 along an edge (Lemma 4.1), and why A/100 ≥ √B/128 (Section 6). No statement or constant changed.

Let T = J₁·(J₂×J₃ + J₄×J₅) on the invariant space of five spins. Every nonzero eigenvalue of 8T has modulus at least 10⁻¹², whatever the five spins are. This was the case left open in *The Volume Gap at Five-Valent Vertices*, v1.2.0. With the earlier results it says exactly which five-valent vertices in general position have a gap.

The source is `equal_weight_gap.tex` with `sec*.tex`, `app*.tex` and `refs.tex`. It uses the etch-and-sketch style files and LuaLaTeX. Section 10 says how the proof was found and what AI did.

The proof uses no computer. `code/` has exact checks of its formulas (`signs.py` needs only Python, `identities.py` and `verify.py` need SymPy), and `outputs/` has their results. The three were run again on 30 December 2026 and gave the same output.

No independent expert has read the proof. Theorem 1.1 and Corollary 1.2 are proved in Lean 4. [The table](../statements.md#a-uniform-volume-gap-at-equal-weights) says how far that goes for each statement.
