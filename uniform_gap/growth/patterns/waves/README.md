# The length and the waves

Three drafts of 31 December 2026. No independent expert has read them, and there are no formal proofs.

- *Six Coefficients of One Level*, 6 pages: [`six.pdf`](six.pdf), source [`six.tex`](six.tex)
- *Which Wave at Zero?*, 13 pages: [`masses.pdf`](masses.pdf), source [`masses.tex`](masses.tex)
- *All the Waves of One End*, 12 pages: [`transform.pdf`](transform.pdf), source [`transform.tex`](transform.tex)

They continue the four papers in [`phase`](../phase/README.md). Let T be the equal-weight operator, J the common spin, and B the second smallest outer spin. Keep the differences of the four outer spins fixed, and let B grow so that (J + ½)/√(2B + 1) tends to a positive number c. Then the positive levels of 8T, divided by 2(2B + 1), tend to numbers σ₁ ≤ σ₂ ≤ …, the singular values of an operator on a half-strip. Put L = log(1/c²). For large L the strip is long, and each of its two ends can be studied by itself.

- **How long a tie can last (first paper, Theorem 1.1).** The leading number a, the next constant and the coefficient after it separate any two levels of one pattern, at order 1/L⁴ at the latest. This order is reached. For the outer spins B − 5, B, B + 15, B + 15 the levels 86 and 87 agree up to there.
- **Six numbers determine the spins (first paper, Theorem 1.2).** Take one level and expand a/σ − L in even powers of σ. The number a and the first six coefficients determine the four outer spins up to a common shift, and for integral J up to reflection. The proof uses Apéry's theorem that ζ(3) is irrational.
- **The two ends separately (second paper, Theorems 1.1 and 1.2).** Each end has a standing wave for every frequency and energy. The overlap of two waves of one end is a sine of the difference of their phases. At energy zero this gives one mass for each end, and the two masses add up to the constant of [*One Equation for the Five-Spin Strip*](../phase/phase.pdf). The note [`conjecture.md`](../conjecture.md) had both formulas from numbers.
- **Which wave to use at zero (second paper, Theorem 1.2).** For integral J there are infinitely many adjoint solutions at zero with the same tail. The limit of the standing waves is the one with the least mass.
- **The waves are complete (third paper, Theorem 1.1).** At each end they give a unitary transform for the whole nonzero spectrum.
- **What is left over (third paper, Theorem 1.2).** For half-odd J nothing is left. For integral J the space of zero modes is so large that their angular mean can be any square-integrable function on a given interval inside the end.

**Known before.** For Dirac operators and differential forms on manifolds with a cylindrical end, Müller and Müller–Strohmaier have the time delay, the spectral expansion and the orthogonality at zero energy. The papers say where. In those problems finitely many channels are open at each energy. Here all are.

**Answered since.** What happens to a prescribed mean when the interval reaches the physical boundary is in [*Prescribing the Mean up to the Boundary*](../boundary/boundary.pdf).

**Open.**

- Whether fewer than six coefficients are enough.
- Bounds that hold for growing differences or indices.

## The programs

No proof depends on a computation, except for the example of the tie. `coefficients.py` gives its count and its rational bounds in exact arithmetic. The other programs are checks.

```text
python -I -B coefficients.py
python -I -B profiles.py
python -I -B packets.py
python -I -B tail.py
```

All four were run again from this folder with Python 3.13.18. `coefficients.py`, `profiles.py` and `tail.py` gave the stored outputs. In `packets.txt` only the last digits differ.

`coefficients.py` needs only the standard library, `profiles.py` python-flint, and the other two NumPy and SciPy.

| Program | What it does | Output |
|---|---|---|
| [`coefficients.py`](coefficients.py) | Eight constants, the recurrences, and the example of the tie with its order. | [`coefficients.txt`](coefficients.txt) |
| [`profiles.py`](profiles.py) | The angular products of the second paper for 80 diagonal and 85 mixed cases, and their integrals. | [`profiles.txt`](profiles.txt) |
| [`packets.py`](packets.py) | The unitary transform on six test functions, in floating point. | [`packets.txt`](packets.txt) |
| [`tail.py`](tail.py) | The mass of an end, read off from zero modes far out, in floating point. | [`tail.txt`](tail.txt) |

The sources use the etch-and-sketch style files and LuaLaTeX.
