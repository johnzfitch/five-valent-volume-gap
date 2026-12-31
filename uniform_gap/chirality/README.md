# The Three-Spin Limit of the Five-Valent Volume Operator

Draft of 30 December 2026, 21 pages: [`chirality.pdf`](chirality.pdf), source [`chirality.tex`](chirality.tex). No independent expert has read it. All its theorems are proved in Lean 4. [`lean/COVERAGE.md`](../../lean/COVERAGE.md) has the list.

Let the common spin s and one outer spin of the equal-weight operator T grow with their difference fixed. The other three spins A, B, C stay as they are. In the limit T/s becomes an operator U on a weight space of three spins, and a positive level ν of U gives a slope 8ν for the eigenvalues of 8T.

- **Zeros (Proposition 2.2).** The finite operator has exactly as many zero modes as its limit, once s is large enough. No nonzero level can disappear.
- **The sharp bound (Theorem 1.1).** ν ≥ √((5 − 3√2)/2), with equality only at the spins ½, 1, 1, in several classes: spins that do not all agree modulo one, two equal spins, and every triple with smallest spin at most 20, among others. This is a question of Section 11 of *The Volume Gap at Five-Valent Vertices*, v1.2.0.
- **The next term (Section 7).** It is given by the scalar triple product of the three spins.
- **An arithmetic spectrum (Appendix B).** When U is invertible, a matrix pencil belonging to T is singular exactly at an explicit list of numbers with spacing one. These numbers are values of the parameter and not volumes.

**Left open here, proved since.** The bound for three distinct spins that agree modulo one, 20 < A < B < C < 3B, with B < A² and C − B ≥ 3. A later draft, [*The Sharp Slope on Every Fixed-Difference Ray*](../slope/slope.pdf), proves the inequality of Lemma 6.2 in this range, and so the bound for every triple.

The paper uses the pencil of Section 7 of v1.2.0, and the grid and the spectrum of one pair from Sections 2 and 3 of *A Uniform Volume Gap at Equal Weights*, which is also a draft.

## The programs

```text
python -I -B shells.py
python -B bounds.py
python -B magnetic.py
python -B arithmetic.py
python -I -B parallel.py
```

They were run with Python 3.14.6 and python-flint 0.9.0, and run again with other versions. The outputs were the same. `shells.py`, `bounds.py` and `parallel.py` need only Python and use python-flint if it is there. The other two need it.

| Program | What it does | Output |
|---|---|---|
| [`shells.py`](shells.py) | The one computation that a proof uses, for smallest spin at most 20. It covers 1,335,909 triples in exact arithmetic. | [`shells.txt`](shells.txt) |
| [`bounds.py`](bounds.py) | Exact checks of constants, and a wrong extension that the test has to reject. | [`bounds.txt`](bounds.txt) |
| [`magnetic.py`](magnetic.py) | The count of zeros and the pencil against matrices built from ladder operators, for spins up to 9/2. | [`magnetic.txt`](magnetic.txt) |
| [`arithmetic.py`](arithmetic.py) | Ranks, invertibility and the arithmetic spectrum, for spins up to 6. | [`arithmetic.txt`](arithmetic.txt) |
| [`parallel.py`](parallel.py) | The example of Section 8 that rules out a shorter proof. | [`parallel.txt`](parallel.txt) |

[`parallel.md`](parallel.md) says more about that shorter route and why it fails. Its two counterexamples are in [`witness/`](witness). The source uses the etch-and-sketch style files and LuaLaTeX.
