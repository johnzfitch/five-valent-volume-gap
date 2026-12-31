# The Sharp Slope on Every Fixed-Difference Ray

Draft of 30 December 2026, 23 pages: [`slope.pdf`](slope.pdf), source [`slope.tex`](slope.tex). No independent expert has read it. All its theorems are proved in Lean 4. [`lean/COVERAGE.md`](../../lean/COVERAGE.md) has the list.

It continues *The Three-Spin Limit of the Five-Valent Volume Operator*. Let the common spin J and one outer spin of the equal-weight operator T grow with their difference fixed, while the other three spins A, B, C stay as they are. The eigenvalues of 8T then grow like 8νJ, where ν runs over the levels of an operator on three spins.

- **The sharp bound (Theorem 1.1).** ν ≥ √((5 − 3√2)/2) for every triple of spins and every weight, with equality only at the spins ½, 1, 1. The earlier paper had this for several classes, and reduced the rest to one inequality for polynomials. That inequality is Theorem 1.3. So the question on three spins in Section 11 of *The Volume Gap at Five-Valent Vertices*, v1.2.0, is answered.
- **Five finite spins (Theorem 1.2).** Order the outer spins as A ≤ B ≤ C ≤ D. If J ≥ 1000 C and D ≥ 100 A², every nonzero eigenvalue of 8T has modulus above 4√(10 − 6√2) J = 4.9229… J. Nothing is subtracted, and all five spins may grow. The factors 1000 and 100 are not optimal.
- **A logarithm (Sections 8 and 9).** The cost of the extension in Theorem 1.3 has a logarithm in it. Among all extensions of one total degree the leading term cannot be improved.

**Open.** The same bound for five finite spins without the two conditions, and the sharp gap for every common spin.

**Asked here, answered since.** Whether the logarithm of Section 9 stays when lower degrees are allowed. A later draft, [*The Cost of Lower Degrees in the Five-Spin Problem*](../layers/layers.pdf), proves that it goes away.

The paper uses the results of the three-spin paper, the pencil of Section 7 of v1.2.0, and Sections 2 and 3 of *A Uniform Volume Gap at Equal Weights*. Both companions are also drafts.

## The programs

The proofs use two computations, `certificate.py` and `small.py`. The other programs are checks.

```text
python -I -B certificate.py
python -I -B small.py
python -B integers.py
python -I -B independent.py
python -I -B identities.py
python -I -B profiles.py
python -I -B optimum.py
```

They were run with Python 3.14.6 and python-flint 0.9.0, and run again with Python 3.13. The outputs were the same. `certificate.py` and `optimum.py` need python-flint, `identities.py` needs SymPy, and `independent.py` needs NumPy.

| Program | What it does | Output |
|---|---|---|
| [`certificate.py`](certificate.py) | The two inequalities of Section 6 in interval arithmetic. One continuous range covers all large values of the transfer index, so there is no cutoff on the spins. | [`certificate.txt`](certificate.txt) |
| [`small.py`](small.py) | The 11,270 small triples of Section 7 in exact arithmetic. | [`small.txt`](small.txt) |
| [`integers.py`](integers.py) | The tests of `certificate.py` with integer endpoints in place of its arithmetic. | [`integers.txt`](integers.txt) |
| [`independent.py`](independent.py) | The same two inequalities, written again from the definitions with other interval arithmetic. It also checks that a weakened version is rejected. | [`independent.txt`](independent.txt) |
| [`identities.py`](identities.py) | The algebra of Sections 4 and 5, and the constants. | [`identities.txt`](identities.txt) |
| [`profiles.py`](profiles.py) | The table in Section 8, in exact arithmetic. | [`profiles.txt`](profiles.txt) |
| [`optimum.py`](optimum.py) | The table in Section 9, in exact arithmetic. | [`optimum.txt`](optimum.txt) |

[`shells.py`](shells.py) is the exact test of the three-spin paper, and `small.py` and `profiles.py` call it. The source uses the etch-and-sketch style files and LuaLaTeX.
